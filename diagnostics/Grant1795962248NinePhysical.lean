import PEqualNP.Defs
/-
A checker for LRAT unsatisfiability certificates (RUP steps) written so that the Lean KERNEL can
evaluate it fast: every loop is a raw recursor (`List.rec`, `Nat.rec`, `Trie.rec`) and every
branch a raw `Bool.rec` / `Option.rec` (pattern matching compiles to matchers and `brecOn`, which
measured three times slower in the kernel); there is no HashMap, no USize, no Array, no
well-founded recursion. A certificate accepted by `check` becomes a theorem through
`check_sound` and `decide +kernel`, with no native code.

Representation:
* a literal is a natural number: variable `v` positive is `2 * v`, negative is `2 * v + 1`;
* a formula is a `List (List Nat)`; the certificate gives every clause a key in the store
  (formula clauses through a key list, derived clauses through their first token), so that the
  most used clauses can sit near the root;
* an assignment is `a : Nat → Bool`; literal `l` is true under `a` iff `a (l / 2) = (l % 2 == 0)`;
* a stored clause is ONE natural number, its bitmask (bit `l` set iff `l` is in the clause), in
  a binary trie keyed by key;
* the certificate is a flat token list: per step, the key of the new clause, its literals, `0`,
  then its hints `h1 u1 h2 u2 ... hk`: each `h` a clause key, each `u` the literal that hint makes
  unit (supplied because `Nat.log2` is not a kernel primitive), `hk` the hint that is falsified;
  the step ends there. The run succeeds when an empty clause is derived;
* during a RUP check the only state is ONE bitset `F` of literals known false (it starts as
  the new clause): reading a hint is a few GMP operations (`land`, `xor`, `shiftLeft`, `beq`),
  primitive in the kernel, whatever the clause length;
* a long certificate can be cut into segments, one theorem each (`checkFirst`, `checkSeg`,
  `checkLast`): the clauses still to be used at a cut are stated as a list, which bounds the
  kernel's memory per theorem (its caches live for one declaration) and lets the segments be
  checked in parallel. Soundness never depends on the keys, the unit literals, or the cuts
  being chosen well: a bad choice only makes the checker reject.
-/

namespace PEqualNP.Library.LRAT

-- The definitions use raw recursors, which the code generator does not compile; they are for
-- the kernel only.
noncomputable section

/-- The negation of a literal (flip the low bit). -/
def neg (l : Nat) : Nat :=
  match Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 0) with
  | true => Nat.add l (nat_lit 1)
  | false => Nat.sub l (nat_lit 1)

/-- Bit `l` of `T`, written with the kernel's GMP primitives only. -/
def bit (T l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight T l) (nat_lit 1)) (nat_lit 1)

/-- `T` with bit `u` set. -/
def setBit (T u : Nat) : Nat := Nat.lor T (Nat.shiftLeft (nat_lit 1) u)

theorem bit_eq_testBit (T l : Nat) : bit T l = T.testBit l := by
  have h : Nat.land (Nat.shiftRight T l) 1 = (T >>> l) % 2 := Nat.and_one_is_mod _
  unfold bit
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff,
    decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem bit_setBit (T u l : Nat) : bit (setBit T u) l = (bit T l || decide (u = l)) := by
  have h : setBit T u = T ||| (1 <<< u) := rfl
  rw [h, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- The truth value of literal `l` under the assignment `a`. -/
def litVal (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

/-- A clause is satisfied by `a` when one of its literals is true. -/
def ClauseSat (a : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litVal a l = true

/-- A formula (list of clauses) is satisfiable when one assignment satisfies every clause. -/
def FormulaSat (F : List (List Nat)) : Prop := ∃ a : Nat → Bool, ∀ c ∈ F, ClauseSat a c

theorem litVal_neg (a : Nat → Bool) (l : Nat) : litVal a (neg l) = !litVal a l := by
  have hn : neg l = if l % 2 = 0 then l + 1 else l - 1 := by
    unfold neg
    cases hb : Nat.beq (Nat.mod l 2) 0 with
    | false =>
      have h1 : ¬ (l % 2 = 0) := Nat.ne_of_beq_eq_false hb
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; rfl
    | true =>
      have h1 : l % 2 = 0 := Nat.eq_of_beq_eq_true hb
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
  rw [hn]
  unfold litVal
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), h1, h2, h]
    cases a (l / 2) <;> rfl
  · have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : l % 2 = 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), h1, h2, h3]
    cases a (l / 2) <;> rfl

/-! ## The clause store: a binary trie keyed by clause id -/

/-- Key `0` sits at the root, odd key `2j+1` at key `j` of the left child, even key `2j+2` at
key `j` of the right child. -/
inductive Trie where
  | nil : Trie
  | node (v : Option Nat) (l r : Trie) : Trie

namespace Trie

def get (t : Trie) : Nat → Option Nat :=
  Trie.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

def root (t : Trie) : Option Nat := Trie.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
def left (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
def right (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t

/-- Store `o` at key `k`; `fuel` bounds the depth (64 is plenty). Out of fuel: no change. -/
def set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel

/-- Every clause stored in the trie has property `P`. -/
def All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r

theorem All.get {P : Nat → Prop} :
    ∀ {t : Trie} {k : Nat} {c : Nat}, All P t → t.get k = some c → P c
  | .nil, _, _, _, h => by simp [Trie.get] at h
  | .node v l r, k, c, ⟨hv, hl, hr⟩, h => by
    change Bool.rec (Bool.rec (r.get _) (l.get _) _) v _ = some c at h
    cases h0 : Nat.beq k 0
    · rw [h0] at h
      cases h1 : Nat.beq (Nat.mod k 2) 1
      · rw [h1] at h; exact All.get hr h
      · rw [h1] at h; exact All.get hl h
    · rw [h0] at h; exact hv c h

theorem All.root {P : Nat → Prop} {t : Trie} (h : All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem All.left {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.left := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1

theorem All.right {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.right := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2

theorem All.set {P : Nat → Prop} :
    ∀ (fuel : Nat) {t : Trie} (k : Nat) {o : Option Nat},
      All P t → (∀ c, o = some c → P c) → All P (Trie.set fuel t k o)
  | 0, _, _, _, ht, _ => ht
  | fuel + 1, t, k, o, ht, ho => by
    change All P (Bool.rec (Bool.rec (.node t.root t.left (Trie.set fuel t.right _ o))
      (.node t.root (Trie.set fuel t.left _ o) t.right) _) (.node o t.left t.right) _)
    cases h0 : Nat.beq k 0
    · cases h1 : Nat.beq (Nat.mod k 2) 1
      · exact ⟨ht.root, ht.left, All.set fuel _ ht.right ho⟩
      · exact ⟨ht.root, All.set fuel _ ht.left ho, ht.right⟩
    · exact ⟨ho, ht.left, ht.right⟩

end Trie

/-! ## Bit lemmas -/

theorem bit_land (x y l : Nat) : bit (Nat.land x y) l = (bit x l && bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_and x y l

theorem bit_xor (x y l : Nat) : bit (Nat.xor x y) l = (bit x l ^^ bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_xor x y l

theorem bit_zero (l : Nat) : bit 0 l = false := by
  rw [bit_eq_testBit]; exact Nat.zero_testBit l

theorem bit_pow (u l : Nat) : bit (Nat.shiftLeft 1 u) l = decide (u = l) := by
  have h : Nat.shiftLeft 1 u = 1 <<< u := rfl
  rw [bit_eq_testBit, h, Nat.one_shiftLeft, Nat.testBit_two_pow]

/-! ## Clauses as bitmasks -/

/-- The bitmask of a clause. -/
def mask : List Nat → Nat
  | [] => 0
  | l :: ls => setBit (mask ls) l

theorem bit_mask : ∀ (c : List Nat) (l : Nat), bit (mask c) l = true ↔ l ∈ c
  | [], l => by simp [mask, bit_zero]
  | x :: xs, l => by
    rw [mask, bit_setBit, Bool.or_eq_true, bit_mask xs l, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

/-! ## The checker -/

/-- The type of the token machine's continuation: store, key slot, mode, `C`, `F`, `P`. -/
abbrev Cont := Trie → Nat → Bool → Nat → Nat → Nat → Bool

/-! Each branch of the machine is its own constant, so that the kernel instantiates only the
branch taken (measured: same time, a third of the memory). -/

/-- Reading a clause. The first token of a step is the key the new clause will be stored
under (the slot `id` then holds key + 1; `0` means a key is expected). After it, `0` ends the
clause and starts its hints with `F := C`, and a literal joins `C`. -/
def stepRead (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F P)
    (Nat.beq id (nat_lit 0))

/-- `x` is the unit literal claimed for the pending hint: `P` must be exactly `{x}`; then `x`
is true, so its negation joins `F`. -/
def stepUnit (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec false (k db id true C (setBit F (neg x)) 0) (Nat.beq P (Nat.shiftLeft (nat_lit 1) x))

/-- The hint clause is `D`: if every literal of `D` is in `F`, the clause `C` is derived (and if
`C` is empty, the certificate is accepted) and stored under its key; otherwise the literals of
`D` not in `F` wait for the claimed unit literal. -/
def stepClause (k : Cont) (db : Trie) (id C F D : Nat) : Bool :=
  Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
    (Bool.rec (k (db.set 64 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))

/-- `x` is a hint key: look the clause up (a missing clause rejects). -/
def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) (db.get x)

/-- One token. State: the store `db`, the key slot `id`, the mode (`false`: reading a new
clause into the bitmask `C`; `true`: reading its hints), the bitset `F` of literals known false,
and `P`: `0` when a hint key is expected, otherwise the bitset of literals not false of the last
hint clause, waiting for its unit literal. `k` is the machine on the remaining tokens. -/
def tokenStep (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P (nat_lit 0)))
    mode

/-- The end of the tokens, when the certificate must have derived the empty clause: reject. -/
def stop : Cont := fun _ _ _ _ _ _ => false

/-- The token machine on a token list, then the continuation `e`. -/
def runS (e : Cont) (toks : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e (fun x _ k => tokenStep k x) toks

/-- The machine on the `W`-bit fields of one word (lowest first, up to a sentinel top bit `1`;
`M = 2 ^ W - 1`; at most `fuel` fields), then `k`. No token list is built. -/
def runWord (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

/-- At most this many fields per word. -/
def fuelW : Nat := 1024

/-- The machine on a packed certificate (a list of words of `W`-bit fields), then `e`. -/
def runW (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => runWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

/-- Is the clause of the entry `q :: lits` stored under key `q - 1`? (Entries carry key + 1 so
that no entry token is `0`, the clause separator of `decodeF`.) -/
def entryIn (db : Trie) (e : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q lits _ =>
      Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q (nat_lit 1)))) e

/-- The end of a segment: every entry `q :: lits` of `B` must be stored under key `q - 1`. -/
def verify (B : List (List Nat)) : Cont := fun db _ _ _ _ _ =>
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (entryIn db e)) B

/-- Store the formula's clauses: clause `i` under key `q - 1` where `q` is the `i`-th entry of
`fk`; `q = 0` leaves the clause out. -/
def loadF : List (List Nat) → List Nat → Trie → Trie
  | [], _, t => t
  | _ :: _, [], t => t
  | c :: cs, q :: qs, t =>
    loadF cs qs (Bool.rec (t.set 64 (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))

/-- Store the entries `q :: lits` of a list of live clauses, under key `q - 1`. -/
def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es (t.set 64 (Nat.sub q 1) (some (mask lits)))

/-- The checker, one theorem: formula `F` with keys `fk`, certificate as a token list. -/
def check (F : List (List Nat)) (fk : List Nat) (toks : List Nat) : Bool :=
  runS stop toks (loadF F fk .nil) 0 false 0 0 0

/-- The checker, one theorem: formula `F` with keys `fk`, packed certificate. -/
def checkW (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadF F fk .nil) 0 false 0 0 0

/-- First segment of a cut certificate: from the formula to the live clauses `B`. -/
def checkFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runW (verify B) W words (loadF F fk .nil) 0 false 0 0 0

/-- A middle segment: from the live clauses `B` to the live clauses `B'`. -/
def checkSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runW (verify B') W words (loadB B .nil) 0 false 0 0 0

/-- The last segment: from the live clauses `B` to the empty clause. -/
def checkLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadB B .nil) 0 false 0 0 0

/-! ## Soundness -/

section Soundness

variable (a : Nat → Bool)

/-- A bitmask clause is satisfied by `a`. -/
def MaskSat (m : Nat) : Prop := ∃ l, bit m l = true ∧ litVal a l = true

/-- Every literal in the bitset is false under `a`. -/
def BitsFalse (F : Nat) : Prop := ∀ l, bit F l = true → litVal a l = false

/-- Every entry `q :: lits` of a list of live clauses has its clause `lits` satisfied. -/
def EntriesSat (B : List (List Nat)) : Prop := ∀ e ∈ B, ClauseSat a e.tail

/-- The invariant of hint mode: if `a` falsifies the clause `C` being derived, then `F` holds
only false literals, and a pending `P` contains a true literal. -/
def HintInv (C F P : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) →
    BitsFalse a F ∧ (P = 0 ∨ ∃ w, bit P w = true ∧ litVal a w = true)

/-- A satisfied clause `D` keeps a true literal outside the false literals `F`. -/
theorem witness_U {F D : Nat} (hF : BitsFalse a F) (hD : MaskSat a D) :
    ∃ w, bit (Nat.xor D (Nat.land D F)) w = true ∧ litVal a w = true := by
  obtain ⟨w, hwD, hwv⟩ := hD
  have hwF : bit F w = false := by
    cases hb : bit F w
    · rfl
    · rw [hF w hb] at hwv; exact absurd hwv (by simp)
  exact ⟨w, by rw [bit_xor, bit_land, hwD, hwF]; rfl, hwv⟩

/-- A continuation is good for `Q` when it accepts only, from a state satisfying the invariant
(the store holds only clauses `a` satisfies, and the hint-mode invariant), if `Q` holds. -/
def Good (Q : Prop) (k : Cont) : Prop :=
  ∀ db id mode C F P, db.All (MaskSat a) → (mode = true → HintInv a C F P) →
    k db id mode C F P = true → Q

theorem stop_good (Q : Prop) : Good a Q stop := by
  intro _ _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop])

theorem tokenStep_good {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
    Good a Q (tokenStep k x) := by
  intro db id mode C F P hdb hinv h
  change Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P 0)) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x 0))
      (k db (Nat.succ x) false C F P) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F P hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C 0 hdb (fun _ hC => ⟨hC, Or.inl rfl⟩) h
    · rw [hi] at h
      exact hk db _ false C F P hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    cases hP : Nat.beq P 0
    · -- unit literal
      rw [hP] at h
      change Bool.rec false (k db id true C (setBit F (neg x)) 0)
        (Nat.beq P (Nat.shiftLeft 1 x)) = true at h
      cases hu : Nat.beq P (Nat.shiftLeft 1 x)
      · rw [hu] at h; exact absurd h (by simp)
      · rw [hu] at h
        refine hk db id true C _ 0 hdb (fun _ hC => ⟨?_, Or.inl rfl⟩) h
        obtain ⟨hF, hPw⟩ := hinv hC
        rcases hPw with hP0 | ⟨w, hw, hwv⟩
        · rw [hP0] at hP; exact absurd hP (by simp)
        · rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          subst hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | rfl
          · exact hF l hl
          · rw [litVal_neg, hwv]; rfl
    · -- hint key
      rw [hP] at h
      change Option.rec false (stepClause k db id C F) (db.get x) = true at h
      cases hg : db.get x with
      | none => rw [hg] at h; exact absurd h (by simp)
      | some D =>
        rw [hg] at h
        have hD : MaskSat a D := Trie.All.get hdb hg
        change Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
          (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0 0) true
            (Nat.beq C 0))
          (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
        cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
        · rw [hU] at h
          refine hk db id true C F _ hdb (fun _ hC => ⟨(hinv hC).1, Or.inr ?_⟩) h
          exact witness_U a (hinv hC).1 hD
        · rw [hU] at h
          -- the clause `C` is satisfied by `a`
          have hCsat : MaskSat a C := by
            apply Classical.byContradiction
            intro hn
            have hC : ∀ y, bit C y = true → litVal a y = false := by
              intro y hy
              cases hv : litVal a y
              · rfl
              · exact absurd ⟨y, hy, hv⟩ hn
            obtain ⟨w, hw, _⟩ := witness_U a (hinv hC).1 hD
            rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
            exact absurd hw (by simp)
          cases hC0 : Nat.beq C 0
          · rw [hC0] at h
            exact hk _ _ false 0 0 0
              (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
          · obtain ⟨w, hw, _⟩ := hCsat
            rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
            exact absurd hw (by simp)

theorem runS_good {Q : Prop} {e : Cont} (he : Good a Q e) :
    ∀ toks : List Nat, Good a Q (runS e toks)
  | [] => he
  | x :: xs => tokenStep_good a (runS_good he xs) x

theorem runWord_good {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (runWord W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenStep (runWord W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep_good a (runWord_good W M hk fuel _) _
    · exact hk

theorem runW_good {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runW e W words)
  | [] => he
  | w :: ws => by
    have h := runWord_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW_good he W ws) fuelW w
    exact h

theorem clauseSat_of_maskSat {c : List Nat} (h : MaskSat a (mask c)) : ClauseSat a c := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mp hl, hv⟩

theorem maskSat_of_clauseSat {c : List Nat} (h : ClauseSat a c) : MaskSat a (mask c) := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mpr hl, hv⟩

theorem verify_good (B : List (List Nat)) : Good a (EntriesSat a B) (verify B) := by
  intro db _ _ _ _ _ hdb _ h
  induction B with
  | nil => intro e he; simp at he
  | cons e es ih =>
    change Bool.rec false (List.rec (motive := fun _ => Bool) true
      (fun e _ ih => Bool.rec false ih (entryIn db e)) es) (entryIn db e) = true at h
    cases he : entryIn db e
    · rw [he] at h; exact absurd h (by simp)
    · rw [he] at h
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · cases e' with
        | nil => simp [entryIn] at he
        | cons q lits =>
          change Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q 1)) = true
            at he
          cases hg : db.get (Nat.sub q 1) with
          | none => rw [hg] at he; exact absurd he (by simp)
          | some D =>
            rw [hg] at he
            have hD := Trie.All.get hdb hg
            rw [Nat.eq_of_beq_eq_true he] at hD
            exact clauseSat_of_maskSat a hD
      · exact ih h e' he'

theorem loadF_all : ∀ (F : List (List Nat)) (fk : List Nat) {t : Trie}, t.All (MaskSat a) →
    (∀ c ∈ F, ClauseSat a c) → (loadF F fk t).All (MaskSat a)
  | [], _, _, ht, _ => ht
  | _ :: _, [], _, ht, _ => ht
  | c :: cs, q :: qs, t, ht, hF => by
    unfold loadF
    apply loadF_all cs qs _ (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
    cases Nat.beq q 0
    · exact Trie.All.set 64 _ ht (fun c' hc' => by
        cases hc'; exact maskSat_of_clauseSat a (hF c List.mem_cons_self))
    · exact ht

theorem loadB_all : ∀ (B : List (List Nat)) {t : Trie}, t.All (MaskSat a) →
    EntriesSat a B → (loadB B t).All (MaskSat a)
  | [], _, ht, _ => ht
  | [] :: es, _, ht, hB => loadB_all es ht (fun e he => hB e (List.mem_cons_of_mem _ he))
  | (q :: lits) :: es, t, ht, hB => by
    unfold loadB
    apply loadB_all es _ (fun e he => hB e (List.mem_cons_of_mem _ he))
    exact Trie.All.set 64 _ ht (fun c' hc' => by
      cases hc'; exact maskSat_of_clauseSat a (hB _ List.mem_cons_self))

end Soundness

/-- SOUNDNESS (token list). If the checker accepts the token list `toks` for the formula `F`
(with keys `fk`), then no assignment satisfies every clause of `F`. -/
theorem check_sound (F : List (List Nat)) (fk toks : List Nat) (h : check F fk toks = true) :
    ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runS_good a (stop_good a False) toks _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

/-- SOUNDNESS (packed certificate, one theorem). -/
theorem checkW_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

/-- SOUNDNESS of a first segment: every assignment satisfying `F` satisfies the live clauses
`B`. -/
theorem checkFirst_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) (h : checkFirst F fk W words B = true) :
    ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a B := fun a ha =>
  runW_good a (verify_good a B) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

/-- SOUNDNESS of a middle segment. -/
theorem checkSeg_sound (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat))
    (h : checkSeg B W words B' = true) : ∀ a, EntriesSat a B → EntriesSat a B' := fun a hB =>
  runW_good a (verify_good a B') W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

/-- SOUNDNESS of the last segment. -/
theorem checkLast_sound (B : List (List Nat)) (W : Nat) (words : List Nat)
    (h : checkLast B W words = true) : ∀ a, EntriesSat a B → False := fun a hB =>
  runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

/-! ## Packed certificates

Elaborating a long list literal costs about 0.2 ms per number, so certificates are stored as a
list of big numbers ("words"), each holding several `W`-bit fields (lowest first) under a
sentinel top bit; `unpack` turns them back into the token list, lazily, inside the kernel. The
soundness theorem holds for every token list, so `unpack` needs no proof. -/

/-- The fields of one word, prepended to `rest`; `fuel` bounds the number of fields. -/
def unpackWord (W M fuel w : Nat) (rest : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => rest)
    (fun _ ih w => Bool.rec (Nat.land w M :: ih (Nat.shiftRight w W)) rest (Nat.beq w (nat_lit 1)))
    fuel w

/-- The token list of a packed certificate (fields of `W` bits, at most 1024 per word). -/
def unpack (W : Nat) (words : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun w _ ih => unpackWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) 1024 w ih)
    words

/-- A formula from a token list: each clause is its literals followed by `0`. -/
def decodeF (toks : List Nat) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) []
    (fun x _ acc =>
      Bool.rec (List.rec (motive := fun _ => List (List Nat)) [[x]] (fun c cs _ => (x :: c) :: cs) acc)
        ([] :: acc) (Nat.beq x (nat_lit 0)))
    toks

end

end PEqualNP.Library.LRAT

namespace PEqualNP.Outside.L_pcx_120.Oldest
open PEqualNP.Library.LRAT
def axis : List (Nat × Bool) := [(7,false), (56,false), (448,false), (3584,false), (9,true), (65,true), (72,true), (513,true), (520,true), (576,true), (18,true), (130,true), (144,true), (1026,true), (1040,true), (1152,true), (36,true), (260,true), (288,true), (2052,true), (2080,true), (2304,true)]
def violates (x : Nat) (s : Nat × Bool) : Bool := (x &&& s.1) == (if s.2 then s.1 else 0)
def sumDirs (a : Nat) : List Nat → Nat
  | [] => 0
  | b::bs => (a ^^^ b) ^^^ sumDirs a bs

theorem zeroDirs (v : Nat → Bool) (lin : ∀ a b, v (a ^^^ b) = Bool.xor (v a) (v b))
    (z : v 0 = false) (a : Nat) (bs : List Nat) (h : ∀ b ∈ bs, v a = v b) :
    v (sumDirs a bs) = false := by
  induction bs with
  | nil => exact z
  | cons b rest ih =>
    have e := h b (by simp)
    have t := ih (fun y hy => h y (by simp [hy]))
    simp only [sumDirs,lin,t,e]
    cases v b <;> rfl

def labels (x : Nat) : List Nat :=
  ((List.range 22).filter (fun i => violates x (axis.getD i (0,false)))).map (fun i => i+1)

def AllOn (c : Nat → Bool) (s : List Nat) : Prop := ∀ i ∈ s, c i=true
def AnyOn (c : Nat → Bool) (s : List Nat) : Prop := ∃ i ∈ s, c i=true
def sub (a b : List Nat) : Bool := a.all (fun i => b.contains i)

theorem sub_mem {a b : List Nat} (h : sub a b=true) {i : Nat} (hi : i∈a) : i∈b := by
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h _ hi)

structure Span where
  members : List Nat
  a : Nat
  dirs : List (List Nat)

def spanGood (w : Span) : Bool :=
  sub (labels w.a) w.members && (List.range 12).all (fun i =>
    let ds := w.dirs.getD i []
    ds.all (fun b => sub (labels b) w.members) && sumDirs w.a ds == (1 <<< i))

structure Tri where
  lo : List Nat
  hi : List Nat
  a : Nat
  b : Nat
  c : Nat

def triGood (t : Tri) : Bool :=
  (sub (labels t.a) t.lo && sub (labels t.b) t.lo) &&
  (sub (labels t.c) t.lo && sub (labels (t.a ^^^ t.b ^^^ t.c)) t.hi)

structure Group where
  included : List Nat
  excluded : List Nat
def Matches (c : Nat → Bool) (g : Group) : Prop :=
  AllOn c g.included ∧ ∀ i ∈ g.excluded, c i=false

structure FlatOwner (chosen : Nat → Bool) (region : Nat → Prop) : Prop where
  exclusive : ∀ x, AllOn chosen (labels x) → region x
  upper : ∀ x, region x → AnyOn chosen (labels x)
  closed : ∀ x y z, region x → region y → region z → region (x ^^^ y ^^^ z)
  normal : ∃ v : Nat → Bool, (∀ x y, v (x ^^^ y)=Bool.xor (v x) (v y)) ∧ v 0=false ∧
    (∃ i<12, v (1 <<< i)=true) ∧ (∀ x y, region x → region y → v x=v y)

theorem span_excludes {chosen region} (O : FlatOwner chosen region) {w : Span}
    (H : spanGood w=true) : ¬ AllOn chosen w.members := by
  intro J
  obtain ⟨v,lin,zero,⟨i,hi,nz⟩,flat⟩ := O.normal
  simp only [spanGood,Bool.and_eq_true,List.all_eq_true] at H
  have ha := O.exclusive w.a (fun j hj => J j (sub_mem H.1 hj))
  obtain ⟨hd,he⟩ := H.2 i (List.mem_range.mpr hi)
  have z := zeroDirs v lin zero w.a (w.dirs.getD i []) (fun b hb => flat _ _ ha
    (O.exclusive b (fun j hj => J j (sub_mem (hd b hb) hj))))
  rw [beq_iff_eq.mp he,nz] at z
  contradiction

theorem tri_implies {chosen region} (O : FlatOwner chosen region) {t : Tri}
    (H : triGood t=true) (J : AllOn chosen t.lo) : AnyOn chosen t.hi := by
  simp only [triGood,Bool.and_eq_true] at H
  have r {x : Nat} (h : sub (labels x) t.lo=true) : region x :=
    O.exclusive x (fun j hj => J j (sub_mem h hj))
  obtain ⟨i,hi,onv⟩ := O.upper _ (O.closed _ _ _ (r H.1.1) (r H.1.2) (r H.2.1))
  exact ⟨i,sub_mem H.2.2 hi,onv⟩

def negs (xs : List Nat) := xs.map (fun i => 2*i+1)
def poss (xs : List Nat) := xs.map (fun i => 2*i)

theorem reject_neg (a : Nat → Bool) (xs : List Nat) (no : ¬ AllOn a xs) : ClauseSat a (negs xs) := by
  classical
  change ¬ ∀ i ∈ xs, a i=true at no
  push_neg at no
  obtain ⟨i,hi,off⟩ := no
  refine ⟨2*i+1,List.mem_map.mpr ⟨i,hi,rfl⟩,?_⟩
  have d : (2*i+1)/2=i := by omega
  have e : (2*i+1)%2=1 := by omega
  cases b : a i <;> simp_all [litVal,d,e]

theorem accept_pos (a : Nat → Bool) (xs : List Nat) (yes : AnyOn a xs) : ClauseSat a (poss xs) := by
  obtain ⟨i,hi,onv⟩ := yes
  refine ⟨2*i,List.mem_map.mpr ⟨i,hi,rfl⟩,?_⟩
  have d : (2*i)/2=i := by omega
  have e : (2*i)%2=0 := by omega
  simp [litVal,d,e,onv]

theorem clause_or {a : Nat → Bool} {l r : List Nat} (h : ClauseSat a l ∨ ClauseSat a r) :
    ClauseSat a (l++r) := by
  rcases h with ⟨i,hi,h⟩ | ⟨i,hi,h⟩
  · exact ⟨i,List.mem_append.mpr (Or.inl hi),h⟩
  · exact ⟨i,List.mem_append.mpr (Or.inr hi),h⟩

def spanClause (w : Span) := negs w.members
def triClause (t : Tri) := negs t.lo ++ poss t.hi
def exactClause (g : Group) := negs g.included ++ poss g.excluded
set_option maxRecDepth 16384 in
def spans : List Span := [
⟨[1, 2],640,[[1280, 1281], [768, 770], [644], [1280, 1288], [768, 784], [672], [896, 1088, 1280], [768, 896], [896], [1280, 1792], [768, 1792], [768, 1088, 1792, 2112]]⟩,
⟨[1, 3],528,[[1056, 1057], [544, 546], [532], [560, 1032, 1056], [544, 560], [560], [1056, 1120], [544, 672], [784], [1056, 1568], [544, 1568], [544, 1032, 1568, 2056]]⟩,
⟨[2, 3],514,[[518, 1025, 1028], [516, 518], [518], [1028, 1036], [516, 532], [546], [1028, 1092], [516, 644], [770], [1028, 1540], [516, 1540], [516, 1025, 1540, 2049]]⟩,
⟨[1, 4],80,[[160, 161], [96, 98], [84], [112, 136, 160], [96, 112], [112], [160, 224], [96, 224], [96, 136, 224, 264], [160, 672], [96, 1120], [2128]]⟩,
⟨[2, 4],66,[[70, 129, 132], [68, 70], [70], [132, 140], [68, 84], [98], [132, 196], [68, 196], [68, 129, 196, 257], [132, 644], [68, 1092], [2114]]⟩,
⟨[3, 4],10,[[14, 17, 20], [12, 14], [14], [20, 28], [12, 28], [12, 17, 28, 33], [20, 84], [12, 140], [266], [20, 532], [12, 1036], [2058]]⟩,
⟨[2, 5, 6],644,[[1092, 1093], [1092, 1093, 2113, 2114], [1089, 1093], [1281, 1289], [2113, 2129], [1089, 1121], [1281, 1345], [770, 1092, 1345, 2113, 2114], [1089, 1345], [770, 1281, 2114, 3137], [2113, 3137], [1089, 3137]]⟩,
⟨[3, 5, 6],532,[[1036, 1037], [1036, 1037, 2057, 2058], [1033, 1037], [1057, 1065], [546, 1036, 1065, 2057, 2058], [1033, 1065], [1057, 1121], [2057, 2185], [1033, 1289], [546, 1057, 2058, 3081], [2057, 3081], [1033, 3081]]⟩,
⟨[3, 6, 8],529,[[532, 533], [532, 533, 545, 546], [533], [532, 561, 1036, 1057], [545, 561], [561], [1057, 1121], [545, 673], [785], [1057, 1569], [545, 1569], [532, 546, 1036, 1569, 2058]]⟩,
⟨[3, 7, 9],522,[[526, 546, 1036, 1057], [524, 526], [526], [532, 540], [524, 540], [532, 540, 546], [1036, 1100], [524, 652], [778], [1036, 1548], [524, 1548], [1036, 1548, 2058]]⟩,
⟨[4, 7, 9],74,[[78, 98, 140, 161], [76, 78], [78], [84, 92], [76, 92], [84, 92, 98], [140, 204], [76, 204], [140, 204, 266], [140, 652], [76, 1100], [2122]]⟩,
⟨[1, 8, 9],648,[[672, 673], [776, 778], [652], [672, 680], [672, 680, 776, 784], [680], [672, 904, 1120, 1288], [776, 904], [904], [1288, 1800], [776, 1800], [672, 784, 1120, 1800, 2128]]⟩,
⟨[4, 6, 11],81,[[82, 83], [83], [82, 83, 84], [84, 113, 140, 161], [97, 113], [113], [161, 225], [97, 225], [82, 84, 97, 140, 225, 266], [84, 97, 140, 161, 266, 786], [97, 1121], [2129]]⟩,
⟨[1, 9, 13],648,[[672, 776, 1120, 1288, 2128, 2193], [776, 778], [652], [656, 664], [664], [656, 664, 672], [672, 904, 1120, 1288], [776, 904], [904], [1288, 1800], [776, 1800], [656, 672, 776, 1120, 1800, 2128]]⟩,
⟨[1, 11, 13],656,[[2192, 2193], [784, 786], [660], [688, 784, 1120, 1288, 2128, 2192], [672, 688], [688], [784, 912, 2128, 2192], [784, 912], [912], [2192, 2704], [672, 1120, 2128, 2704], [2704]]⟩,
⟨[4, 12, 14],84,[[140, 142, 161, 162], [140, 142], [138, 142], [162, 170], [98, 140, 170], [138, 170], [162, 226], [98, 226], [98, 138, 226, 266], [162, 674], [98, 1122], [138, 2186]]⟩,
⟨[6, 8, 13, 14],657,[[660, 661], [660, 661, 1121, 1122], [661], [689, 785, 1122, 1290, 2129, 2193], [673, 689], [689], [785, 913, 2129, 2193], [785, 913], [913], [2193, 2705], [673, 1121, 2129, 2705], [2705]]⟩,
⟨[2, 13, 16],644,[[1156, 1157], [770, 1157, 1281], [1153, 1157], [1156, 1164], [660], [1153, 1185], [1156, 1220], [1092, 1220], [1092, 1153, 1220, 1281], [1156, 1668], [1668], [770, 1092, 1153, 1281, 1668, 2114]]⟩,
⟨[1, 19, 20],672,[[1312, 1313], [800, 802], [2128, 2132], [784, 816, 1288, 1312], [800, 816], [784, 816], [928, 1120, 1312], [800, 928], [928], [1312, 1824], [800, 1824], [784, 1120, 1824, 2128]]⟩,
⟨[2, 19, 20],644,[[770, 1092, 1281, 2118, 2180], [2116, 2118], [2114, 2118], [2180, 2188], [2116, 2132], [770, 802], [2180, 2244], [2116, 2244], [770, 2114, 2244], [2180, 2692], [1092, 2116, 2692], [2692]]⟩,
⟨[1, 17, 21],672,[[2208, 2209], [2144, 2146], [676], [784, 1120, 1288, 2160, 2208], [2144, 2160], [2128, 2160], [2208, 2272], [2144, 2272], [784, 2128, 2272], [2208, 2720], [1120, 2144, 2720], [2720]]⟩,
⟨[4, 17, 21],84,[[98, 102, 161, 164], [100, 102], [98, 102], [116, 140, 164], [100, 116], [116], [164, 228], [100, 228], [98, 140, 228, 266], [164, 676], [100, 1124], [98, 2146]]⟩,
⟨[1, 18, 21],672,[[2208, 2209], [2144, 2146], [784, 788], [784, 1120, 1288, 2160, 2208], [2144, 2160], [2128, 2160], [2208, 2272], [2144, 2272], [784, 2128, 2272], [2208, 2720], [1120, 2144, 2720], [2720]]⟩,
⟨[2, 18, 21],644,[[770, 774, 1281, 1284], [772, 774], [770, 774], [1284, 1292], [772, 788], [2114, 2146], [900, 1092, 1284], [772, 900], [900], [1284, 1796], [772, 1796], [770, 1092, 1796, 2114]]⟩,
⟨[3, 18, 21],532,[[2082, 2083], [2081, 2083], [1036, 1057, 2058, 2083], [2082, 2090], [546, 1036, 1057, 2081, 2090], [2058, 2090], [2082, 2146], [2081, 2209], [788], [2082, 2594], [546, 1057, 2081, 2594], [546, 2594]]⟩,
⟨[4, 18, 21],84,[[98, 140, 161, 270, 276], [268, 270], [266, 270], [276, 284], [268, 284], [98, 266, 284], [276, 340], [140, 268, 340], [340], [276, 788], [268, 1292], [98, 2146]]⟩,
⟨[1, 20, 21],672,[[2208, 2209], [2144, 2146], [2128, 2132], [784, 1120, 1288, 2160, 2208], [2144, 2160], [2128, 2160], [2208, 2272], [2144, 2272], [784, 2128, 2272], [2208, 2720], [1120, 2144, 2720], [2720]]⟩,
⟨[2, 19, 22],644,[[2306, 2307], [2305, 2307], [1092, 1281, 2114, 2307], [2306, 2314], [2305, 2321], [770, 802], [2306, 2370], [770, 1092, 1281, 2305, 2370], [2114, 2370], [2306, 2818], [770, 1281, 2305, 2818], [770, 2818]]⟩,
⟨[3, 20, 22],532,[[546, 1036, 1057, 2062, 2068], [2060, 2062], [2058, 2062], [2068, 2076], [2060, 2076], [546, 2058, 2076], [2068, 2132], [2060, 2188], [2058, 2314], [2068, 2580], [1036, 2060, 2580], [2580]]⟩,
⟨[2, 21, 22],644,[[2306, 2307], [2305, 2307], [1092, 1281, 2114, 2307], [2306, 2314], [2305, 2321], [2114, 2146], [2306, 2370], [770, 1092, 1281, 2305, 2370], [2114, 2370], [2306, 2818], [770, 1281, 2305, 2818], [770, 2818]]⟩,
⟨[3, 21, 22],532,[[2082, 2083], [2081, 2083], [1036, 1057, 2058, 2083], [2082, 2090], [546, 1036, 1057, 2081, 2090], [2058, 2090], [2082, 2146], [2081, 2209], [2058, 2314], [2082, 2594], [546, 1057, 2081, 2594], [546, 2594]]⟩,
⟨[17, 20, 21, 22],676,[[2146, 2150, 2209, 2212], [2148, 2150], [2146, 2150], [2132, 2164, 2188, 2212], [2148, 2164], [2132, 2164], [2212, 2276], [2148, 2276], [2146, 2188, 2276, 2314], [2212, 2724], [1124, 2148, 2724], [2724]]⟩,
⟨[18, 20, 21, 22],788,[[2132, 2146, 2188, 2209, 2318, 2324], [2316, 2318], [2314, 2318], [2324, 2332], [2316, 2332], [2132, 2146, 2314, 2332], [2324, 2388], [2132, 2188, 2316, 2388], [2132, 2388], [2324, 2836], [1292, 2316, 2836], [2836]]⟩,
⟨[19, 20, 21, 22],802,[[2338, 2339], [2337, 2339], [2188, 2209, 2314, 2339], [2338, 2346], [2132, 2146, 2188, 2209, 2337, 2346], [2314, 2346], [2338, 2402], [2146, 2209, 2337, 2402], [2146, 2402], [2338, 2850], [1313, 2337, 2850], [2850]]⟩
]
set_option maxRecDepth 16384 in
def triples : List Tri := [
⟨[1, 5],[8],672,1288,1289⟩,
⟨[2, 5],[9],644,1281,1289⟩,
⟨[3, 5],[8],532,1036,1289⟩,
⟨[4, 5],[6],98,266,1289⟩,
⟨[2, 6],[8],644,1092,1121⟩,
⟨[3, 6],[10],546,1057,1121⟩,
⟨[4, 6],[7],140,161,1121⟩,
⟨[1, 7],[9],672,1120,1100⟩,
⟨[2, 7],[9],644,1092,1100⟩,
⟨[4, 7],[6],140,161,1100⟩,
⟨[1, 8],[6],672,1120,673⟩,
⟨[2, 8],[6],644,1092,673⟩,
⟨[3, 8],[9],1036,1057,673⟩,
⟨[4, 8],[9],140,161,673⟩,
⟨[1, 9],[7],672,1120,652⟩,
⟨[2, 9],[7],644,1092,652⟩,
⟨[3, 9],[8],1036,1057,652⟩,
⟨[4, 9],[10],84,140,652⟩,
⟨[1, 10],[7],784,1288,596⟩,
⟨[2, 10],[8],1092,1281,596⟩,
⟨[3, 10],[7],532,1036,596⟩,
⟨[4, 10],[9],84,140,596⟩,
⟨[1, 11],[12],672,784,786⟩,
⟨[2, 11],[13],644,770,786⟩,
⟨[3, 11],[14],532,1036,786⟩,
⟨[4, 11],[13],140,266,786⟩,
⟨[6, 11],[14],1121,2129,2130⟩,
⟨[7, 11],[15],1100,2122,2130⟩,
⟨[8, 11],[12],673,785,786⟩,
⟨[9, 11],[13],652,778,786⟩,
⟨[10, 11],[18],596,786,594⟩,
⟨[1, 12],[11],672,784,674⟩,
⟨[2, 12],[14],644,1092,674⟩,
⟨[3, 12],[13],532,546,674⟩,
⟨[5, 12],[14],1289,2185,2186⟩,
⟨[7, 12],[16],1100,2122,2186⟩,
⟨[8, 12],[11],673,785,674⟩,
⟨[9, 12],[17],652,674,650⟩,
⟨[10, 12],[13],596,610,674⟩,
⟨[1, 13],[15],672,1120,660⟩,
⟨[2, 13],[11],644,770,660⟩,
⟨[3, 13],[12],532,546,660⟩,
⟨[4, 13],[12],84,98,660⟩,
⟨[5, 13],[15],1289,2185,2193⟩,
⟨[6, 13],[16],1121,2129,2193⟩,
⟨[8, 13],[17],673,660,657⟩,
⟨[9, 13],[11],652,778,660⟩,
⟨[10, 13],[12],596,610,660⟩,
⟨[1, 14],[12],672,1120,1122⟩,
⟨[2, 14],[12],644,1092,1122⟩,
⟨[3, 14],[15],532,546,1122⟩,
⟨[4, 14],[15],84,98,1122⟩,
⟨[5, 14],[12],1289,2185,1290⟩,
⟨[6, 14],[11],1121,2129,1122⟩,
⟨[7, 14],[17],1100,1122,1098⟩,
⟨[9, 14],[10],778,1122,1290⟩,
⟨[10, 14],[15],596,610,1122⟩,
⟨[1, 15],[13],672,1120,1108⟩,
⟨[2, 15],[13],644,1092,1108⟩,
⟨[3, 15],[14],532,546,1108⟩,
⟨[4, 15],[14],84,98,1108⟩,
⟨[5, 15],[13],1289,2185,1297⟩,
⟨[6, 15],[17],1121,1108,1105⟩,
⟨[7, 15],[11],1100,2122,1108⟩,
⟨[8, 15],[10],785,1108,1297⟩,
⟨[10, 15],[14],596,610,1108⟩,
⟨[1, 16],[13],784,1288,1164⟩,
⟨[2, 16],[14],644,770,1164⟩,
⟨[3, 16],[13],532,1036,1164⟩,
⟨[4, 16],[15],84,140,1164⟩,
⟨[5, 16],[18],1289,1164,1161⟩,
⟨[6, 16],[7],1121,1164,1185⟩,
⟨[7, 16],[12],1100,2122,1164⟩,
⟨[8, 16],[9],673,1164,1185⟩,
⟨[9, 16],[14],652,778,1164⟩,
⟨[1, 17],[18],672,784,676⟩,
⟨[2, 17],[19],644,770,676⟩,
⟨[3, 17],[20],546,2058,676⟩,
⟨[4, 17],[19],140,266,676⟩,
⟨[6, 17],[20],1121,2129,1124⟩,
⟨[7, 17],[21],1100,2122,1124⟩,
⟨[8, 17],[18],673,785,676⟩,
⟨[9, 17],[19],652,778,676⟩,
⟨[10, 17],[12],610,676,612⟩,
⟨[12, 17],[20],674,2186,676⟩,
⟨[13, 17],[21],660,2193,676⟩,
⟨[14, 17],[18],1122,1290,1124⟩,
⟨[15, 17],[19],1108,1297,1124⟩,
⟨[16, 17],[8],1185,676,1188⟩,
⟨[1, 18],[17],672,784,788⟩,
⟨[2, 18],[20],770,2114,788⟩,
⟨[3, 18],[19],532,546,788⟩,
⟨[5, 18],[20],1289,2185,1292⟩,
⟨[7, 18],[22],1100,2122,1292⟩,
⟨[8, 18],[17],673,785,788⟩,
⟨[9, 18],[13],652,788,780⟩,
⟨[10, 18],[19],596,610,788⟩,
⟨[11, 18],[20],786,2130,788⟩,
⟨[13, 18],[22],660,2193,788⟩,
⟨[14, 18],[17],1122,1290,1292⟩,
⟨[15, 18],[8],1297,788,1300⟩,
⟨[16, 18],[19],1164,1185,1292⟩,
⟨[1, 19],[21],784,2128,802⟩,
⟨[2, 19],[17],644,770,802⟩,
⟨[3, 19],[18],532,546,802⟩,
⟨[4, 19],[18],84,98,802⟩,
⟨[5, 19],[21],1289,2185,1313⟩,
⟨[6, 19],[22],1121,2129,1313⟩,
⟨[8, 19],[12],673,802,801⟩,
⟨[9, 19],[17],652,778,802⟩,
⟨[10, 19],[18],596,610,802⟩,
⟨[11, 19],[21],786,2130,802⟩,
⟨[12, 19],[22],674,2186,802⟩,
⟨[14, 19],[6],1122,1313,1314⟩,
⟨[15, 19],[17],1108,1297,1313⟩,
⟨[16, 19],[18],1164,1185,1313⟩,
⟨[1, 20],[17],672,2128,2132⟩,
⟨[2, 20],[18],770,2114,2132⟩,
⟨[3, 20],[21],532,546,2132⟩,
⟨[4, 20],[21],84,98,2132⟩,
⟨[5, 20],[18],1289,2185,2188⟩,
⟨[6, 20],[17],1121,2129,2132⟩,
⟨[7, 20],[15],1100,2132,2124⟩,
⟨[9, 20],[10],652,2132,2188⟩,
⟨[10, 20],[21],596,610,2132⟩,
⟨[11, 20],[18],786,2130,2132⟩,
⟨[12, 20],[17],674,2186,2188⟩,
⟨[13, 20],[10],660,2132,2196⟩,
⟨[15, 20],[22],1108,1297,2132⟩,
⟨[16, 20],[15],1164,2132,2188⟩,
⟨[1, 21],[19],784,2128,2146⟩,
⟨[2, 21],[17],644,2114,2146⟩,
⟨[3, 21],[17],1036,2058,2146⟩,
⟨[4, 21],[20],84,98,2146⟩,
⟨[5, 21],[19],1289,2185,2209⟩,
⟨[6, 21],[14],1121,2146,2145⟩,
⟨[7, 21],[17],1100,2122,2146⟩,
⟨[8, 21],[10],673,2146,2209⟩,
⟨[10, 21],[20],596,610,2146⟩,
⟨[11, 21],[19],786,2130,2146⟩,
⟨[12, 21],[8],674,2209,2210⟩,
⟨[13, 21],[17],660,2193,2209⟩,
⟨[14, 21],[22],1122,1290,2146⟩,
⟨[16, 21],[14],1185,2146,2209⟩,
⟨[1, 22],[21],1120,1288,2314⟩,
⟨[2, 22],[18],1092,2114,2314⟩,
⟨[3, 22],[18],532,2058,2314⟩,
⟨[4, 22],[20],84,266,2314⟩,
⟨[5, 22],[14],1289,2314,2313⟩,
⟨[6, 22],[7],2129,2314,2321⟩,
⟨[7, 22],[18],1100,2122,2314⟩,
⟨[8, 22],[9],785,2314,2321⟩,
⟨[9, 22],[20],652,778,2314⟩,
⟨[11, 22],[8],786,2321,2322⟩,
⟨[12, 22],[19],674,2186,2314⟩,
⟨[13, 22],[12],2193,2314,2321⟩,
⟨[14, 22],[21],1122,1290,2314⟩,
⟨[15, 22],[14],1297,2314,2321⟩,
⟨[4, 6],[5],98,266,1121⟩,
⟨[5, 6, 7],[18],1289,1100,1097⟩,
⟨[1, 6],[5],1120,1288,1121⟩,
⟨[2, 6],[10],770,1281,1121⟩,
⟨[5, 7, 8],[10],2185,2122,673⟩,
⟨[6, 7, 8],[9],1121,1100,673⟩,
⟨[5, 6, 9],[10],2185,2129,652⟩,
⟨[1, 7],[10],784,1288,1100⟩,
⟨[2, 7],[5],1092,1281,1100⟩,
⟨[6, 7, 9],[8],1121,1100,652⟩,
⟨[3, 8],[5],546,2058,673⟩,
⟨[5, 8, 9],[18],1289,652,649⟩,
⟨[6, 8, 9],[7],1121,673,652⟩,
⟨[7, 8, 9],[6],1100,673,652⟩,
⟨[5, 6, 10],[9],2185,2129,596⟩,
⟨[3, 7],[6],1036,1057,1100⟩,
⟨[5, 7, 10],[8],1289,1100,596⟩,
⟨[5, 8, 10],[7],1289,785,596⟩,
⟨[6, 8, 10],[17],1121,596,593⟩,
⟨[7, 8, 10],[5],1100,785,596⟩,
⟨[4, 9],[8],140,161,652⟩,
⟨[5, 9, 10],[6],2185,652,596⟩,
⟨[6, 9, 10],[5],2129,652,596⟩,
⟨[7, 9, 10],[20],2122,596,586⟩,
⟨[1, 11],[14],784,1120,786⟩,
⟨[8, 11],[6],785,786,2130⟩,
⟨[2, 11],[15],770,1092,786⟩,
⟨[9, 11],[7],778,786,2130⟩,
⟨[3, 12],[16],546,1036,674⟩,
⟨[4, 12],[11],84,140,2186⟩,
⟨[10, 12],[7],610,674,2186⟩,
⟨[11, 12, 13],[18],786,660,658⟩,
⟨[6, 11],[8],2129,786,2130⟩,
⟨[2, 12],[16],770,1281,674⟩,
⟨[5, 12],[8],2185,674,2186⟩,
⟨[11, 13, 14],[16],2130,2193,1122⟩,
⟨[12, 13, 14],[15],674,660,1122⟩,
⟨[7, 11],[9],2122,786,2130⟩,
⟨[11, 12, 15],[16],2130,2186,1108⟩,
⟨[1, 13],[16],784,1288,660⟩,
⟨[5, 13],[9],2185,660,2193⟩,
⟨[12, 13, 15],[14],674,660,1108⟩,
⟨[3, 14],[11],532,1036,1290⟩,
⟨[4, 14],[16],98,140,1122⟩,
⟨[10, 14],[9],610,1122,1290⟩,
⟨[11, 14, 15],[18],786,1108,1106⟩,
⟨[12, 14, 15],[13],674,1122,1108⟩,
⟨[13, 14, 15],[12],660,1122,1108⟩,
⟨[7, 12],[10],2122,674,2186⟩,
⟨[11, 12, 16],[15],2130,2186,1164⟩,
⟨[11, 13, 16],[14],786,660,1164⟩,
⟨[11, 14, 16],[13],786,1290,1164⟩,
⟨[12, 14, 16],[17],674,1164,1162⟩,
⟨[13, 14, 16],[11],660,1290,1164⟩,
⟨[11, 15, 16],[12],2130,1108,1164⟩,
⟨[12, 15, 16],[11],2186,1108,1164⟩,
⟨[13, 15, 16],[20],2193,1164,1169⟩,
⟨[1, 17],[20],672,2128,676⟩,
⟨[8, 17],[6],673,676,1124⟩,
⟨[14, 17],[12],1122,676,1124⟩,
⟨[2, 17],[21],644,2114,676⟩,
⟨[9, 17],[7],652,676,1124⟩,
⟨[15, 17],[13],1108,676,1124⟩,
⟨[3, 18],[22],532,2058,788⟩,
⟨[4, 18],[17],98,266,1292⟩,
⟨[10, 18],[7],596,788,1292⟩,
⟨[16, 18],[13],1164,788,1292⟩,
⟨[17, 18, 19],[12],676,802,804⟩,
⟨[6, 17],[8],1121,676,1124⟩,
⟨[12, 17],[14],674,676,1124⟩,
⟨[2, 18],[22],1092,2114,1292⟩,
⟨[5, 18],[8],1289,788,1292⟩,
⟨[11, 18],[14],786,788,1292⟩,
⟨[17, 19, 20],[22],1124,1313,2132⟩,
⟨[18, 19, 20],[21],788,802,2132⟩,
⟨[7, 17],[9],1100,676,1124⟩,
⟨[13, 17],[15],660,676,1124⟩,
⟨[17, 18, 21],[22],1124,1292,2146⟩,
⟨[1, 19],[22],1120,2128,1313⟩,
⟨[5, 19],[9],1289,802,1313⟩,
⟨[11, 19],[15],786,802,1313⟩,
⟨[18, 19, 21],[20],788,802,2146⟩,
⟨[4, 20],[22],84,266,2132⟩,
⟨[10, 20],[9],596,2132,2188⟩,
⟨[17, 20, 21],[12],676,2146,2148⟩,
⟨[18, 20, 21],[19],788,2132,2146⟩,
⟨[19, 20, 21],[18],802,2132,2146⟩,
⟨[7, 18],[10],1100,788,1292⟩,
⟨[17, 18, 22],[21],1124,1292,2314⟩,
⟨[12, 19],[16],674,802,1313⟩,
⟨[17, 19, 22],[20],676,802,2314⟩,
⟨[17, 20, 22],[19],676,2188,2314⟩,
⟨[18, 20, 22],[11],788,2314,2316⟩,
⟨[19, 20, 22],[17],802,2188,2314⟩,
⟨[14, 21],[16],1122,2146,2209⟩,
⟨[17, 21, 22],[18],1124,2146,2314⟩,
⟨[18, 21, 22],[17],1292,2146,2314⟩,
⟨[19, 21, 22],[14],1313,2314,2337⟩,
⟨[9, 14],[4],778,1122,1802⟩,
⟨[9, 20],[4],652,2132,2700⟩,
⟨[14, 21],[4],1122,2146,3170⟩,
⟨[6, 11],[1],2129,786,2131⟩,
⟨[7, 11],[2],2122,786,2138⟩,
⟨[7, 12],[3],2122,674,2250⟩,
⟨[6, 17],[1],1121,676,1125⟩,
⟨[12, 17],[1],674,676,678⟩,
⟨[7, 17],[2],1100,676,1132⟩,
⟨[13, 17],[2],660,676,692⟩,
⟨[7, 18],[3],1100,788,1356⟩,
⟨[13, 18],[3],660,788,916⟩
]
set_option maxRecDepth 16384 in
def groups : List Group := [
⟨[],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[1],[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[2],[1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[3],[1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[4],[1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[5],[1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[6],[1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[7],[1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[8],[1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[9],[1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[10],[1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[11],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[12],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[13],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[14],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[15],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[17],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22]⟩,
⟨[18],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22]⟩,
⟨[19],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22]⟩,
⟨[20],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22]⟩,
⟨[21],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22]⟩,
⟨[22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]⟩,
⟨[5, 6],[1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 7],[1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[6, 7],[1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 8],[1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[6, 8],[1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[7, 8],[1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 9],[1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[6, 9],[1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[7, 9],[1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[8, 9],[1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 10],[1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[6, 10],[1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[7, 10],[1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[8, 10],[1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[9, 10],[1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 11],[1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[6, 12],[1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[11, 12],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[7, 13],[1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[11, 13],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[12, 13],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[8, 14],[1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[11, 14],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[12, 14],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[13, 14],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[9, 15],[1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[11, 15],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[12, 15],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[13, 15],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[14, 15],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[10, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[11, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[12, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[13, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[14, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[15, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 17],[1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22]⟩,
⟨[11, 17],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22]⟩,
⟨[6, 18],[1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22]⟩,
⟨[12, 18],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22]⟩,
⟨[17, 18],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22]⟩,
⟨[7, 19],[1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22]⟩,
⟨[13, 19],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22]⟩,
⟨[17, 19],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22]⟩,
⟨[18, 19],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22]⟩,
⟨[8, 20],[1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22]⟩,
⟨[14, 20],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22]⟩,
⟨[17, 20],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22]⟩,
⟨[18, 20],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22]⟩,
⟨[19, 20],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22]⟩,
⟨[9, 21],[1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22]⟩,
⟨[15, 21],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22]⟩,
⟨[17, 21],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22]⟩,
⟨[18, 21],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22]⟩,
⟨[19, 21],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22]⟩,
⟨[20, 21],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22]⟩,
⟨[10, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]⟩,
⟨[16, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21]⟩,
⟨[17, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21]⟩,
⟨[18, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21]⟩,
⟨[19, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21]⟩,
⟨[20, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21]⟩,
⟨[21, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
⟨[5, 6, 8],[1, 2, 3, 4, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 7, 9],[1, 2, 3, 4, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[6, 7, 10],[1, 2, 3, 4, 5, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[8, 9, 10],[1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[11, 12, 14],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[11, 13, 15],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[12, 13, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[14, 15, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 11, 17],[1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22]⟩,
⟨[6, 12, 18],[1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22]⟩,
⟨[7, 13, 19],[1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22]⟩,
⟨[8, 14, 20],[1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22]⟩,
⟨[17, 18, 20],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22]⟩,
⟨[9, 15, 21],[1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22]⟩,
⟨[17, 19, 21],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22]⟩,
⟨[10, 16, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21]⟩,
⟨[18, 19, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21]⟩,
⟨[20, 21, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
⟨[1, 5, 6, 8],[2, 3, 4, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[2, 5, 7, 9],[1, 3, 4, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[6, 7, 8, 9],[1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[3, 6, 7, 10],[1, 2, 4, 5, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 7, 8, 10],[1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 6, 9, 10],[1, 2, 3, 4, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[4, 8, 9, 10],[1, 2, 3, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[1, 11, 12, 14],[2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[2, 11, 13, 15],[1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[12, 13, 14, 15],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[3, 12, 13, 16],[1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[11, 13, 14, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[11, 12, 15, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 20, 21, 22]⟩,
⟨[4, 14, 15, 16],[1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22]⟩,
⟨[1, 17, 18, 20],[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22]⟩,
⟨[2, 17, 19, 21],[1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22]⟩,
⟨[18, 19, 20, 21],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22]⟩,
⟨[3, 18, 19, 22],[1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21]⟩,
⟨[17, 19, 20, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21]⟩,
⟨[17, 18, 21, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20]⟩,
⟨[4, 20, 21, 22],[1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
⟨[1, 5, 6, 8, 11, 12, 14],[2, 3, 4, 7, 9, 10, 13, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[2, 5, 7, 9, 11, 13, 15],[1, 3, 4, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[3, 6, 7, 10, 12, 13, 16],[1, 2, 4, 5, 8, 9, 11, 14, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[4, 8, 9, 10, 14, 15, 16],[1, 2, 3, 5, 6, 7, 11, 12, 13, 17, 18, 19, 20, 21, 22]⟩,
⟨[1, 5, 6, 8, 17, 18, 20],[2, 3, 4, 7, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22]⟩,
⟨[1, 11, 12, 14, 17, 18, 20],[2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 19, 21, 22]⟩,
⟨[2, 5, 7, 9, 17, 19, 21],[1, 3, 4, 6, 8, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22]⟩,
⟨[2, 11, 13, 15, 17, 19, 21],[1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 22]⟩,
⟨[3, 6, 7, 10, 18, 19, 22],[1, 2, 4, 5, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21]⟩,
⟨[3, 12, 13, 16, 18, 19, 22],[1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 20, 21]⟩,
⟨[4, 8, 9, 10, 20, 21, 22],[1, 2, 3, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
⟨[4, 14, 15, 16, 20, 21, 22],[1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19]⟩,
⟨[1, 5, 6, 8, 11, 12, 14, 17, 18, 20],[2, 3, 4, 7, 9, 10, 13, 15, 16, 19, 21, 22]⟩,
⟨[2, 5, 7, 9, 11, 13, 15, 17, 19, 21],[1, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22]⟩,
⟨[3, 6, 7, 10, 12, 13, 16, 18, 19, 22],[1, 2, 4, 5, 8, 9, 11, 14, 15, 17, 20, 21]⟩,
⟨[4, 8, 9, 10, 14, 15, 16, 20, 21, 22],[1, 2, 3, 5, 6, 7, 11, 12, 13, 17, 18, 19]⟩
]
set_option maxRecDepth 16384 in
def keys : List Nat := [
257,
258,
161,
259,
260,
261,
162,
163,
262,
263,
264,
265,
266,
267,
164,
165,
268,
269,
270,
271,
272,
273,
166,
167,
168,
169,
69,
70,
170,
46,
47,
89,
90,
91,
171,
92,
115,
48,
274,
172,
173,
275,
276,
277,
116,
278,
117,
279,
174,
175,
176,
177,
280,
281,
178,
179,
282,
118,
283,
119,
284,
180,
285,
286,
33,
181,
120,
287,
182,
288,
34,
31,
289,
290,
71,
183,
121,
184,
291,
122,
49,
185,
186,
93,
292,
187,
50,
16,
51,
188,
189,
293,
294,
123,
190,
72,
17,
124,
125,
126,
191,
295,
192,
296,
24,
193,
52,
73,
74,
127,
297,
128,
194,
129,
195,
130,
298,
94,
131,
196,
132,
299,
133,
300,
134,
301,
197,
95,
75,
96,
302,
198,
97,
98,
135,
303,
304,
305,
306,
199,
136,
137,
200,
201,
202,
138,
139,
203,
204,
205,
206,
307,
32,
18,
53,
54,
19,
207,
20,
55,
35,
21,
25,
8,
140,
141,
142,
208,
209,
143,
36,
76,
99,
210,
56,
37,
308,
77,
26,
144,
211,
27,
10,
38,
145,
11,
28,
12,
146,
39,
29,
7,
40,
212,
22,
213,
309,
310,
311,
312,
100,
313,
314,
214,
315,
316,
317,
78,
318,
319,
320,
321,
101,
215,
216,
217,
322,
41,
323,
324,
147,
218,
148,
219,
220,
221,
102,
325,
326,
57,
327,
328,
149,
329,
58,
222,
330,
223,
331,
224,
225,
332,
333,
334,
226,
335,
336,
337,
150,
338,
103,
104,
227,
105,
79,
228,
339,
59,
106,
340,
341,
107,
60,
108,
109,
342,
343,
344,
229,
230,
345,
151,
152,
346,
347,
231,
348,
349,
350,
153,
351,
61,
80,
352,
232,
353,
233,
354,
355,
234,
110,
9,
111,
356,
357,
154,
358,
359,
235,
155,
360,
236,
361,
362,
363,
364,
365,
366,
367,
368,
369,
370,
371,
372,
373,
374,
375,
376,
377,
378,
379,
380,
381,
382,
383,
384,
385,
386,
387,
388,
389,
390,
391,
392,
393,
394,
395,
396,
397,
398,
399,
400,
401,
402,
403,
404,
405,
406,
407,
408,
409,
410,
411,
412,
413,
414,
415,
416,
417,
418,
419,
420,
421,
422,
423,
424,
425,
426,
427,
428,
429,
430,
431,
432,
433,
434,
435,
436,
437,
438,
439,
440,
441,
442,
443,
444,
445,
446,
447,
448,
449,
450,
451,
452,
453,
454,
455,
456,
457,
458,
459,
460,
461,
462,
463,
464,
465,
466,
467,
468,
469,
470,
471,
472,
473,
474,
475,
476,
477,
478,
479,
480,
481,
482,
483,
484,
485,
486,
487,
488,
489,
490,
491,
492,
493,
494,
495,
496,
497,
498,
499,
500,
501
]
set_option maxRecDepth 16384 in
def words : List Nat := [
0x1034350642203c2306c2408c5802c3405c36094590002d0ac29084ec7d010190122c8050b4070b803110271680d0d4190880f08c1b090231600b0d0170d8251641e01c081b81c130000b42b0a421055f5,
0x10d0170d8251641f0181d3a0213b0000b42b0a4147dde4021cf000200781c06818058140880c0980a038290082b018040b424048107d9f004cce0444b055f50206e0704c078070142d01c2e00c4409c5a,
0x11642316003110050b4070b8000b42b0a4ed190117bc00090220801e0701a060160380c02806010020b42b0a4150242604df87d8133381112c050b4070b803110271680d0d4190880f08c1b090231600b,
0x10b8151880b0240d2381f018211301702c0322c273a41d1b8090681b098190dc110281306c293b4000b42b091f97e00802012398147dc1f0181d3a0213b0170d80b0d01b0900f08c190880d0d42716825,
0x106c1b09819244000b428098257e9e30896203c98091f906c2600c8b0643705c0b09ce90844c07c060348e02c090440a0746e0546204c1b0241a0a4ed01c2e0142d0002d0ac1d6f4235840f240050b407,
0x1018040b422085fc5f8156dc000a0260902a0601e0701a058120400e0200c02802018040b422081fb6e80d094235780f260214b8154b4074b005214030640b0241f0181d0702b074090681702c1102813,
0x10a8180781c0681604810038080300a008060a02d098047f9fc081fb000260902a0601e0701a058120400e0200c02802018280b404089fd734146e0000a0260901e0701a060160a812040080380c02802,
0x105c0b0440a04c1b0144508c4f098500002d0a0241bdfe0342503c9001cd20148f095fa06c260649100c1902c0907c060741c0ac1d0241a05c0b0440a04c1b0002d0a026141b9084840545d089fd00024,
0x11a4241bc26140000b4280680e801e1019ce00028088200781c0681805814048100a8250280809c040082d0380c7fdbb06c260643c03425084cc054c903c9001cd200c1902c0907c060741c0ac1d0241a,
0x10f0211a4030640b0241f0181d0702b074090681702c110281306c051142313c26140241bc000b428068ee7fc150e80d094030640b0241f0181d0702b074090681702c110281306c051142313c190f021,
0x107c060741c0ac1d0002d0a0ef7cc0c13414380030640b0241f0181d0702b074090681702c110281306c051142313c063ac241bc200f0180981a3b826140000b42803e017b40c1340659c142600e80019,
0x104c0d0940f0481f0181d0700523c2539c1702c1102813020090442b074283bc000b427809ee0543a0342503e010803c018eb06026068ee0906f08c4f014450985005c0b0440a04c1b0241a00c1902c09,
0x10002d001bc08d5f0649109e020148f094e705c0b0440a0342506c1404c080840703c12054130241101ca90a0ef07c0602c090741c00c190002d0aa03788190f022580030640b024072a42101c1b05015,
0x11f8000a42400e066b023198108102d000000a8200781c0681805814048240380402808018260a40c00a056b8225f02d000000902a0801e0701a06016050120300e0100a020060982900810812030ac1d,
0x1032096b4117242d0000009824074200781a03016050120380a02029018040082a088188202208c6a06205000200782a0680205814048240380402808018260a41c032070d423594000a402034f033423,
0x1000250081d1c209034f000e060153205c3602c3401c1f03c120840707c1804c080241106c14054130b4000002a0a42609029820190882320c1c81c000782a0680205814048240380408008018260a40a,
0x10a42d000000a829098160300a00a0b6bc111280707c0f0482101c1f06013020090441b0501504c050ec1926c1d1c0240a42d000000a829098160300a008228282208c6a000290701926d660606708861,
0x1064b4088cd00a0b01c1f03c120840707c1804c080241106c14054130143b090290b4000002a0a4260580c02a0c72811198228281926c1d1c00707c0f0482101c1f06013020090441b0501504c050ec24,
0x17a40a054191a810550023c01d03c220d40c8340707c0f0482101c1f06013020090441b0501504c050ec240a42d000000a829098163c44a08c660406b02a0c090290002a0a4260580c835de074b904473,
0x103c120840707c1804c080241106c14054130b4000002a0a42683df102815040db01c1f03c120840707c1804c080241106c14054130143b0087006067088610706c058f1090290b4000002a0a4260360e,
0x107c18054130241101c1f0b4000002a0a40131c106c02d00000090220801e0701a010160501209c0e0300a020060a42a00818841ea02c6b044280360e0606700870088610706c058f10143b0902901c1f,
0x10280809c040a80206e125ec0f6a02d000000a024088200781c0181805814048100300a020270102a0081a846100955608d55074ca0648a05c890348802c870150e00d0d09a0f06c1404c080840703c12,
0x13200d2200b21c09318054c0034bc290042d000000a8240882700a1206a1100024088200781c0181805814048100300a020270a02a0100284dc8039a90b40000028090220801e07018058140481003006,
0x1090220801e070160602a050120300a02006010020401a85591039750b4000002809824088200781c058140482a0180c02808010180081006e1484c1131c2133015324074c41f32c1d328192281722413,
0x1060020500686184039700b4000002809824060200781c06816048140080c028080a80408806046178541b8500009824088200781c058140482a0a00c028080101800806042165a00f5bc2d000000a026,
0x10901e07016098120a8280300a0200406002080148684d0396b0b4000002809824088200781c06818058140482a02004028020301001e1985c1b1e41085800090220801e07016098120a8280300a02004,
0x109824088180781c06816048060a00c028080a804008150821c630105c82d000000a026090220601e0701a05812018150300a0202a010020800e86cb103c4d0000c054073ca1906cb60447401a1800022,
0x101008054f33c8066742d000000a026090220781c0a818058120400e0300a0202101002068158761c01cf206cb80521a000240781c058260482a0a00c0282201018008080809c62c115000e86c2d00000,
0x10a8040082106e1f5e0072fc0f0cc11120202702900427008153cc2d000000a824088160300a0081c0601e048040201a87a1d06cb803c33044480809c0a40109c020002a090220580c028020701807812,
0x10701a06016050020280e030060a812010098861f06a1e054f30444803c330809c0001e07016098120a8280300a088240600201008880b6019a00b40000028098240881e0701805814048100380c02808,
0x10250301ca0012220b400000160981c0a8280300a0882406002078123d221054b20852706c7803d1401d04022200001c058260782a0a00c02822090180081201222458105b02d000000a026090220801e,
0x10300a0202a010020500689187054d80453b0250701d0606c300844901451048f40a40109c020b4000002a090220580c02802070180780f88c63038ae0000a04c051456a0852606c46055180451503d13,
0x104c0e0300a0a02a0100202006899c10418d0b4000002809824088200781c068180582a0380c028130180400808056254e4102bc000281301c9d620105c42d000000a026090220801e0701a0601604c0e,
0x1014510844906c30048f4000260702a0a00c028220901600818078f5758142c010190088982d00000090220801e0701a0601604c0e0300a0a02a098020100689e250522400026090220801e0701a06016,
0x100028098240881c0a81805814048100380c028080181f008040822966005144211241b0c0071e8092f40f1ec111f0151f41e3d429004270082d000000a824088160300a0081c060138a22701c9d03e23,
0x1090160081c0609e4941b118048a800090220702a06016050120400e0300a020260a0020181f8ada206c95082290b40000026090220702a06016050120400e0300a020060a00207c048a99b069770b400,
0x10880606a2d6681b52021540151f40f1ec071e8051dc1108413078093641827829004270082d000000a824088160300a0081c07e2c8ac138a0111f0151f40f1ec092f4071e81e3d4000982a0a00c02822,
0x105828048100100c02808064020881401a2f7102064c2d000000a026090220a81e07016050120400e0300a02019010020181b8b99f081740b40000028098240a80e0781c05814048100100c0280806402,
0x10442104c1e024d90609e0a40109c0207e2c0002a090220580c028020700e8c5da080920691e01a2f0b400000240a8260781c05828048100100c02808064020880e052308b81a8b400098240a80e0781c,
0x1064716581b514070e40929011084130781524c0f0c805370213841c0f427008290042d000000a824088160300a0081907a32134062640e8c418278000a8280300a08824058260081c0f6300549301477,
0x1714206702d000000a0260902207c1a06016050120a80e0300a0740601002040088cdd90694a07a32014dc05493084e104c1e04421024a403c3201c390703d09c020a4010b4000002a090220580c02802,
0x10280207cf68d0111f0155240f0c8070e4051701b37c1c0f42700829004191c4000a824088160300a0081f04a3577420374088cc2d00000098240881f06818058140a02a0380c0281d018040081204234,
0x1170191c4152f0131b4092e81f3d81c0f427008290042d000000a824088160300a008118d9e804064080dd0206d050bb04a3506cdf03c3201c390145c064710703d09c020a4010b4000002a090220580c,
0x10854e06a370b400000260901e0200406016050120400e0300a074280a822018028e1a1081760b4000002809824078080101805814048100380c0281d0182a0880206a37650211201b1e40f0c8070e405,
0x140409408111cc1d2e4192d0132b41545c023dc27008290042d000000a824088160300a0381e8e6380463604c6d054bc024ba07cf60145c0647101c3903c320703d000280302a0882405826028023dd97,
0x10801e0701a060160400b0300e020060a802010128ecaa044730000c02c030fcd8051370491203a3907e3a008f7000280a822090160980c0283e2542051c1a490000a00307e3a5a4212f81b4840540007,
0x109824088200781c068180582a0400e030080180202c1404cf88ec0516c090bc2105c030fc071c81d0c4191941b2dc0a0f82700829004000a82408816030100381e04a3c624145b42d000000a02609022,
0x1008290042d000000a8240881603012040f9250130c0000580b06c403e015358128f01b2dc090bc2105c030fc071c81d0c4191940a0f82700829004000a82408816030100381e8f4ae011850b40000028,
0x14d0090bc2105c030fc1f11c1b1000516c071d01d0c419084103e40a0f827008290042d000000a824088160301203e3e600154f41d0c40e8f4071c819194090bc2105c030fc1f11c1b1000516c0a0f827,
0x10a026090220801e0701a060160501003008018130082a02c0f901820553e03e3e074310642101c74040f90145b0242f0841700c3f07c4706c400283e09c020a4010b4000002a090220580c04a3f75014,
0x1904072bc113541d1b41535819078128fc1f11c1b100030fc2105c090bc0a0f8000a8220902809816030169000e3e00009824088200781c068180582a0401303008018020a00b05241744046fc2d00000,
0x1000000a026090220801e0701a06016050120200e02c060a80d0100290dd505136044d500cad07c10014a101ca20841706c40064b50740f024ac03cd30301609c020a4010b4000002a090220580b04e42,
0x1908092b0192d41b1002105c0f34c07288052841f0401d03c0c0582700829004000a8240881602c2a740102a80290c2d0000009824088200781c0681805814048080380b0a02a03406012446f8105fc2d,
0x1080180181491d810453503a450b40000026090220801e0701a060160a0120282a020060080d05004919830416e0b4000002809824088200781c06818058140480a0a808018020340403a45910154f013,
0x10002a090220581206820060069258a03dc00b4000002809824088200781c06818058120180a0200d010020a81504248918053501f0401d03c030540909c0b0a80c0582700829004000a824088160481a,
0x10824b74c0e2c4142ac1141405280069241f0401d03c030540909c0b0a80c05827008290042d000000a824088160481a0801892a48015110453f0524707c100740f00c150242702c2a0301609c020a401,
0x1058123e8990603301cbf038c00824b0301609c020a4010002a090220581206a4c63c15480072480f47c11084051dc189281f0401d03c030540909c0b0a80c05827008290042d000000a824088160481a,
0x1054d70301609c020a4010145101c9d048fa02c2a0b4000002a090220580f935e701899050e006033038c008122044790144606a4c07c100740f00c150242702c2a0301609c020a4010b4000002a09022,
0x10242700c1502c2a0740f07c100301600022090280a8260582b4e8106182d000000a026090220801e0701a06016050130080a020060102a0340e939d20413807c1000c15024270641e06c30084490740f,
0x10300a0764f7940a05418470211201b42c134200f2cc05350072ac1c46c0258c1036c1f0400942415080160ac27008290042d000000a8240880d1064e03e4d01c9d01451054d70844906c300641e048fa,
0x109c020a4010002a090220481a080199459000d410764f0b40000026090220801e06814048100381905c080a0040a80c0180a941c200dd70b4000002809824088200781a050120400e06417020060102a,
0x10a81a06014048100380c018080080405c0a07e536541c5cc2d000000a026090220801805c1a050120400e0302a02006010020281e94a5001c9202c6507d4605420044280344103c3801475024760582b,
0x16381d0c41f11c0a9502d00000090220801805c1a050120400e0302a0202801026008069565307a5200026090220801805c1a050120400e0302a02028010020180a950de071990b400000280982408820,
0x10a026090220081c06821050120400e0300a020060a8170101895e5500d190665105420044280344101c5203c3801475024760582b09c020a4010002a090220481a0825648c1f3781c468000901701c52,
0x12f820958091d8051d415080110a00d104071480f0e0160ac2700829004000a82408812068fb7701e52c1895c2d0000009824088020701a08414048100380c028280182a05c080125853c1e6782d00000,
0x10700806014048100380c028020182a05c1b0125a76c1c5301f2540543015080110a00d104071480f0e00b2500328c091e019368160ac27008290041a3ec2d000000a82408812086599601d5340b05c03,
0x12501a3ec0f0e015080110a00d10407148160ac2700829004000a82408812971d8079420125a0b40000026090220801c02018050120400e0300a0a0060a8170081b96dc3079920b400000280982408820,
0x19742700829004000a824088fc7980a18c04590210cc1e2cc03428092c01d2ec0e50c190781a4741297007148110a00d10415080160ac2d00000090280a82209a5d96c1d51021964091e0193680328c0b,
0x10380c0a8020180408c260226068c0a5e42d000000a0260901e0701a0602a050120080e0301008c06010200201697dc6029a40b40000028098240801e0701a06014048100380c0a8020180408c0805e5e,
0x100c7e088fc0a4010b4000002a090fd98009304031f8071fc0d2001d20c212101120405388131a00f3081f1381b30c151741920829004223f0000a82409a6197c17978000a0240801e0701a0601404810,
0x12080d200052140b31017314290040738c150e80f178211a41317c1b180243f42d000000a823989aa05c8902c87024c609a610545d07c4e04c68014e2084840748306cc3064820448103cc20348001c7f,
0x1000000a02a088200781c0680805814048020281003806010250980d991a60617a0b400000280a8200781c068080581404802038100282201804094260326369c093041d19c111982754c1f1380354419,
0x10a4010b4000002a00dab0648a0348809a650b400000200781c0680805814048020381002822018040942a0a2669900c98c000a8200781c0680805814048020381002822018040942809a6571c186942d,
0x10342d000000942899c4c0a80307405000210348e0a803074050000d031330b4000a8030001d0166607c8602552074610444a00d2b08e6204c5f084690543a01ce306c6005cc503c5e02cc401485090fd,
0x13941b1800f178092a00729c05298032942a00c0d0301d014210342d000000940e6d02756403294052980729c092a0171b0150e80f1781317c1b180190dc0b1ac1f21811128233942a00c0d0301d01421,
0x10940e074050a8030b400000220a4fe12c106d825038210341d0140d0302d0002a00c000781a0601605012098080a40e088040180202a68780265702899c1f2180b1ac190dc111281317c150e8171b023,
0x101028008139a9b20797d0b4000940e074050340c0840d0a803000220281a06016050260400e0a00801804008129a668054e605c3602c3404c080649b09d5d0255a07c1800c4403c2306c240148c01c8d,
0x101c8d024cf064370444b054620a4fe0a8030002209a6c9a8129a4000281a06016050220400e0a00801804098029adb107dcb0b4000940e0840d074050340c0a803000260881006016050080380a06806,
0x1088040000314db505c9702c9600d5807ccb04cc809a6c064370444b05462024cf0a4fe01c8d0148c06c2403c230a8030340c074050840d0940e0b400000220126b05cd102cd000c8b03c2306c240148c,
0x1088040001a05812078270380a9b47f088040a4420000715c5d088040642c000151595b0642c0a80308804000291086a0740508804000190b0810940e0880400011155100a80308804000091510f0a803,
0x115415158190b01d0142103425038291082d0000009c1a3fe6d02c9604c6805c9707c4e08804000270680e9b9df011cc0b4000a4420940e0840d074050642c05456044550340c0245401c5700c530a803,
0x1058460109a068ff088040a80300c5301c57024540340c04455054560642c074050840d0940e0a4420b4000002703e6f7ac0a18c043a81255c0e9b81725c1f138220102a00c0314c0715c091500d03011,
0x104c6803e6f058460109a078e4068ff088040002710c96029ec0b4000a4420940e0840d074050642c05456044550340c0245401c5700c530a803088040000507c2706c170480e9c1f20286304838078e4,
0x100c0f9d40527c009dc9a088040149f0001b9d8ea088040149f0000f9d52a0880409c430001f9d1290880409c43000139cd280880409c430000527cd10a80309c43000179c8d00a80309c430000b9c670,
0x16cc2d000291082710c25038210341f9d01d0141b9d8179c8151580b9c4139cc111540314c0d0300715c09150190b0220102a
]
def formula := (spans.map spanClause ++ triples.map triClause) ++ groups.map exactClause
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem all_spans : spans.all spanGood=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem all_triples : triples.all triGood=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem impossible : ¬ FormulaSat formula :=
  checkW_sound formula keys 10 words (by decide +kernel)

theorem first_owner {chosen region} (O : FlatOwner chosen region) :
    ∃ g∈groups, Matches chosen g := by
  classical
  by_contra h
  apply impossible
  refine ⟨chosen,?_⟩
  intro c hc
  rcases List.mem_append.mp hc with hp | he
  · rcases List.mem_append.mp hp with hs | ht
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
      exact reject_neg _ _ (span_excludes O (List.all_eq_true.mp all_spans _ hw))
    · obtain ⟨t,hw,rfl⟩ := List.mem_map.mp ht
      apply clause_or
      by_cases yes : AllOn chosen t.lo
      · exact Or.inr (accept_pos _ _ (tri_implies O (List.all_eq_true.mp all_triples _ hw) yes))
      · exact Or.inl (reject_neg _ _ yes)
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp he
    apply clause_or
    by_cases first : AllOn chosen g.included
    · right
      apply accept_pos
      by_contra no
      apply h
      refine ⟨g,hg,first,?_⟩
      intro i hi
      cases eq : chosen i
      · rfl
      · exact False.elim (no ⟨i,hi,eq⟩)
    · exact Or.inl (reject_neg _ _ first)
end PEqualNP.Outside.L_pcx_120.Oldest

namespace PEqualNP.Outside.L_pcx_118.Bridge

open Relation Classical

abbrev Walk (E : ℕ → ℕ → Prop) := Relation.ReflTransGen E

theorem walk_le {E : ℕ → ℕ → Prop} (dec : ∀ {i j}, E i j → j < i)
    {i j : ℕ} (w : Walk E i j) : j ≤ i := by
  induction w with
  | refl => exact Nat.le_refl _
  | tail _ e ih => exact (Nat.le_of_lt (dec e)).trans ih

theorem walk_sub {E E' : ℕ → ℕ → Prop} (sub : ∀ {i j}, E i j → E' i j)
    {i j : ℕ} (w : Walk E i j) : Walk E' i j := by
  induction w with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (sub e)

theorem clash {E : ℕ → ℕ → Prop} (dec : ∀ {i j}, E i j → j < i)
    {r c d : ℕ} (rc : E r c) (rd : E r d) (ne : c ≠ d)
    {A : ℕ → Prop} (ac : A c) {x : ℕ}
    (wc : Walk (fun i j => E i j ∧ A j) c x) (wd : Walk E d x) :
    ∃ p q m, (p = r ∨ Walk E c p) ∧ (q = r ∨ Walk E d q) ∧
      E p m ∧ E q m ∧ p ≠ q ∧ A m ∧ Walk E c m ∧ Walk E d m := by
  induction wc with
  | refl =>
    rcases wd.cases_tail with e | ⟨q, wq, eq⟩
    · exact False.elim (ne e)
    · have lt : q < r := (walk_le dec wq).trans_lt (dec rd)
      exact ⟨r, q, c, Or.inl rfl, Or.inr wq, rc, eq, (Ne.symm (ne_of_lt lt)),
        ac, .refl, wd⟩
  | @tail u v wu he ih =>
    have wcu : Walk E c u := walk_sub (fun h => h.1) wu
    have lu : u < r := (walk_le dec wcu).trans_lt (dec rc)
    rcases wd.cases_tail with e | ⟨q, wq, eq⟩
    · subst v
      exact ⟨u, r, d, Or.inr wcu, Or.inl rfl, he.1, rd, ne_of_lt lu, he.2,
        .tail wcu he.1, .refl⟩
    · by_cases hp : u = q
      · subst q
        exact ih wq
      · exact ⟨u, q, v, Or.inr wcu, Or.inr wq, he.1, eq, hp, he.2,
          .tail wcu he.1, wd⟩

theorem same_entry {E : ℕ → ℕ → Prop} (dec : ∀ {i j}, E i j → j < i)
    {r c d z : ℕ} (rc : E r c) (rd : E r d) (ne : c ≠ d)
    (unique : ∀ p q m, (p = r ∨ Walk E c p) → (q = r ∨ Walk E d q) →
      E p m → E q m → p ≠ q → m = z)
    {A : ℕ → Prop} (ac : A c) {x : ℕ}
    (wc : Walk (fun i j => E i j ∧ A j) c x) (wd : Walk E d x) : A z := by
  obtain ⟨p, q, m, hp, hq, ep, eq, neq, am, _, _⟩ := clash dec rc rd ne ac wc wd
  exact unique p q m hp hq ep eq neq ▸ am

theorem swap_entry {E : ℕ → ℕ → Prop} (dec : ∀ {i j}, E i j → j < i)
    {r c d z : ℕ} (rc : E r c) (rd : E r d) (ne : c ≠ d)
    (unique : ∀ p q m, (p = r ∨ Walk E c p) → (q = r ∨ Walk E d q) →
      E p m → E q m → p ≠ q → m = z)
    {A : ℕ → Prop} (ad : A d) {x : ℕ}
    (wd : Walk (fun i j => E i j ∧ A j) d x) (wc : Walk E c x) : A z :=
  same_entry dec rd rc ne.symm
    (fun p q m hp hq ep eq hne => unique q p m hq hp eq ep hne.symm) ad wd wc

section semantic

variable {α κ : Type}
variable {E : ℕ → ℕ → Prop} (dec : ∀ {i j}, E i j → j < i)
variable {r c d : ℕ} (rc : E r c) (rd : E r d) (ne : c ≠ d)
variable (bad : α → κ → Prop) (point : κ → α → Prop) (leaf : κ → ℕ)
variable (B : α → ℕ → Prop) (side : α → Bool)
variable (one : ∀ {a k}, point k a → ∀ j, bad a j ↔ j = k)
variable (branch : ∀ a, B a (if side a then c else d))
variable (route : ∀ a i, B a i →
  ∃ j, bad a j ∧ Walk (fun u v => E u v ∧ B a v) i (leaf j))
variable (points : ∀ k, ∃ a, point k a)

def Common (E : ℕ → ℕ → Prop) (c d : ℕ) (u : ℕ) : Prop :=
  Walk E c u ∧ Walk E d u

def Forced (bad : α → κ → Prop) (point : κ → α → Prop) (side : α → Bool) (a : α) : Prop :=
  (∃ k, point k a ∧ ∃ b, point k b ∧ side b ≠ side a) ∨
  (∀ k, bad a k → ∀ b, point k b → side b ≠ side a)

include branch route one in
theorem criticalSide {a k} (ha : point k a) :
    Walk (fun u v => E u v ∧ B a v) (if side a then c else d) (leaf k) := by
  obtain ⟨j, hj, w⟩ := route a _ (branch a)
  have eq := (one ha j).1 hj
  simpa [eq] using w

include branch route one points in
theorem forced_common {a} (ha : Forced bad point side a) :
    ∃ k, bad a k ∧ Common E c d (leaf k) ∧
      Walk (fun u v => E u v ∧ B a v) (if side a then c else d) (leaf k) := by
  have mk : ∀ {k b}, bad a k →
      Walk (fun u v => E u v ∧ B a v) (if side a then c else d) (leaf k) →
      point k b → side b ≠ side a →
      ∃ k, bad a k ∧ Common E c d (leaf k) ∧
        Walk (fun u v => E u v ∧ B a v) (if side a then c else d) (leaf k) := by
    intro k b bk wa pb hn
    have wb := criticalSide bad point leaf B side one branch route pb
    refine ⟨k, bk, ?_, wa⟩
    have ua := walk_sub (fun h => h.1) wa
    have ub := walk_sub (fun h => h.1) wb
    cases ea : side a <;> cases eb : side b <;> simp_all [Common]
  rcases ha with ⟨k, ka, b, kb, hn⟩ | ha
  · exact mk ((one ka k).2 rfl) (criticalSide bad point leaf B side one branch route ka) kb hn
  · obtain ⟨k, bk, wa⟩ := route a _ (branch a)
    obtain ⟨b, kb⟩ := points k
    exact mk bk wa kb (ha k bk b kb)

include dec rc rd ne branch route one points in
theorem entry_exists {a} (ha : Forced bad point side a) :
    ∃ p q m, (p = r ∨ Walk E c p) ∧ (q = r ∨ Walk E d q) ∧
      E p m ∧ E q m ∧ p ≠ q ∧ B a m ∧ Common E c d m := by
  obtain ⟨k, _, ⟨wc, wd⟩, w⟩ := forced_common bad point leaf B side one branch route points ha
  cases h : side a
  · simp [h] at w
    obtain ⟨q, p, m, hq, hp, eq, ep, neq, b, rd', rc'⟩ :=
      clash dec rd rc ne.symm (by simpa [h] using branch a) w wc
    exact ⟨p, q, m, hp, hq, ep, eq, neq.symm, b, rc', rd'⟩
  · simp [h] at w
    exact clash dec rc rd ne (by simpa [h] using branch a) w wd

variable {z : ℕ}
variable (unique : ∀ p q m, (p = r ∨ Walk E c p) → (q = r ∨ Walk E d q) →
      E p m → E q m → p ≠ q → m = z)

include dec rc rd ne unique branch route one in
theorem false_on_common {k a}
    (hc : Common E c d (leaf k)) (ha : point k a) : B a z := by
  have w := criticalSide bad point leaf B side one branch route ha
  cases h : side a
  · simp [h] at w
    exact swap_entry dec rc rd ne unique (by simpa [h] using branch a) w hc.1
  · simp [h] at w
    exact same_entry dec rc rd ne unique (by simpa [h] using branch a) w hc.2

include dec rc rd ne unique branch route one points in
theorem false_on_forced {a}
    (ha : Forced bad point side a) : B a z := by
  obtain ⟨p, q, m, hp, hq, ep, eq, neq, hm, _⟩ :=
    entry_exists dec rc rd ne bad point leaf B side one branch route points ha
  exact unique p q m hp hq ep eq neq ▸ hm

include dec rc rd ne unique branch route one points in
theorem one_entry_characterization (fz : Common E c d z) :
    (∀ a, Forced bad point side a → B a z) ∧
    (∀ a, B a z → ∃ k, bad a k ∧ ∀ b, point k b → B b z) ∧
    (∀ a, ¬ B a z → ∃ k, bad a k ∧ ∃ b, point k b ∧ ¬ B b z) := by
  refine ⟨fun a ha => false_on_forced dec rc rd ne bad point leaf B side one branch route points unique ha, ?_, ?_⟩
  · intro a ba
    obtain ⟨k, bk, w⟩ := route a z ba
    have w' := walk_sub (fun h => h.1) w
    have common : Common E c d (leaf k) := ⟨fz.1.trans w', fz.2.trans w'⟩
    exact ⟨k, bk, fun b hb => false_on_common dec rc rd ne bad point leaf B side one branch route unique common hb⟩
  · intro a ba
    obtain ⟨k, bk, wa⟩ := route a _ (branch a)
    by_contra! hall
    have hpk := hall k bk
    -- If every critical point of the routed leaf lies below z, following any such
    -- point from z proves z reaches that leaf. Then both root sides can reach it.
    obtain ⟨b, hb⟩ := points k
    obtain ⟨j, bj, w⟩ := route b z (hpk b hb)
    rcases (one hb j).1 bj with rfl
    have w' := walk_sub (fun h => h.1) w
    have cl : Common E c d (leaf j) := ⟨fz.1.trans w', fz.2.trans w'⟩
    apply ba
    cases h : side a
    · simp [h] at wa
      exact swap_entry dec rc rd ne unique (by simpa [h] using branch a) wa cl.1
    · simp [h] at wa
      exact same_entry dec rc rd ne unique (by simpa [h] using branch a) wa cl.2

end semantic

end PEqualNP.Outside.L_pcx_118.Bridge
open PEqualNP.Outside.L_pcx_118.Bridge PEqualNP.ProofComplexity

namespace PEqualNP.Outside.L_pcx_118.Graph

abbrev ClauseMap (V : Type) := Nat → LinClause V
abbrev Parents := Nat → List Nat

def Rule {V : Type} [DecidableEq V] (F : Set (LinClause V))
    (C : ClauseMap V) (P : Parents) (i : Nat) : Prop :=
    (P i = [] ∧ C i ∈ F) ∨
    (∃ j < i, P i = [j] ∧ (∀ a, LinClauseSat a (C j) → LinClauseSat a (C i))) ∨
    (∃ j < i, ∃ k < i, P i = [j, k] ∧ IsLinResolvent (C j) (C k) (C i))

def Encoded {V : Type} [DecidableEq V] (F : Set (LinClause V))
    (C : ClauseMap V) (P : Parents) (lines : List (LinClause V)) : Prop :=
  (∀ i < lines.length, Rule F C P i) ∧
  (∀ D, D ∈ lines ↔ ∃ i < lines.length, C i = D)

theorem rule_congr {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C D : ClauseMap V} {P Q : Parents} {i : Nat}
    (same : ∀ j ≤ i, D j = C j) (parents : Q i = P i)
    (h : Rule F C P i) : Rule F D Q i := by
  rw [Rule, parents, same i le_rfl]
  rcases h with h | ⟨j, ji, e, weak⟩ | ⟨j, ji, k, ki, e, res⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨j, ji, e, by simpa only [same _ ji.le] using weak⟩)
  · exact Or.inr (Or.inr ⟨j, ji, k, ki, e, by simpa only [same _ ji.le, same _ ki.le] using res⟩)

theorem extend {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {π : List (LinClause V)} {C : ClauseMap V} {P : Parents} (enc : Encoded F C P π)
    (D : LinClause V) (q : List Nat)
    (hr : Rule F (Function.update C π.length D) (Function.update P π.length q) π.length) :
    Encoded F (Function.update C π.length D) (Function.update P π.length q) (D :: π) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have ib : i ≤ π.length := Nat.lt_succ_iff.1 (by simpa only [List.length_cons] using hi)
    rcases eq_or_lt_of_le ib with rfl | lt
    · exact hr
    · refine rule_congr (fun j ji => Function.update_of_ne (ne_of_lt (ji.trans_lt lt)) _ _) ?_ (enc.1 i lt)
      exact Function.update_of_ne (ne_of_lt lt) _ _
  · intro A
    simp only [List.mem_cons, List.length_cons]
    constructor
    · intro h
      rcases h with rfl | h
      · exact ⟨π.length, Nat.lt_succ_self _, by simp⟩
      · obtain ⟨i, hi, eq⟩ := (enc.2 _).1 h
        exact ⟨i, by omega, by simpa [Function.update_of_ne (ne_of_lt hi)] using eq⟩
    · rintro ⟨i, hi, eq⟩
      have ib : i ≤ π.length := by omega
      rcases eq_or_lt_of_le ib with rfl | lt
      · exact Or.inl (by simpa using eq.symm)
      · exact Or.inr ((enc.2 _).2 ⟨i, lt, by simpa [Function.update_of_ne (ne_of_lt lt)] using eq⟩)

theorem build_graph {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {π : List (LinClause V)} (der : IsLinDerivation F π) : ∃ C P, Encoded F C P π := by
  induction der with
  | nil => exact ⟨fun _ => ∅, fun _ => [], by simp [Encoded]⟩
  | @ax π D _ hD ih =>
    obtain ⟨C, P, enc⟩ := ih
    refine ⟨_, _, extend enc D [] ?_⟩
    exact Or.inl (by simpa using hD)
  | @res π D H R _ d h res ih =>
    obtain ⟨C, P, enc⟩ := ih
    obtain ⟨i, hi, di⟩ := (enc.2 _).1 d
    obtain ⟨j, hj, ej⟩ := (enc.2 _).1 h
    refine ⟨_, _, extend enc R [i, j] (Or.inr (Or.inr ⟨i, hi, j, hj, by simp, ?_⟩))⟩
    simpa [Function.update_of_ne (ne_of_lt hi), Function.update_of_ne (ne_of_lt hj), di, ej] using res
  | @weak π D R _ hD hw ih =>
    obtain ⟨C, P, enc⟩ := ih
    obtain ⟨i, hi, eq⟩ := (enc.2 _).1 hD
    refine ⟨_, _, extend enc R [i] (Or.inr (Or.inl ⟨i, hi, by simp, ?_⟩))⟩
    simpa [Function.update_of_ne (ne_of_lt hi), eq] using hw

def Edge (P : Parents) (i j : Nat) : Prop := j ∈ P i

theorem edge_desc {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {i j : Nat} (h : Rule F C P i)
    (e : Edge P i j) : j < i := by
  rcases h with ⟨r, _⟩ | ⟨k, ki, r, _⟩ | ⟨k, ki, m, mi, r, _⟩
  · simp [Edge, r] at e
  · have eq : j = k := by simpa [Edge, r] using e
    simpa [eq] using ki
  · simp only [Edge, r, List.mem_cons, List.mem_nil_iff, or_false] at e
    rcases e with rfl | rfl <;> assumption

def FalseAt {V : Type} (C : ClauseMap V) (a : V → Bool) (i : Nat) : Prop :=
  ¬ LinClauseSat a (C i)

theorem resolve_branch {V : Type} [DecidableEq V] {D H R : LinClause V}
    (a : V → Bool) {f : Finset V}
    (rr : R = D.erase (f, false) ∪ H.erase (f, true))
    (fr : ¬ LinClauseSat a R) :
    if Odd (f.filter (fun x => a x = true)).card
    then ¬ LinClauseSat a D else ¬ LinClauseSat a H := by
  subst R
  by_cases h : Odd (f.filter (fun x => a x = true)).card
  · rw [ite_eq_left h]
    rintro ⟨q, hq, sat⟩
    apply fr
    refine ⟨q, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, hq⟩), sat⟩
    rintro rfl
    simp [LinEqSat, h] at sat
  · rw [ite_eq_right h]
    rintro ⟨q, hq, sat⟩
    apply fr
    refine ⟨q, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, hq⟩), sat⟩
    rintro rfl
    simp [LinEqSat, h] at sat

theorem follow {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {n : Nat} (rule : ∀ i < n, Rule F C P i) (a : V → Bool)
    {i : Nat} (hi : i < n) (fi : FalseAt C a i) :
    ∃ j, P j = [] ∧ C j ∈ F ∧ FalseAt C a j ∧
      Walk (fun u v => Edge P u v ∧ FalseAt C a v) i j := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have visit : ∀ j < i, Edge P i j → FalseAt C a j →
        ∃ k, P k = [] ∧ C k ∈ F ∧ FalseAt C a k ∧
          Walk (fun u v => Edge P u v ∧ FalseAt C a v) i k := by
      intro j lt ej fj
      obtain ⟨k, p0, fm, fk, w⟩ := ih j lt (lt.trans hi) fj
      exact ⟨k, p0, fm, fk, Relation.ReflTransGen.head ⟨ej, fj⟩ w⟩
    rcases rule i hi with ⟨p0, hF⟩ | ⟨j, ji, pp, hw⟩ | ⟨j, ji, k, ki, pp, f, h1, h2, rr⟩
    · exact ⟨i, p0, hF, fi, .refl⟩
    · exact visit j ji (by simp [Edge, pp]) (fun h => fi (hw a h))
    · have br := resolve_branch a rr fi
      split at br
      · exact visit j ji (by simp [Edge, pp]) br
      · exact visit k ki (by simp [Edge, pp]) br

theorem first_false {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {π : List (LinClause V)}
    (graph : Encoded F C P π) (empty : ∅ ∈ π)
    (axsat : ∀ D ∈ F, ∃ a, LinClauseSat a D) :
    ∃ r < π.length, (∀ a, FalseAt C a r) ∧
      (∀ j < r, ∃ a, LinClauseSat a (C j)) ∧
      ∃ j < r, ∃ k < r, j ≠ k ∧ P r = [j, k] ∧ ∃ f : Finset V,
          f ≠ ∅ ∧ ∀ a, if Odd (f.filter (fun x => a x = true)).card
            then FalseAt C a j else FalseAt C a k := by
  classical
  have existsFalse : ∃ j, j < π.length ∧ ∀ a, FalseAt C a j := by
    obtain ⟨j, hj, he⟩ := (graph.2 _).1 empty
    exact ⟨j, hj, by simp [FalseAt, he, LinClauseSat]⟩
  let r := Nat.find existsFalse
  obtain ⟨ri, fr⟩ := Nat.find_spec existsFalse
  have prev : ∀ j < r, ∃ a, LinClauseSat a (C j) := by
    intro j hj
    by_contra! h
    exact Nat.find_min existsFalse hj ⟨hj.trans ri, h⟩
  refine ⟨r, ri, fr, prev, ?_⟩
  rcases graph.1 r ri with ⟨_, hF⟩ | ⟨j, jr, _, hw⟩ | ⟨j, jr, k, kr, p, f, df, dk, rr⟩
  · obtain ⟨a, ha⟩ := axsat _ hF
    exact (fr a ha).elim
  · obtain ⟨a, ha⟩ := prev j jr
    exact (fr a (hw a ha)).elim
  · have br : ∀ a, if Odd (f.filter (fun x => a x = true)).card
      then FalseAt C a j else FalseAt C a k := fun a => resolve_branch a rr (fr a)
    have ne : j ≠ k := by
      intro eq
      obtain ⟨a, sat⟩ := prev j jr
      have no := br a
      rw [eq] at no sat
      split at no <;> exact no sat
    have nz : f ≠ ∅ := by
      intro eq
      obtain ⟨a, sat⟩ := prev k kr
      exact (by simpa [eq] using br a : FalseAt C a k) sat
    exact ⟨j, jr, k, kr, ne, p, f, nz, br⟩

open scoped BigOperators

def LocalEdge (P : Parents) (r i j : Nat) : Prop := i ≤ r ∧ Edge P i j

noncomputable def Live (P : Parents) (r : Nat) : Finset Nat := by
  classical
  exact (Finset.range (r+1)).filter (fun v => Walk (LocalEdge P r) r v)

theorem bounded_edge {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    {i j : Nat} (e : LocalEdge P r i j) : j < i := edge_desc (rules i e.1) e.2

theorem live_iff {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r i : Nat} (rules : ∀ i ≤ r, Rule F C P i) :
    i ∈ Live P r ↔ Walk (LocalEdge P r) r i := by
  classical
  simp only [Live, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => h.2, fun w => ⟨walk_le (bounded_edge rules) w, w⟩⟩

theorem live_closed {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r i j : Nat}
    (rules : ∀ i ≤ r, Rule F C P i) (hi : i ∈ Live P r) (e : Edge P i j) :
    j ∈ Live P r := by
  have w := (live_iff rules).1 hi
  exact (live_iff rules).2 (.tail w ⟨walk_le (bounded_edge rules) w, e⟩)

def InDegree (P : Parents) (s : Finset Nat) (j : Nat) : Nat :=
  ∑ i ∈ s, (P i).count j

theorem count_edges {P : Parents} {s : Finset Nat}
    (hs : ∀ i ∈ s, ∀ j ∈ P i, j ∈ s) :
    ∑ j ∈ s, InDegree P s j = ∑ i ∈ s, (P i).length := by
  unfold InDegree
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    (∑ j ∈ s, List.count j (P i)) = ∑ j ∈ (P i).toFinset, List.count j (P i) := by
      symm
      apply Finset.sum_subset
      · intro j hj
        exact hs i hi j (List.mem_toFinset.1 hj)
      · intro j hj hnot
        exact List.count_eq_zero_of_not_mem (fun h => hnot (List.mem_toFinset.2 h))
    _ = (P i).length := by
      simpa only [List.toFinset_coe, Multiset.coe_count, Multiset.coe_card] using
        Multiset.toFinset_sum_count_eq ((P i : List Nat) : Multiset Nat)

theorem inDegree_root {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i) :
    InDegree P (Live P r) r = 0 := by
  unfold InDegree
  apply Finset.sum_eq_zero
  intro i hi
  have il := walk_le (bounded_edge rules) ((live_iff rules).1 hi)
  apply List.count_eq_zero_of_not_mem
  intro ei
  exact (Nat.not_lt_of_le il) (edge_desc (rules i il) ei)

theorem inDegree_pos {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r j : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (hj : j ∈ Live P r) (ne : j ≠ r) : 1 ≤ InDegree P (Live P r) j := by
  obtain ⟨i, wi, ei⟩ := ((live_iff rules).1 hj).cases_tail.resolve_left ne
  have im : i ∈ Live P r := (live_iff rules).2 wi
  have h := Finset.single_le_sum (f := fun u => (P u).count j) (fun _ _ => Nat.zero_le _) im
  exact (Nat.succ_le_of_lt (List.count_pos_iff.2 ei.2)).trans h

noncomputable def Surplus (P : Parents) (r : Nat) : Nat :=
  ∑ j ∈ (Live P r).erase r, (InDegree P (Live P r) j - 1)

theorem surplus_identity {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i) :
    (∑ i ∈ Live P r, (P i).length) + 1 = (Live P r).card + Surplus P r := by
  have h1 := count_edges (fun i hi j hj => live_closed rules hi hj)
  have root : r ∈ Live P r := (live_iff rules).2 .refl
  have hsum := Finset.sum_erase_add (Live P r) (InDegree P (Live P r)) root
  rw [inDegree_root rules, Nat.add_zero, h1] at hsum
  have hc := Finset.card_erase_of_mem root
  have hp := Finset.card_pos.2 ⟨_, root⟩
  have eq : ∑ j ∈ (Live P r).erase r, InDegree P (Live P r) j =
      ∑ j ∈ (Live P r).erase r, (InDegree P (Live P r) j - 1 + 1) := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨ne, hm⟩ := Finset.mem_erase.1 hj
    have lb := inDegree_pos rules hm ne
    omega
  have hone : (∑ _ ∈ (Live P r).erase r, (1 : Nat)) = ((Live P r).erase r).card := by simp
  rw [Finset.sum_add_distrib, hone] at eq
  unfold Surplus
  omega

noncomputable def WithArity (P : Parents) (r n : Nat) : Finset Nat :=
  (Live P r).filter (fun j => (P j).length = n)

theorem length_le_two {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {i : Nat} (h : Rule F C P i) :
    (P i).length ≤ 2 := by
  rcases h with ⟨r, _⟩ | ⟨j, _, r, _⟩ | ⟨j, _, k, _, r, _⟩ <;> simp [r]

theorem arity_sum (P : Parents) (r n k : Nat) :
    (∑ i ∈ Live P r, if (P i).length = n then k else 0) = k * (WithArity P r n).card := by
  rw [← Finset.sum_filter]
  simp [WithArity, Nat.mul_comm]
theorem arity_count {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i) :
    (Live P r).card + 1 =
      2 * (WithArity P r 0).card + (WithArity P r 1).card + Surplus P r := by
  have hk : ∀ i ∈ Live P r, (P i).length ≤ 2 := by
    intro i hi
    exact length_le_two (rules i (walk_le (bounded_edge rules) ((live_iff rules).1 hi)))
  have decomp :
      (Live P r).card = (WithArity P r 0).card + (WithArity P r 1).card + (WithArity P r 2).card := by
    have h : ∑ i ∈ Live P r, (1 : Nat) = ∑ i ∈ Live P r,
        ((if (P i).length = 0 then 1 else 0) + (if (P i).length = 1 then 1 else 0) +
          (if (P i).length = 2 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := hk i hi
      have := show (P i).length = 0 ∨ (P i).length = 1 ∨ (P i).length = 2 by omega
      rcases this with e | e | e <;> simp [e]
    have countOnes : (∑ _ ∈ Live P r, (1 : Nat)) = (Live P r).card := by simp
    rw [countOnes] at h
    simpa only [Finset.sum_add_distrib, arity_sum, one_mul] using h
  have edges :
      (∑ i ∈ Live P r, (P i).length) = (WithArity P r 1).card + 2 * (WithArity P r 2).card := by
    have h : ∑ i ∈ Live P r, (P i).length = ∑ i ∈ Live P r,
        ((if (P i).length = 1 then 1 else 0) + (if (P i).length = 2 then 2 else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := hk i hi
      have := show (P i).length = 0 ∨ (P i).length = 1 ∨ (P i).length = 2 by omega
      rcases this with e | e | e <;> simp [e]
    simpa only [Finset.sum_add_distrib, arity_sum, one_mul] using h
  have hs := surplus_identity rules
  omega

theorem shared_degree {P : Parents} {s : Finset Nat} {p q m : Nat}
    (hp : p ∈ s) (hq : q ∈ s) (ep : Edge P p m) (eq : Edge P q m) (ne : p ≠ q) :
    2 ≤ InDegree P s m := by
  have tm : ({p, q} : Finset Nat) ⊆ s := by
    intro i hi
    rcases (by simpa using hi : i = p ∨ i = q) with rfl | rfl <;> assumption
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => (P u).count m) tm
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (Finset.notMem_singleton.2 ne), Finset.sum_singleton] at hs
  have lp := List.count_pos_iff.2 ep
  have lq := List.count_pos_iff.2 eq
  unfold InDegree
  omega

theorem only_one_share {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r m z : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (budget : Surplus P r ≤ 1)
    (hm : m ∈ Live P r) (hz : z ∈ Live P r)
    (sm : 2 ≤ InDegree P (Live P r) m) (sz : 2 ≤ InDegree P (Live P r) z) :
    m = z := by
  by_contra hne
  have nr := inDegree_root rules
  have mn : m ≠ r := by
    rintro rfl
    omega
  have zn : z ≠ r := by
    rintro rfl
    omega
  have both : ({m,z} : Finset Nat) ⊆ (Live P r).erase r := by
    intro j hj
    rcases (by simpa using hj : j = m ∨ j = z) with rfl | rfl
    · exact Finset.mem_erase.2 ⟨mn,hm⟩
    · exact Finset.mem_erase.2 ⟨zn,hz⟩
  have hh := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun j => InDegree P (Live P r) j - 1) both (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (Finset.notMem_singleton.2 hne), Finset.sum_singleton] at hh
  unfold Surplus at budget
  omega

theorem walk_localize {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    {a : V → Bool} {i j : Nat} (hi : i ≤ r)
    (w : Walk (fun u v => Edge P u v ∧ FalseAt C a v) i j) :
    Walk (fun u v => LocalEdge P r u v ∧ (v ≤ r ∧ FalseAt C a v)) i j ∧ j ≤ r := by
  induction w with
  | refl => exact ⟨.refl, hi⟩
  | tail _ e ih =>
    have next := (edge_desc (rules _ ih.2) e.1).le.trans ih.2
    exact ⟨.tail ih.1 ⟨⟨ih.2, e.1⟩, next, e.2⟩, next⟩

theorem localized_route {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (a : V → Bool) {i : Nat} (hi : i ≤ r) (fi : FalseAt C a i) :
    ∃ j, P j = [] ∧ C j ∈ F ∧ FalseAt C a j ∧
      Walk (fun u v => LocalEdge P r u v ∧ (v ≤ r ∧ FalseAt C a v)) i j := by
  obtain ⟨j, h0, ha, ff, w⟩ := follow (n := r+1)
    (fun i hi => rules i (Nat.lt_succ_iff.1 hi)) a (Nat.lt_succ_iff.2 hi) fi
  exact ⟨j, h0, ha, ff, (walk_localize rules hi w).1⟩

theorem live_card_le (P : Parents) (r : Nat) : (Live P r).card ≤ r + 1 := by
  classical
  unfold Live
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem unique_leaves {V κ : Type} [DecidableEq V] [Fintype κ]
    {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule F C P i) (fr : ∀ a, FalseAt C a r)
    (ax : κ → LinClause V) (exh : F = Set.range ax)
    (critical : ∀ k, ∃ a : V → Bool, ∀ j, ¬ LinClauseSat a (ax j) ↔ j = k) :
    ∃ leaf : κ → Nat, Function.Injective leaf ∧
      (∀ k, leaf k ∈ WithArity P r 0 ∧ C (leaf k) = ax k) ∧
      Fintype.card κ ≤ (WithArity P r 0).card ∧
      ((WithArity P r 0).card = Fintype.card κ →
        ∀ j ∈ WithArity P r 0, ∃ k, leaf k = j) := by
  classical
  have located : ∀ k, ∃ j, j ∈ WithArity P r 0 ∧ C j = ax k := by
    intro k
    obtain ⟨a, cert⟩ := critical k
    obtain ⟨j, hj, hc, ff, w⟩ := localized_route rules a le_rfl (fr a)
    rw [exh] at hc
    obtain ⟨k', hk'⟩ := hc
    have h : ¬ LinClauseSat a (ax k') := by simpa [FalseAt, hk'] using ff
    have eq := (cert k').1 h
    subst k'
    refine ⟨j, ?_, hk'.symm⟩
    simp only [WithArity, Finset.mem_filter, hj, List.length_nil, and_true]
    exact (live_iff rules).2 (walk_sub (fun e => e.1) w)
  choose leaf spec using located
  have inj : Function.Injective leaf := by
    intro u v h
    obtain ⟨a, cert⟩ := critical u
    have hEq := (spec u).2.symm.trans ((congrArg C h).trans (spec v).2)
    have no := (cert u).2 rfl
    rw [hEq] at no
    exact ((cert v).1 no).symm
  have ss : Finset.univ.image leaf ⊆ WithArity P r 0 := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hj
    exact (spec k).1
  have card : (Finset.univ.image leaf).card = Fintype.card κ := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
  refine ⟨leaf, inj, spec, by simpa [card] using Finset.card_le_card ss, ?_⟩
  intro eq j hj
  have e : Finset.univ.image leaf = WithArity P r 0 :=
    Finset.eq_of_subset_of_card_le ss (by rw [eq, card])
  rw [← e] at hj
  obtain ⟨k, _, e⟩ := Finset.mem_image.1 hj
  exact ⟨k, e⟩

noncomputable def useful {V : Type} (R : LinClause V) : Bool := by
  classical
  exact decide (∃ a, ¬ LinClauseSat a R)

theorem useful_spec {V : Type} (R : LinClause V) :
    useful R = true ↔ ∃ a, ¬ LinClauseSat a R := by
  classical
  simp [useful]

theorem prune_taut {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {π : List (LinClause V)} (der : IsLinDerivation F π) :
    IsLinDerivation F (π.filter useful) := by
  induction der with
  | nil => exact .nil
  | @ax π D _ hD ih =>
    simp only [List.filter_cons]
    split
    · exact .ax ih hD
    · exact ih
  | @res π D H R _ d h resolvent ih =>
    simp only [List.filter_cons]
    by_cases ur : useful R = true
    · rw [ite_eq_left ur]
      obtain ⟨f, df, hf, rr⟩ := resolvent
      by_cases ud : useful D = true
      · have md := List.mem_filter.2 ⟨d, ud⟩
        by_cases uh : useful H = true
        · exact .res ih md (List.mem_filter.2 ⟨h, uh⟩) ⟨f, df, hf, rr⟩
        · exact .weak ih md (by
            intro a sat
            by_contra no
            have b := resolve_branch a rr no
            split at b
            · exact b sat
            · exact uh ((useful_spec _).2 ⟨a, b⟩))
      · have weak : ∀ a, LinClauseSat a H → LinClauseSat a R := by
          intro a sat
          by_contra no
          have b := resolve_branch a rr no
          split at b
          · exact ud ((useful_spec _).2 ⟨a, b⟩)
          · exact b sat
        obtain ⟨a, ff⟩ := (useful_spec _).1 ur
        have hu : useful H = true := (useful_spec _).2 ⟨a, fun s => ff (weak a s)⟩
        exact .weak ih (List.mem_filter.2 ⟨h, hu⟩) weak
    · rw [ite_eq_right ur]
      exact ih
  | @weak π D R _ hD hw ih =>
    simp only [List.filter_cons]
    by_cases ur : useful R = true
    · rw [ite_eq_left ur]
      obtain ⟨a, no⟩ := (useful_spec _).1 ur
      exact .weak ih (List.mem_filter.2 ⟨hD, (useful_spec _).2 ⟨a, fun h => no (hw a h)⟩⟩) hw
    · rw [ite_eq_right ur]
      exact ih

theorem encoded_useful {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {π : List (LinClause V)} {C : ClauseMap V} {P : Parents}
    (h : Encoded F C P (π.filter useful)) {i : Nat} (hi : i < (π.filter useful).length) :
    ∃ a, FalseAt C a i := by
  have mm := (h.2 _).2 ⟨i, hi, rfl⟩
  exact (useful_spec _).1 (List.mem_filter.1 mm).2

theorem walk_keep_live {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    {a : V → Bool} {i j : Nat} (hi : i ∈ Live P r)
    (w : Walk (fun u v => LocalEdge P r u v ∧ (v ≤ r ∧ FalseAt C a v)) i j) :
    Walk (fun u v => LocalEdge P r u v ∧ (v ∈ Live P r ∧ FalseAt C a v)) i j ∧ j ∈ Live P r := by
  induction w with
  | refl => exact ⟨.refl, hi⟩
  | tail _ e ih =>
    have hm := live_closed rules ih.2 e.1.2
    exact ⟨.tail ih.1 ⟨e.1, hm, e.2.2⟩, hm⟩

theorem high_weak_shared {V κ : Type} [DecidableEq V] [Fintype κ]
    {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents} {r c d : Nat}
    (rules : ∀ i ≤ r, Rule F C P i) (fr : ∀ a, FalseAt C a r)
    (rc : LocalEdge P r r c) (rd : LocalEdge P r r d) (ne : c ≠ d)
    (size : (Live P r).card ≤ 47) (wcount : 3 ≤ (WithArity P r 1).card)
    (labels : Fintype.card κ = 22)
    (ax : κ → LinClause V) (exh : F = Set.range ax) (point : κ → (V → Bool) → Prop)
    (point_exists : ∀ k, ∃ a, point k a)
    (one : ∀ {a k}, point k a → ∀ j, (¬ LinClauseSat a (ax j)) ↔ j = k)
    (side : (V → Bool) → Bool)
    (side_choose : ∀ a, FalseAt C a (if side a then c else d))
    (force_exists : ∃ a, Forced (fun a k => ¬ LinClauseSat a (ax k)) point side a) :
    ∃ z < r,
      (∀ a, Forced (fun a k => ¬ LinClauseSat a (ax k)) point side a → FalseAt C a z) ∧
      (∀ a, FalseAt C a z → ∃ k, (¬ LinClauseSat a (ax k)) ∧ ∀ b, point k b → FalseAt C b z) ∧
      (∀ a, ¬ FalseAt C a z → ∃ k, (¬ LinClauseSat a (ax k)) ∧ ∃ b, point k b ∧ ¬ FalseAt C b z) := by
  have crit : ∀ k, ∃ a : V → Bool, ∀ j, (¬ LinClauseSat a (ax j)) ↔ j = k := by
    intro k
    obtain ⟨a, ha⟩ := point_exists k
    exact ⟨a, one ha⟩
  obtain ⟨leaf, _, atLeaf, lb, covers⟩ := unique_leaves rules fr ax exh crit
  have card := arity_count rules
  have ex : (WithArity P r 0).card = Fintype.card κ := by omega
  have su : Surplus P r ≤ 1 := by omega
  let E := LocalEdge P r
  let B := fun a i => i ∈ Live P r ∧ FalseAt C a i
  let bad := fun a k => ¬ LinClauseSat a (ax k)
  have branch : ∀ a, B a (if side a then c else d) := by
    intro a
    refine ⟨?_, side_choose a⟩
    cases h : side a
    · exact (live_iff rules).2 (by simpa [h] using (Relation.ReflTransGen.single rd))
    · exact (live_iff rules).2 (by simpa [h] using (Relation.ReflTransGen.single rc))
  have route : ∀ a i, B a i →
      ∃ k, bad a k ∧ Walk (fun u v => E u v ∧ B a v) i (leaf k) := by
    intro a i bi
    have ir := walk_le (bounded_edge rules) ((live_iff rules).1 bi.1)
    obtain ⟨j, j0, _, jf, w⟩ := localized_route rules a ir bi.2
    obtain ⟨wm, jm⟩ := walk_keep_live rules bi.1 w
    have jax : j ∈ WithArity P r 0 := by simpa [WithArity, j0] using jm
    obtain ⟨k, hk⟩ := covers ex j jax
    have ceq : C j = ax k := hk ▸ (atLeaf k).2
    exact ⟨k, by simpa [bad, FalseAt, ceq] using jf, hk ▸ wm⟩
  have desc : ∀ {i j}, E i j → j < i := bounded_edge rules
  obtain ⟨a, ha⟩ := force_exists
  obtain ⟨p, q, z, hp, hq, ep, eq, pq, _, common⟩ :=
    entry_exists desc rc rd ne bad point leaf B side one branch route point_exists ha
  have from_left : ∀ {p}, p = r ∨ Walk E c p → p ∈ Live P r := by
    intro p hp
    rcases hp with rfl | hp
    · exact (live_iff rules).2 .refl
    · exact (live_iff rules).2 (.head rc hp)
  have from_right : ∀ {p}, p = r ∨ Walk E d p → p ∈ Live P r := by
    intro p hp
    rcases hp with rfl | hp
    · exact (live_iff rules).2 .refl
    · exact (live_iff rules).2 (.head rd hp)
  have zl : z ∈ Live P r := live_closed rules (from_left hp) ep.2
  have zd : 2 ≤ InDegree P (Live P r) z := shared_degree (from_left hp) (from_right hq) ep.2 eq.2 pq
  have one_merge : ∀ p q m, (p = r ∨ Walk E c p) → (q = r ∨ Walk E d q) →
      E p m → E q m → p ≠ q → m = z := by
    intro p q m hp hq ep eq pq
    have ml := live_closed rules (from_left hp) ep.2
    exact only_one_share rules su ml zl
      (shared_degree (from_left hp) (from_right hq) ep.2 eq.2 pq) zd
  have lem := one_entry_characterization desc rc rd ne bad point leaf B side one branch route
    point_exists one_merge common
  have zr : z < r := (desc ep).trans_le ep.1
  exact ⟨z, zr, by simpa [B, zl] using lem⟩

end PEqualNP.Outside.L_pcx_118.Graph
namespace PEqualNP.Outside.L_pcx_120_owner
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_118.Bridge PEqualNP.Outside.L_pcx_118.Graph

def Used (P : Parents) (r i j : Nat) : Prop := i ∈ Live P r ∧ Edge P i j
def Stop (P : Parents) (r i : Nat) : Prop := i = r ∨ 2 ≤ InDegree P (Live P r) i
def Private (P : Parents) (r p i : Nat) : Prop :=
  Used P r p i ∧ ¬ Stop P r i ∧ ∀ q, Used P r q i → q=p

theorem ownerExists {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    {k : Nat} (hk : k ∈ Live P r) :
    ∃ u ∈ Live P r, Stop P r u ∧ Walk (Private P r) u k := by
  classical
  suffices aux : ∀ d i, r-i=d → i ∈ Live P r →
      ∃ u ∈ Live P r, Stop P r u ∧ Walk (Private P r) u i from aux _ k rfl hk
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i eq live
    by_cases stop : Stop P r i
    · exact ⟨i,live,stop,.refl⟩
    have ne : i ≠ r := fun e => stop (Or.inl e)
    obtain ⟨p,wp,ep⟩ := ((live_iff rules).1 live).cases_tail.resolve_left ne
    have lp := (live_iff rules).2 wp
    have ip := bounded_edge rules ep
    have pr := walk_le (bounded_edge rules) wp
    obtain ⟨u,lu,su,path⟩ := ih (r-p) (by omega) p rfl lp
    refine ⟨u,lu,su,.tail path ⟨⟨lp,ep.2⟩,stop,?_⟩⟩
    intro q hq
    by_contra distinct
    exact stop (Or.inr (shared_degree hq.1 lp hq.2 ep.2 distinct))

theorem retreat {P : Parents} {r u k t : Nat} {B : Nat → Prop}
    (suffix : Walk (Private P r) u k) (st : Stop P r t)
    (path : Walk (fun i j => Used P r i j ∧ B j) t k) :
    Walk (fun i j => Used P r i j ∧ B j) t u := by
  induction suffix with
  | refl => exact path
  | @tail p j _ hp ih =>
    rcases path.cases_tail with eq | ⟨q,w,hq⟩
    · exact False.elim (hp.2.1 (eq.symm ▸ st))
    · have same : q=p := hp.2.2 q hq.1
      subst q
      exact ih w

theorem markEnd {E : Nat → Nat → Prop} {B : Nat → Prop} {i j : Nat} (bi : B i)
    (w : Walk (fun p q => E p q ∧ B q) i j) : B j := by
  induction w with
  | refl => exact bi
  | tail _ last _ => exact last.2

theorem used_desc {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r i j : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (e : Used P r i j) : j < i :=
  bounded_edge rules ⟨walk_le (bounded_edge rules) ((live_iff rules).1 e.1),e.2⟩

theorem usedPath {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r i j : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (a : V → Bool) (li : i ∈ Live P r)
    (path : Walk (fun u v => LocalEdge P r u v ∧ (v ≤ r ∧ FalseAt C a v)) i j) :
    Walk (fun u v => Used P r u v ∧ FalseAt C a v) i j ∧ j ∈ Live P r := by
  induction path with
  | refl => exact ⟨.refl,li⟩
  | tail _ last ih =>
    exact ⟨.tail ih.1 ⟨⟨ih.2,last.1.2⟩,last.2.2⟩,live_closed rules ih.2 last.1.2⟩

abbrev Leaf (P : Parents) (r : Nat) := {i : Nat // i ∈ WithArity P r 0}

theorem owners {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (empty : ∀ a, FalseAt C a r) :
    ∃ own : Leaf P r → Nat,
      (∀ k, own k ∈ Live P r ∧ Stop P r (own k) ∧ Walk (Private P r) (own k) k.val) ∧
      (∀ a u, (∀ k : Leaf P r, FalseAt C a k.val → own k = u) → FalseAt C a u) ∧
      (∀ a u, u ∈ Live P r → Stop P r u → FalseAt C a u →
        ∃ k : Leaf P r, FalseAt C a k.val ∧
          (own k = u ∨ own k < u ∧ FalseAt C a (own k))) := by
  classical
  have pick (k : Leaf P r) := ownerExists rules (Finset.mem_filter.1 k.property).1
  choose own spec using pick
  have route (a : V → Bool) (u : Nat) (lu : u ∈ Live P r) (fu : FalseAt C a u) :
      ∃ k : Leaf P r, FalseAt C a k.val ∧ Walk (fun i j => Used P r i j ∧ FalseAt C a j) u k.val := by
    have ur := walk_le (bounded_edge rules) ((live_iff rules).1 lu)
    obtain ⟨j,hj,_,fj,w⟩ := localized_route rules a ur fu
    obtain ⟨w',lj⟩ := usedPath rules a lu w
    exact ⟨⟨j,Finset.mem_filter.2 ⟨lj,by simp [hj]⟩⟩,fj,w'⟩
  refine ⟨own,spec,?_,?_⟩
  · intro a u covered
    have lr : r ∈ Live P r := (live_iff rules).2 .refl
    obtain ⟨k,bad,path⟩ := route a r lr (empty a)
    have w := retreat (spec k).2.2 (Or.inl rfl : Stop P r r) path
    exact covered k bad ▸ markEnd (empty a) w
  · intro a u lu su fu
    obtain ⟨k,bad,path⟩ := route a u lu fu
    have w := retreat (spec k).2.2 su path
    have le := walk_le (fun {i j} (h : Used P r i j ∧ FalseAt C a j) => used_desc rules h.1) w
    exact ⟨k,bad,le.eq_or_lt.imp_right (fun lt => ⟨lt,markEnd fu w⟩)⟩

end PEqualNP.Outside.L_pcx_120_owner

namespace PEqualNP.Outside.L_pcx_118.Linear

def smear (s a : Nat) : Nat := a ^^^ (a >>> s)

def parity (a q : Nat) : Bool :=
  (smear 1 (smear 2 (smear 4 (smear 8 (a &&& q))))).testBit 0

theorem smear_xor (s a b : Nat) :
    smear s (a ^^^ b) = smear s a ^^^ smear s b := by
  simp only [smear, Nat.shiftRight_xor_distrib]
  ac_rfl

theorem parity_left (a b q : Nat) :
    parity (a ^^^ b) q = (parity a q ^^ parity b q) := by
  simp only [parity, Nat.and_xor_distrib_right, smear_xor, Nat.testBit_xor]

theorem parity_right (a b q : Nat) :
    parity q (a ^^^ b) = (parity q a ^^ parity q b) := by
  simp only [parity, Nat.and_xor_distrib_left, smear_xor, Nat.testBit_xor]

def span : List Nat -> List Nat
  | [] => [0]
  | b :: bs => let xs := span bs; xs ++ xs.map (fun x => x ^^^ b)

theorem span_map (g : Nat -> Nat) (g0 : g 0 = 0)
    (gxor : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (bs : List Nat) (x : Nat) (hx : x ∈ span bs) :
    g x ∈ span (bs.map g) := by
  induction bs generalizing x with
  | nil =>
    simp [span] at hx
    subst x
    simp [span, g0]
  | cons b bs ih =>
    simp only [span, List.map_cons, List.mem_append, List.mem_map] at hx ⊢
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact Or.inl (ih x hx)
    · exact Or.inr ⟨g y, ih y hy, (gxor y b).symm⟩

theorem span_filter (bs : List Nat) (x : Nat) (hx : x ∈ span bs) :
    x ∈ span (bs.filter (fun b => b != 0)) := by
  induction bs generalizing x with
  | nil => simpa using hx
  | cons b bs ih =>
    simp only [span, List.mem_append, List.mem_map] at hx
    by_cases hb : b = 0
    · subst b
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false]
      rcases hx with hx | ⟨y, hy, rfl⟩
      · exact ih x hx
      · simpa using ih y hy
    · have hb' : (b != 0) = true := by simpa using hb
      simp only [List.filter_cons, hb', ite_true, span, List.mem_append, List.mem_map]
      rcases hx with hx | ⟨y, hy, rfl⟩
      · exact Or.inl (ih x hx)
      · exact Or.inr ⟨y, ih y hy, rfl⟩

def correct (a b x : Nat) : Nat := if parity a x then x ^^^ b else x

theorem correct_zero (a b : Nat) : correct a b 0 = 0 := by
  simp [correct, parity, smear]

theorem correct_xor (a b x y : Nat) :
    correct a b (x ^^^ y) = correct a b x ^^^ correct a b y := by
  cases hx : parity a x <;> cases hy : parity a y <;>
    simp [correct, parity_right, hx, hy] <;> try ac_rfl
  calc
    x ^^^ y = (x ^^^ y) ^^^ (b ^^^ b) := by simp
    _ = _ := by ac_rfl

def basisStep (a : Nat) (bs : List Nat) : List Nat :=
  match bs.find? (parity a) with
  | none => bs
  | some b => (bs.map (correct a b)).filter (fun v => v != 0)

theorem step_sound (a : Nat) (bs : List Nat) (q : Nat)
    (hmem : q ∈ span bs) (heven : parity a q = false) :
    q ∈ span (basisStep a bs) := by
  unfold basisStep
  split
  next => exact hmem
  next b _ =>
    have h := span_map (correct a b) (correct_zero a b) (correct_xor a b) bs q hmem
    exact span_filter _ _ (by simpa [correct, heven] using h)

open PEqualNP.ProofComplexity
abbrev V := Fin 4 × Fin 3

def idx (v : V) : Nat := 3 * v.1.val + v.2.val
def assignment (a : Nat) (v : V) : Bool := a.testBit (idx v)
def formMask (S : Finset V) : Nat := S.fold (· ^^^ ·) 0 (fun v => 2 ^ idx v)

theorem idx_lt (v : V) : idx v < 12 := by
  have h₁ := v.1.isLt
  have h₂ := v.2.isLt
  unfold idx
  omega

theorem idx_inj : Function.Injective idx := by
  intro v w h
  have hv := v.2.isLt
  have hw := w.2.isLt
  unfold idx at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem mask_insert (S : Finset V) {v : V} (h : v ∉ S) :
    formMask (insert v S) = 2 ^ idx v ^^^ formMask S := by
  simp [formMask, Finset.fold_insert h]

theorem mask_lt (S : Finset V) : formMask S < 4096 := by
  change formMask S < 2 ^ 12
  induction S using Finset.induction_on with
  | empty => simp [formMask]
  | @insert v S h ih =>
    rw [mask_insert S h]
    exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide : 1 < 2) (idx_lt v)) ih

theorem bit_mask (S : Finset V) (v : V) :
    (formMask S).testBit (idx v) = decide (v ∈ S) := by
  induction S using Finset.induction_on with
  | empty => simp [formMask]
  | @insert w S h ih =>
    rw [mask_insert S h, Nat.testBit_xor, Nat.testBit_two_pow, ih]
    by_cases hw : v = w
    · subst w
      simp [h]
    · have hidx : idx w ≠ idx v := fun e => hw (idx_inj e.symm)
      simp [hidx, hw]

theorem mask_nz {S : Finset V} (h : S.Nonempty) : formMask S ≠ 0 := by
  obtain ⟨v,hv⟩ := h
  intro hz
  have h' := bit_mask S v
  simp [hz,hv] at h'

theorem parity_unit (a j : Nat) (hj : j < 12) : parity a (2 ^ j) = a.testBit j := by
  have hb : a &&& (2 ^ j) = if a.testBit j then 2 ^ j else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : j = i
    · subst i
      cases ht : a.testBit j <;> simp [ht, Nat.testBit_two_pow]
    · cases ht : a.testBit j <;> simp [ht, Nat.testBit_two_pow, h]
  have hp : ∀ k : Fin 12, parity (2 ^ k.val) (2 ^ k.val) = true := by decide +kernel
  have hs := hp ⟨j,hj⟩
  unfold parity at hs ⊢
  rw [hb]
  cases ht : a.testBit j
  · simp [smear]
  · simpa only [ht, ite_true, Nat.and_self] using hs

theorem parity_form (a : Nat) (S : Finset V) :
    parity a (formMask S) = decide (Odd (S.filter (fun v => assignment a v = true)).card) := by
  induction S using Finset.induction_on with
  | empty => simp [formMask,parity,smear]
  | @insert v S h ih =>
    rw [mask_insert S h, parity_right, parity_unit _ _ (idx_lt v), ih]
    change (assignment a v ^^ _) = _
    cases hv : assignment a v with
    | false => simp [Finset.filter_insert,hv]
    | true =>
      have hv' : v ∉ S.filter (fun w => assignment a w = true) := by
        intro hh
        exact h (Finset.mem_filter.mp hh).1
      rw [Finset.filter_insert, if_pos hv, Finset.card_insert_of_notMem hv']
      cases hd : decide (Odd (S.filter (fun w => assignment a w = true)).card) with
      | false =>
        have ho : ¬ Odd (S.filter (fun w => assignment a w = true)).card := of_decide_eq_false hd
        have he : Odd ((S.filter (fun w => assignment a w = true)).card + 1) := by
          rw [Nat.odd_iff] at ho ⊢
          omega
        simp [he]
      | true =>
        have ho : Odd (S.filter (fun w => assignment a w = true)).card := of_decide_eq_true hd
        have he : ¬ Odd ((S.filter (fun w => assignment a w = true)).card + 1) := by
          rw [Nat.odd_iff] at ho ⊢
          omega
        simp [he]

theorem linEqSat_iff (a : Nat) (e : LinEq V) :
    LinEqSat (assignment a) e ↔ parity a (formMask e.1) = e.2 := by
  rw [parity_form]
  unfold LinEqSat
  cases he : e.2 <;> simp [he]
def axioms : List (Nat × Bool) := [(7, false), (56, false), (448, false), (3584, false), (9, true), (18, true), (36, true), (65, true), (130, true), (260, true), (513, true), (1026, true), (2052, true), (72, true), (144, true), (288, true), (520, true), (1040, true), (2080, true), (576, true), (1152, true), (2304, true)]

def support (m : Nat) : Finset V := Finset.univ.filter (fun v => m.testBit (idx v))

def clauseOf (row : Nat × Bool) : Clause V := (support row.1).image (fun v => (v,!row.2))

def linearOf (row : Nat × Bool) : LinClause V := linOfClause (clauseOf row)

theorem idx_cover (n : Nat) (h : n < 12) : ∃ v : V, idx v = n := by
  let v : V := (⟨n/3, by omega⟩, ⟨n%3, by omega⟩)
  exact ⟨v, by change 3 * (n/3) + n%3 = n; omega⟩

theorem singleton_sat (a : V → Bool) (v : V) (s : Bool) :
    LinEqSat a ({v}, s) ↔ a v = s := by
  cases hv : a v <;> cases s <;> simp [LinEqSat, Finset.filter_singleton, hv]

theorem linear_iff (a : V → Bool) (C : Clause V) :
    LinClauseSat a (linOfClause C) ↔ ClauseSat a C := by
  simp only [LinClauseSat, linOfClause, Finset.mem_image, ClauseSat]
  constructor
  · rintro ⟨q, ⟨⟨v,s⟩, hs, rfl⟩, hq⟩
    exact ⟨(v,s), hs, (singleton_sat _ _ _).1 hq⟩
  · rintro ⟨⟨v,s⟩, hs, hv⟩
    exact ⟨({v},s), ⟨(v,s), hs, rfl⟩, (singleton_sat _ _ _).2 hv⟩

theorem false_on_spec (a : Nat) (row : Nat × Bool) (hh : row.1 < 4096) :
    (a &&& row.1 = if row.2 then row.1 else 0) ↔
      ¬ LinClauseSat (assignment a) (linearOf row) := by
  rw [linearOf, linear_iff]
  have ht : ClauseSat (assignment a) (clauseOf row) ↔
      ∃ v ∈ support row.1, assignment a v = !row.2 := by
    constructor
    · rintro ⟨l, hl, h⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hl
      exact ⟨v,hv,h⟩
    · rintro ⟨v,hv,h⟩
      exact ⟨(v,!row.2), Finset.mem_image.mpr ⟨v,hv,rfl⟩, h⟩
  rw [ht]
  push_neg
  have he : ∀ v : V, assignment a v ≠ !row.2 ↔ assignment a v = row.2 := by
    intro v
    cases h₁ : assignment a v <;> cases row.2 <;> simp
  simp only [he]
  constructor
  · intro h v hv
    have hm : row.1.testBit (idx v) = true := (Finset.mem_filter.mp hv).2
    have eq := congrArg (fun k : Nat => k.testBit (idx v)) h
    cases hs : row.2 <;> simpa [Nat.testBit_and, hm, hs, assignment] using eq
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hm : row.1.testBit i = true
    · have hi : i < 12 := by
        by_contra hn
        have hp : 2 ^ 12 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hw : row.1 < 2 ^ i := lt_of_lt_of_le hh hp
        simp [Nat.testBit_lt_two_pow hw] at hm
      obtain ⟨v,rfl⟩ := idx_cover i hi
      have hv : v ∈ support row.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩
      have hs := h v hv
      cases hr : row.2 <;> simp_all [Nat.testBit_and, assignment]
    · have hn : row.1.testBit i = false := by
        cases ht : row.1.testBit i <;> simp_all
      cases hr : row.2 <;> simp [Nat.testBit_and, hn, hr]

def pigeon (i : Fin 4) : Clause V := Finset.univ.image (fun j : Fin 3 => ((i,j),true))
def collision (i k : Fin 4) (j : Fin 3) : Clause V := {((i,j),false),((k,j),false)}

def axHas (C : Clause V) : Bool := axioms.any (fun row => clauseOf row == C)

theorem all_rows_small : axioms.all (fun row => decide (row.1 < 4096)) = true := by decide +kernel
theorem all_pigeon : ∀ i, axHas (pigeon i) = true := by decide +kernel
theorem all_collision : ∀ i k j, i ≠ k → axHas (collision i k j) = true := by decide +kernel
theorem label_distinct : (axioms.map clauseOf).Nodup := by decide +kernel

theorem php_covered {C : Clause V} (h : C ∈ PHP 4 3) : ∃ row ∈ axioms, clauseOf row = C := by
  have hc : axHas C = true := by
    rcases h with ⟨i,rfl⟩ | ⟨i,k,j,hne,rfl⟩
    · exact all_pigeon i
    · exact all_collision i k j hne
  exact ⟨_, (List.any_eq_true.mp hc).choose_spec.1, beq_iff_eq.mp (List.any_eq_true.mp hc).choose_spec.2⟩

def codeAssignment (a : V → Bool) : Nat :=
  formMask (Finset.univ.filter (fun v => a v = true))

theorem assignment_code (a : V → Bool) : assignment (codeAssignment a) = a := by
  funext v
  simp [assignment, codeAssignment, bit_mask]

theorem code_lt (a : V → Bool) : codeAssignment a < 4096 := mask_lt _

noncomputable def forms (C : LinClause V) : List Nat :=
  ((C.toList.map (fun e => formMask e.1)).filter (fun f => f != 0))

theorem forms_mem (C : LinClause V) (f : Nat) :
    f ∈ forms C ↔ (∃ e ∈ C, formMask e.1 = f) ∧ f ≠ 0 := by
  simp [forms]

theorem forms_lt (C : LinClause V) (f : Nat) (h : f ∈ forms C) : f < 4096 ∧ f ≠ 0 := by
  obtain ⟨⟨e, _, rfl⟩, hz⟩ := (forms_mem _ _).1 h
  exact ⟨mask_lt _,hz⟩

def possible (p : Nat) (xs : List Nat) (a : Nat) : Bool :=
  xs.all (fun q => parity p q == parity a q)

theorem possible_clause {C : LinClause V} {p : Nat}
    (hp : ¬ LinClauseSat (assignment p) C) (a : Nat) :
    possible p (forms C) a = true ↔ ¬ LinClauseSat (assignment a) C := by
  have hp' : ∀ e ∈ C, parity p (formMask e.1) ≠ e.2 := by
    intro e he h
    exact hp ⟨e, he, (linEqSat_iff _ _).2 h⟩
  constructor
  · intro ha he
    obtain ⟨e, he, hs⟩ := he
    have hh := (linEqSat_iff _ _).1 hs
    apply hp' e he
    by_cases hz : formMask e.1 = 0
    · have hpar : parity p (formMask e.1) = parity a (formMask e.1) := by
        simp [hz, parity, smear]
      exact hpar.trans hh
    · have hf : formMask e.1 ∈ forms C := (forms_mem _ _).2 ⟨⟨e,he,rfl⟩,hz⟩
      have hpar := beq_iff_eq.1 (List.all_eq_true.1 ha _ hf)
      exact hpar.trans hh
  · intro ha
    apply List.all_eq_true.mpr
    intro f hf
    obtain ⟨⟨e, he, rfl⟩, _⟩ := (forms_mem _ _).1 hf
    apply beq_iff_eq.mpr
    have hn : parity a (formMask e.1) ≠ e.2 := by
      intro hi
      exact ha ⟨e, he, (linEqSat_iff _ _).2 hi⟩
    have hm := hp' e he
    have eq_of_ne : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y := by decide
    exact eq_of_ne _ _ _ hm hn

theorem possible_nonempty {C : LinClause V} {p : Nat}
    (hp : ¬ LinClauseSat (assignment p) C)
    (hs : ∃ a : V → Bool, LinClauseSat a C) :
    forms C ≠ [] := by
  obtain ⟨a,ha⟩ := hs
  intro h
  have hh : possible p (forms C) (codeAssignment a) = true := by simp [possible,h]
  have contra := (possible_clause hp _).1 hh
  rw [assignment_code] at contra
  exact contra ha
end PEqualNP.Outside.L_pcx_118.Linear
namespace PEqualNP.Outside.L_pcx_120.Oldest
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_118.Linear
open PEqualNP.Outside.L_pcx_118.Graph PEqualNP.Outside.L_pcx_120_owner

def indexedRow (i : Fin 22) := axis.getD i.val (0,false)
def physicalAx (i : Fin 22) := linearOf (indexedRow i)

theorem smallRow : ∀ i : Fin 22, (indexedRow i).1 < 4096 := by decide +kernel
theorem rowIndex : axioms.all (fun row => decide (∃ k : Fin 22, row = indexedRow k)) = true := by decide +kernel
theorem isAx : ∀ i : Fin 22, (∃ p : Fin 4, clauseOf (indexedRow i) = pigeon p) ∨
    ∃ p q : Fin 4, ∃ h : Fin 3, p ≠ q ∧ clauseOf (indexedRow i) = collision p q h := by
  decide +kernel

theorem allAx : (linOfClause '' PHP 4 3) = Set.range physicalAx := by
  ext D
  constructor
  · rintro ⟨A,ha,rfl⟩
    obtain ⟨row,hr,eq⟩ := php_covered ha
    obtain ⟨k,same⟩ : ∃ k : Fin 22, row=indexedRow k := of_decide_eq_true (List.all_eq_true.mp rowIndex _ hr)
    exact ⟨k,by simpa [physicalAx,linearOf,←same,eq]⟩
  · rintro ⟨i,rfl⟩
    refine ⟨clauseOf (indexedRow i),?_,rfl⟩
    rcases isAx i with ⟨p,e⟩ | ⟨p,q,h,ne,e⟩
    · exact Or.inl ⟨p,e⟩
    · exact Or.inr ⟨p,q,h,ne,e⟩

theorem grid_false (x : Nat) (i : Fin 22) :
    (¬ LinClauseSat (assignment x) (physicalAx i)) ↔ i.val+1∈labels x := by
  have v : violates x (indexedRow i)=true ↔ ¬LinClauseSat (assignment x) (physicalAx i) := by
    simpa only [violates,beq_iff_eq,physicalAx] using false_on_spec x (indexedRow i) (smallRow i)
  rw [←v]
  simp only [labels,List.mem_map,List.mem_filter,List.mem_range]
  constructor
  · intro h
    exact ⟨i.val,⟨i.isLt,h⟩,rfl⟩
  · rintro ⟨j,⟨_,h⟩,e⟩
    have eq : j=i.val := by omega
    simpa only [eq,indexedRow] using h

def privatePoints : List Nat := [672, 644, 532, 84, 1289, 1121, 1100, 673, 652, 596, 786, 674, 660, 1122, 1108, 1164, 676, 788, 802, 2132, 2146, 2314]
theorem privatePoint : ∀ i j : Fin 22,
    ((labels (privatePoints.getD i.val 0)).contains (j.val+1)) = decide (i=j) := by decide +kernel

theorem grid_essential (i : Fin 22) : ∃ a, ∀ j,
    ¬ LinClauseSat a (physicalAx j) ↔ j=i := by
  refine ⟨assignment (privatePoints.getD i.val 0),?_⟩
  intro j
  rw [grid_false,←List.contains_iff_mem,privatePoint]
  simp [eq_comm]

theorem flat_closed (D : LinClause V) (x y z : Nat)
    (hx : ¬ LinClauseSat (assignment x) D) (hy : ¬ LinClauseSat (assignment y) D)
    (hz : ¬ LinClauseSat (assignment z) D) :
    ¬ LinClauseSat (assignment (x ^^^ y ^^^ z)) D := by
  rintro ⟨e,he,sat⟩
  have no (a : Nat) (h : ¬ LinClauseSat (assignment a) D) :
      parity a (formMask e.1) ≠ e.2 := fun eq => h ⟨e,he,(linEqSat_iff _ _).2 eq⟩
  have nx := no x hx
  have ny := no y hy
  have nz := no z hz
  have val := (linEqSat_iff _ _).1 sat
  rw [parity_left,parity_left] at val
  cases heq : e.2 <;> cases h1 : parity x (formMask e.1) <;> cases h2 : parity y (formMask e.1) <;>
    cases h3 : parity z (formMask e.1) <;> simp_all

theorem flat_normal (D : LinClause V)
    (pos : ∃ a, LinClauseSat a D) (neg : ∃ a, ¬ LinClauseSat a D) :
    ∃ v : Nat → Bool, (∀ x y, v (x ^^^ y)=Bool.xor (v x) (v y)) ∧ v 0=false ∧
    (∃ i<12, v (1 <<< i)=true) ∧
    ∀ x y, (¬ LinClauseSat (assignment x) D) → (¬ LinClauseSat (assignment y) D) → v x=v y := by
  obtain ⟨a,e,he,yes⟩ := pos
  obtain ⟨b,no⟩ := neg
  obtain ⟨k,hk⟩ : e.1.Nonempty := by
    by_contra void
    have q : e.1=∅ := Finset.not_nonempty_iff_eq_empty.mp void
    apply no
    exact ⟨e,he,by simpa [LinEqSat,q] using yes⟩
  let m := formMask e.1
  refine ⟨fun x => parity x m,fun x y => parity_left x y m,by simp [parity,smear],?_,?_⟩
  · refine ⟨idx k,idx_lt k,?_⟩
    have a : parity (1 <<< idx k) m = parity m (2 ^ idx k) := by
      simp [parity,Nat.shiftLeft_eq,Nat.and_comm]
    change parity (1 <<< idx k) m = true
    rw [a,parity_unit _ _ (idx_lt _)]
    simpa [m,bit_mask] using hk
  · intro x y hx hy
    have avoid (x : Nat) (h : ¬ LinClauseSat (assignment x) D) :
        parity x m ≠ e.2 := fun eq => h ⟨e,he,(linEqSat_iff x e).2 eq⟩
    have nx := avoid x hx
    have ny := avoid y hy
    cases eq : e.2 <;> cases h1 : parity x m <;> cases h2 : parity y m <;> simp_all

theorem physical_first {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule (linOfClause '' PHP 4 3) C P i)
    (empty : ∀ a, FalseAt C a r) (size : (WithArity P r 0).card=22) :
    ∃ own : Leaf P r → Nat, ∃ index : Leaf P r → Fin 22,
      (∀ k, C k.val = physicalAx (index k)) ∧ Function.Injective index ∧
      (∀ k, own k ∈ Live P r ∧ Stop P r (own k) ∧
         PEqualNP.Outside.L_pcx_118.Bridge.Walk (Private P r) (own k) k.val) ∧
      ∀ u ∈ Live P r, Stop P r u → (∀ k, u ≤ own k) →
      (∃ a, LinClauseSat a (C u)) → (∃ a, FalseAt C a u) →
      ∃ g∈groups, ∀ k, (own k = u ↔ (index k).val+1 ∈ g.included) := by
  classical
  obtain ⟨leaf,inj,spec,card,complete⟩ := unique_leaves rules empty physicalAx allAx grid_essential
  have surj (k : Leaf P r) : ∃ i, leaf i=k.val := complete (by simpa using size) k.val k.property
  choose index elem using surj
  have indexed (k : Leaf P r) : C k.val=physicalAx (index k) := elem k ▸ (spec (index k)).2
  have unique : Function.Injective index := by
    intro k j eq
    apply Subtype.ext
    exact (elem k).symm.trans ((congrArg leaf eq).trans (elem j))
  obtain ⟨own,owned,lower,upper⟩ := owners rules empty
  refine ⟨own,index,indexed,unique,owned,?_⟩
  intro u lu su earliest pos neg
  let onv (n : Nat) : Bool := decide (∃ k : Leaf P r, (index k).val+1=n ∧ own k=u)
  have onv_iff (k : Leaf P r) : onv ((index k).val+1)=true ↔ own k=u := by
    simp only [onv,decide_eq_true_eq]
    constructor
    · rintro ⟨j,e,h⟩
      have eq : index j=index k := Fin.ext (by omega)
      exact (unique eq) ▸ h
    · exact fun e => ⟨k,rfl,e⟩
  have gridIndex (x : Nat) (k : Leaf P r) :
      FalseAt C (assignment x) k.val ↔ (index k).val+1 ∈ labels x := by
    simpa only [FalseAt,indexed] using grid_false x (index k)
  have O : FlatOwner onv (fun x => FalseAt C (assignment x) u) := by
    constructor
    · intro x h
      exact lower (assignment x) u (fun k bad => (onv_iff k).1 (h _ ((gridIndex x k).1 bad)))
    · intro x ff
      obtain ⟨k,bad,e⟩ := upper (assignment x) u lu su ff
      have oh : own k=u := e.elim id (fun z => False.elim (by have := earliest k; omega))
      exact ⟨_,(gridIndex x k).1 bad,(onv_iff k).2 oh⟩
    · exact flat_closed (C u)
    · exact flat_normal (C u) pos neg
  obtain ⟨g,hg,onYes,onNo⟩ := first_owner O
  refine ⟨g,hg,?_⟩
  intro k
  constructor
  · intro e
    have z := (onv_iff k).2 e
    have covered : groups.all (fun q => decide (∀ i : Fin 22, i.val+1∈q.included ∨ i.val+1∈q.excluded)) = true := by decide +kernel
    have both : ∀ i : Fin 22, i.val+1∈g.included ∨ i.val+1∈g.excluded := of_decide_eq_true (List.all_eq_true.mp covered _ hg)
    exact (both (index k)).resolve_right (fun no => by rw [onNo _ no] at z; contradiction)
  · exact fun h => (onv_iff k).1 (onYes _ h)

theorem derivation_dedup {F : Set (LinClause V)} {pi : List (LinClause V)}
    (deriv : IsLinDerivation F pi) :
    ∃ rho, IsLinDerivation F rho ∧ rho.Nodup ∧ rho.Sublist pi ∧
      ∀ c, c ∈ pi ↔ c ∈ rho := by
  classical
  induction deriv with
  | nil =>
    exact ⟨[], .nil, List.nodup_nil, .slnil, fun _ => Iff.rfl⟩
  | @ax pi C deriv hC ih =>
    obtain ⟨rho, hd, nd, sub, eq⟩ := ih
    by_cases h : C ∈ rho
    · refine ⟨rho, hd, nd, sub.cons C, fun c => ?_⟩
      simp only [List.mem_cons, eq]
      exact ⟨fun H => H.elim (fun e => e.symm ▸ h) id, Or.inr⟩
    · exact ⟨C :: rho, .ax hd hC, List.nodup_cons.mpr ⟨h, nd⟩,
        sub.cons_cons C, fun c => by simp [eq]⟩
  | @res pi C D R deriv hC hD hr ih =>
    obtain ⟨rho, hd, nd, sub, eq⟩ := ih
    by_cases h : R ∈ rho
    · refine ⟨rho, hd, nd, sub.cons R, fun c => ?_⟩
      simp only [List.mem_cons, eq]
      exact ⟨fun H => H.elim (fun e => e.symm ▸ h) id, Or.inr⟩
    · exact ⟨R :: rho, .res hd ((eq C).mp hC) ((eq D).mp hD) hr,
        List.nodup_cons.mpr ⟨h, nd⟩, sub.cons_cons R, fun c => by simp [eq]⟩
  | @weak pi C D deriv hC hw ih =>
    obtain ⟨rho, hd, nd, sub, eq⟩ := ih
    by_cases h : D ∈ rho
    · refine ⟨rho, hd, nd, sub.cons D, fun c => ?_⟩
      simp only [List.mem_cons, eq]
      exact ⟨fun H => H.elim (fun e => e.symm ▸ h) id, Or.inr⟩
    · exact ⟨D :: rho, .weak hd ((eq C).mp hC) hw,
        List.nodup_cons.mpr ⟨h, nd⟩, sub.cons_cons D, fun c => by simp [eq]⟩
theorem encoded_injective {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents} {xs : List (LinClause V)}
    (graph : Encoded F C P xs) (nd : xs.Nodup) :
    Set.InjOn C (↑(Finset.range xs.length) : Set Nat) := by
  classical
  have im : (Finset.range xs.length).image C = xs.toFinset := by
    ext D
    simpa only [Finset.mem_image,Finset.mem_range,List.mem_toFinset] using (graph.2 D).symm
  apply Finset.card_image_iff.mp
  rw [im,List.toFinset_card_of_nodup nd,Finset.card_range]

theorem actual_leaves {C : ClauseMap V} {P : Parents} {r n : Nat}
    (rules : ∀ i ≤ r, Rule (linOfClause '' PHP 4 3) C P i)
    (empty : ∀ a, FalseAt C a r) (hr : r<n)
    (inject : Set.InjOn C (↑(Finset.range n) : Set Nat)) :
    (WithArity P r 0).card=22 := by
  classical
  obtain ⟨leaf,_,_,lower,_⟩ := unique_leaves rules empty physicalAx allAx grid_essential
  have lt {j} (hj : j∈WithArity P r 0) : j≤r :=
    PEqualNP.Outside.L_pcx_118.Bridge.walk_le (bounded_edge rules) ((live_iff rules).1 (Finset.mem_filter.1 hj).1)
  have iny : Set.InjOn C (↑(WithArity P r 0) : Set Nat) := by
    intro i hi j hj eq
    exact inject (Finset.mem_range.2 ((lt hi).trans_lt hr)) (Finset.mem_range.2 ((lt hj).trans_lt hr)) eq
  have incl : (WithArity P r 0).image C ⊆ Finset.univ.image physicalAx := by
    intro d hd
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hd
    have pnil : P j=[] := List.length_eq_zero_iff.mp (Finset.mem_filter.1 hj).2
    have axm : C j∈linOfClause '' PHP 4 3 := by
      rcases rules j (lt hj) with ⟨_,f⟩ | ⟨k,_,h,_⟩ | ⟨k,_,l,_,h,_⟩
      · exact f
      · rw [pnil] at h
        contradiction
      · rw [pnil] at h
        contradiction
    rw [allAx] at axm
    obtain ⟨k,e⟩ := axm
    exact Finset.mem_image.2 ⟨k,Finset.mem_univ _,e⟩
  have ub := (Finset.card_le_card incl).trans Finset.card_image_le
  rw [Finset.card_image_of_injOn iny,Finset.card_univ,Fintype.card_fin] at ub
  simpa using le_antisymm ub (by simpa using lower)

theorem php_sat (D : LinClause V) (h : D ∈ (linOfClause '' PHP 4 3)) :
    ∃ a, LinClauseSat a D := by
  obtain ⟨A,ha,rfl⟩ := h
  rcases ha with ⟨i,rfl⟩ | ⟨i,j,h,ne,rfl⟩
  · refine ⟨fun _ => true,({(i,(0 : Fin 3))},true),?_,(singleton_sat _ _ _).2 rfl⟩
    exact Finset.mem_image.2 ⟨((i,(0 : Fin 3)),true),by simp,rfl⟩
  · refine ⟨fun _ => false,({(i,h)},false),?_,(singleton_sat _ _ _).2 rfl⟩
    exact Finset.mem_image.2 ⟨((i,h),false),by simp,rfl⟩

theorem posted_first (π : List (LinClause V)) (proof : IsLinRefutation (PHP 4 3) π)
    (short : π.length≤51) :
    ∃ (C : ClauseMap V) (P : Parents) (r : Nat) (own : Leaf P r → Nat) (index : Leaf P r → Fin 22),
      (∀ i ≤ r, Rule (linOfClause '' PHP 4 3) C P i) ∧
      (∀ a, FalseAt C a r) ∧ (WithArity P r 0).card = 22 ∧
      (WithArity P r 1).card + Surplus P r ≤ 8 ∧
      (∀ k, C k.val = physicalAx (index k)) ∧ Function.Injective index ∧
      (∀ k, own k ∈ Live P r ∧ Stop P r (own k) ∧
         PEqualNP.Outside.L_pcx_118.Bridge.Walk (Private P r) (own k) k.val) ∧
      ∀ u∈Live P r, Stop P r u → u<r → (∀ k, u≤own k) →
        ∃ g∈groups, ∀ k, (own k=u ↔ (index k).val+1∈g.included) := by
  classical
  obtain ⟨xs,der,nd,ss,mem⟩ := derivation_dedup proof.1
  have empty : ∅∈xs.filter useful := List.mem_filter.2
    ⟨(mem _).1 proof.2,(useful_spec _).2 ⟨fun _ => false, by simp [LinClauseSat]⟩⟩
  obtain ⟨C,P,graph⟩ := build_graph (prune_taut der)
  obtain ⟨r,hr,bottom,prev,root⟩ := first_false graph empty php_sat
  have rules : ∀ i≤r, Rule (linOfClause '' PHP 4 3) C P i := fun i hi => graph.1 i (hi.trans_lt hr)
  have size := actual_leaves rules bottom hr (encoded_injective graph (nd.filter _))
  obtain ⟨own,index,grid,inj,spec,first⟩ := physical_first rules bottom size
  have length : (Live P r).card ≤51 :=
    (live_card_le _ _).trans ((Nat.succ_le_of_lt hr).trans ((List.length_filter_le _ _).trans (ss.length_le.trans short)))
  have num := arity_count rules
  rw [size] at num
  refine ⟨C,P,r,own,index,rules,bottom,size,by omega,grid,inj,spec,?_⟩
  intro u hu stop ur earliest
  exact first u hu stop earliest (prev u ur) (encoded_useful graph (ur.trans hr))
structure Later (prev : List Nat) (chosen : Nat → Bool) (region : Nat → Prop) : Prop where
  exclusive : ∀ x, AllOn chosen (labels x) → region x
  upper : ∀ x, region x → AnyOn chosen (labels x) ∨ (∃ i∈labels x, i∈prev)
  closed : ∀ x y z, region x → region y → region z → region (x ^^^ y ^^^ z)
  normal : ∃ v : Nat → Bool, (∀ x y, v (x ^^^ y)=Bool.xor (v x) (v y)) ∧ v 0=false ∧
    (∃ i<12, v (1 <<< i)=true) ∧ (∀ x y, region x → region y → v x=v y)

noncomputable def onSite {P : Parents} {r : Nat} (index : Leaf P r → Fin 22)
    (own : Leaf P r → Nat) (u n : Nat) : Bool := by
  classical
  exact decide (∃ k : Leaf P r, (index k).val+1=n ∧ own k=u)
noncomputable def earlier {P : Parents} {r : Nat} (index : Leaf P r → Fin 22)
    (own : Leaf P r → Nat) (u : Nat) : List Nat := by
  classical
  exact ((List.range 22).map (fun i => i+1)).filter
    (fun n => decide (∃ k : Leaf P r, (index k).val+1=n ∧ own k<u))

theorem layers {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule (linOfClause '' PHP 4 3) C P i)
    (empty : ∀ a, FalseAt C a r) (size : (WithArity P r 0).card=22) :
    ∃ own : Leaf P r → Nat, ∃ index : Leaf P r → Fin 22,
      (∀ k, C k.val=physicalAx (index k)) ∧ Function.Injective index ∧
      (∀ k, own k ∈ Live P r ∧ Stop P r (own k) ∧
         PEqualNP.Outside.L_pcx_118.Bridge.Walk (Private P r) (own k) k.val) ∧
      ∀ u∈Live P r, Stop P r u →
      (∃ a, LinClauseSat a (C u)) → (∃ a, FalseAt C a u) →
      (∀ i∈earlier index own u, onSite index own u i=false) ∧
      Later (earlier index own u) (onSite index own u) (fun x => FalseAt C (assignment x) u) ∧
      (∀ x, FalseAt C (assignment x) u → AnyOn (onSite index own u) (labels x) ∨
          ∃ k : Leaf P r, (index k).val+1∈labels x ∧ own k<u ∧ FalseAt C (assignment x) (own k)) := by
  classical
  obtain ⟨leaf,_,spec,_,complete⟩ := unique_leaves rules empty physicalAx allAx grid_essential
  have surj (k : Leaf P r) : ∃ i, leaf i=k.val := complete (by simpa using size) k.val k.property
  choose index elem using surj
  have indexed (k : Leaf P r) : C k.val=physicalAx (index k) := elem k ▸ (spec (index k)).2
  have unique : Function.Injective index := by
    intro k j eq
    apply Subtype.ext
    exact (elem k).symm.trans ((congrArg leaf eq).trans (elem j))
  obtain ⟨own,owned,lower,upper⟩ := owners rules empty
  refine ⟨own,index,indexed,unique,owned,?_⟩
  intro u lu su pos neg
  have atone (k : Leaf P r) : onSite index own u ((index k).val+1)=true ↔ own k=u := by
    simp only [onSite,decide_eq_true_eq]
    constructor
    · rintro ⟨j,e,h⟩
      exact (unique (Fin.ext (by omega) : index j=index k)) ▸ h
    · exact fun e => ⟨k,rfl,e⟩
  have before (k : Leaf P r) (h : own k<u) : (index k).val+1∈earlier index own u := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨(index k).val,List.mem_range.mpr (index k).isLt,rfl⟩,?_⟩
    exact decide_eq_true ⟨k,rfl,h⟩
  have indexgrid (x : Nat) (k : Leaf P r) :
      FalseAt C (assignment x) k.val ↔ (index k).val+1 ∈ labels x := by
    simpa only [FalseAt,indexed] using grid_false x (index k)
  have sharp (x : Nat) (h : FalseAt C (assignment x) u) :
      AnyOn (onSite index own u) (labels x) ∨
      ∃ k : Leaf P r, (index k).val+1∈labels x ∧ own k<u ∧ FalseAt C (assignment x) (own k) := by
    obtain ⟨k,bad,home | old⟩ := upper (assignment x) u lu su h
    · exact Or.inl ⟨_,(indexgrid x k).1 bad,(atone k).2 home⟩
    · exact Or.inr ⟨k,(indexgrid x k).1 bad,old⟩
  refine ⟨?_,?_,sharp⟩
  · intro i hi
    obtain ⟨k,ek,lt⟩ : ∃ k : Leaf P r, (index k).val+1=i ∧ own k<u :=
      of_decide_eq_true (List.mem_filter.mp hi).2
    rw [←ek]
    cases eq : onSite index own u ((index k).val+1)
    · rfl
    · exact False.elim ((Nat.ne_of_lt lt) ((atone k).1 eq))
  · constructor
    · intro x h
      exact lower (assignment x) u (fun k bad => (atone k).1 (h _ ((indexgrid x k).1 bad)))
    · intro x ff
      rcases sharp x ff with h | ⟨k,bk,lt,_⟩
      · exact Or.inl h
      · exact Or.inr ⟨_,bk,before k lt⟩
    · exact flat_closed (C u)
    · exact flat_normal (C u) pos neg

theorem posted_layers (π : List (LinClause V)) (proof : IsLinRefutation (PHP 4 3) π)
    (short : π.length≤51) :
    ∃ (C : ClauseMap V) (P : Parents) (r : Nat) (own : Leaf P r → Nat) (index : Leaf P r → Fin 22),
      (∀ i ≤ r, Rule (linOfClause '' PHP 4 3) C P i) ∧
      (∀ a, FalseAt C a r) ∧ (WithArity P r 0).card = 22 ∧
      (WithArity P r 1).card + Surplus P r ≤ 8 ∧
      (∀ k, C k.val = physicalAx (index k)) ∧ Function.Injective index ∧
      (∀ k, own k ∈ Live P r ∧ Stop P r (own k) ∧
         PEqualNP.Outside.L_pcx_118.Bridge.Walk (Private P r) (own k) k.val) ∧
      ∀ u∈Live P r, Stop P r u → u<r →
      (∀ i∈earlier index own u, onSite index own u i=false) ∧
      Later (earlier index own u) (onSite index own u) (fun x => FalseAt C (assignment x) u) ∧
      (∀ x, FalseAt C (assignment x) u → AnyOn (onSite index own u) (labels x) ∨
          ∃ k : Leaf P r, (index k).val+1∈labels x ∧ own k<u ∧ FalseAt C (assignment x) (own k)) := by
  classical
  obtain ⟨xs,der,nd,ss,mem⟩ := derivation_dedup proof.1
  have empty : ∅∈xs.filter useful := List.mem_filter.2
    ⟨(mem _).1 proof.2,(useful_spec _).2 ⟨fun _ => false, by simp [LinClauseSat]⟩⟩
  obtain ⟨C,P,graph⟩ := build_graph (prune_taut der)
  obtain ⟨r,hr,bottom,prev,root⟩ := first_false graph empty php_sat
  have rules : ∀ i≤r, Rule (linOfClause '' PHP 4 3) C P i := fun i hi => graph.1 i (hi.trans_lt hr)
  have size := actual_leaves rules bottom hr (encoded_injective graph (nd.filter _))
  obtain ⟨own,index,grid,inj,spec,all⟩ := layers rules bottom size
  have length : (Live P r).card ≤51 :=
    (live_card_le _ _).trans ((Nat.succ_le_of_lt hr).trans ((List.length_filter_le _ _).trans (ss.length_le.trans short)))
  have num := arity_count rules
  rw [size] at num
  refine ⟨C,P,r,own,index,rules,bottom,size,by omega,grid,inj,spec,?_⟩
  intro u hu stop ur
  exact all u hu stop (prev u ur) (encoded_useful graph (ur.trans hr))

end PEqualNP.Outside.L_pcx_120.Oldest

namespace PEqualNP.Outside.L_pcx_120_owner
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_118.Bridge PEqualNP.Outside.L_pcx_118.Graph

theorem mergeBefore {E : Nat → Nat → Prop} (dec : ∀ {i j}, E i j → j < i)
    {r c d k : Nat} (rc : E r c) (rd : E r d) (ne : c ≠ d)
    (left : Walk E c k) (right : Walk E d k) :
    ∃ p q m, E p m ∧ E q m ∧ p ≠ q ∧ Walk E m k := by
  induction left with
  | refl =>
    rcases right.cases_tail with same | ⟨q,w,eq⟩
    · exact (ne same).elim
    · have lt : q < r := (walk_le dec w).trans_lt (dec rd)
      exact ⟨r,q,c,rc,eq,(ne_of_lt lt).symm,.refl⟩
  | @tail u v previous last ih =>
    rcases right.cases_tail with same | ⟨q,w,hq⟩
    · subst v
      have lt : u < r := (walk_le dec previous).trans_lt (dec rc)
      exact ⟨u,r,d,last,rd,ne_of_lt lt,.refl⟩
    · by_cases same : u=q
      · subst q
        obtain ⟨s,t,m,e1,e2,diff,w'⟩ := ih w
        exact ⟨s,t,m,e1,e2,diff,.tail w' last⟩
      · exact ⟨u,q,v,last,hq,same,.refl⟩

theorem unownedSide {V : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r c d k : Nat}
    (rules : ∀ i ≤ r, Rule F C P i)
    (rc : Used P r r c) (rd : Used P r r d) (ne : c ≠ d)
    (privatePath : Walk (Private P r) r k)
    (left : Walk (Used P r) c k) (right : Walk (Used P r) d k) : False := by
  obtain ⟨p,q,m,ep,eq,diff,w⟩ := mergeBefore (fun e => used_desc rules e) rc rd ne left right
  have sm : Stop P r m := Or.inr (shared_degree ep.1 eq.1 ep.2 eq.2 diff)
  have w' : Walk (fun i j => Used P r i j ∧ True) m k := walk_sub (fun h => ⟨h,True.intro⟩) w
  have back := retreat privatePath sm w'
  have rm := walk_le (fun {i j} (h : Used P r i j ∧ True) => used_desc rules h.1) back
  have mr := (used_desc rules ep).trans_le (walk_le (bounded_edge rules) ((live_iff rules).1 ep.1))
  omega

theorem rootCoverage {V K : Type} [DecidableEq V] {F : Set (LinClause V)}
    {C : ClauseMap V} {P : Parents} {r c d : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (rc : Used P r r c) (rd : Used P r r d) (ne : c ≠ d)
    (leaf own : K → Nat) (privatePath : ∀ k, Walk (Private P r) (own k) (leaf k))
    (side : (V → Bool) → Bool) (bad point : (V → Bool) → K → Prop)
    (privateOnly : ∀ a k, point a k → ∀ j, bad a j → j=k)
    (marked : ∀ a, FalseAt C a (if side a then c else d))
    (route : ∀ a, ∃ k, bad a k ∧ Walk (fun i j => Used P r i j ∧ FalseAt C a j)
      (if side a then c else d) (leaf k))
    (a : V → Bool)
    (blocked : ∀ k, bad a k → own k=r → ∃ b, point b k ∧ side a ≠ side b) :
    ∃ k, bad a k ∧ own k ≠ r ∧ FalseAt C a (own k) := by
  obtain ⟨k,bk,w⟩ := route a
  have start : Used P r r (if side a then c else d) := by cases h : side a <;> simp [h,rc,rd]
  have first : Walk (fun i j => Used P r i j ∧ FalseAt C a j) r (if side a then c else d) :=
    Relation.ReflTransGen.single ⟨start,marked a⟩
  have path := first.trans w
  have cut := retreat (privatePath k) (Or.inl rfl : Stop P r r) path
  have notRoot : own k ≠ r := by
    intro eq
    obtain ⟨b,pb,diff⟩ := blocked k bk eq
    obtain ⟨j,bj,wb⟩ := route b
    have same := privateOnly b k pb j bj
    subst j
    have x : Walk (Used P r) (if side a then c else d) (leaf k) := walk_sub (fun h => h.1) w
    have y : Walk (Used P r) (if side b then c else d) (leaf k) := walk_sub (fun h => h.1) wb
    have priv : Walk (Private P r) r (leaf k) := eq ▸ privatePath k
    cases ha : side a <;> cases hb : side b
    · exact diff (ha.trans hb.symm)
    · exact unownedSide rules rc rd ne priv (by simpa [hb] using y) (by simpa [ha] using x)
    · exact unownedSide rules rc rd ne priv (by simpa [ha] using x) (by simpa [hb] using y)
    · exact diff (ha.trans hb.symm)
  refine ⟨k,bk,notRoot,?_⟩
  rcases cut.cases_tail with same | ⟨p,wp,ep⟩
  · exact (notRoot same).elim
  · exact ep.2

end PEqualNP.Outside.L_pcx_120_owner

namespace PEqualNP.Outside.L_pcx_120.Oldest
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_118.Linear PEqualNP.Outside.L_pcx_118.Graph
open PEqualNP.Outside.L_pcx_118.Bridge PEqualNP.Outside.L_pcx_120_owner

def OpposingPacks : Prop := ∀ f : Nat, f ≠ 0 → f < 4096 →
  ∃ pt : Fin 9 → Nat, ∀ i k, k ∈ labels (pt i) →
    parity (pt i) f ≠ parity (privatePoints.getD (k-1) 0) f ∧
    ∀ j, k ∈ labels (pt j) → i=j

theorem postedOwners (pack : OpposingPacks) (π : List (LinClause V))
    (proof : IsLinRefutation (PHP 4 3) π) :
    ∃ (C : ClauseMap V) (P : Parents) (r : Nat) (own : Leaf P r → Nat)
      (index : Leaf P r → Fin 22) (paid : Fin 9 → Leaf P r),
      (∀ i ≤ r, Rule (linOfClause '' PHP 4 3) C P i) ∧ (∀ a, FalseAt C a r) ∧
      (∀ k, C k.val = physicalAx (index k)) ∧ Function.Injective index ∧
      (∀ k, own k ∈ Live P r ∧ Stop P r (own k) ∧ Walk (Private P r) (own k) k.val) ∧
      Function.Injective paid ∧ ∀ i, own (paid i) ≠ r := by
  classical
  obtain ⟨xs,der,nd,_,mem⟩ := derivation_dedup proof.1
  have empty : ∅∈xs.filter useful := List.mem_filter.2
    ⟨(mem _).1 proof.2,(useful_spec _).2 ⟨fun _ => false, by simp [LinClauseSat]⟩⟩
  obtain ⟨C,P,graph⟩ := build_graph (prune_taut der)
  obtain ⟨r,hr,bottom,_,c,_,d,_,ne,parents,f,fnz,mark⟩ := first_false graph empty php_sat
  have rules : ∀ i≤r, Rule (linOfClause '' PHP 4 3) C P i := fun i hi => graph.1 i (hi.trans_lt hr)
  have size := actual_leaves rules bottom hr (encoded_injective graph (nd.filter _))
  obtain ⟨own,index,grid,inj,home,_⟩ := layers rules bottom size
  have lr : r ∈ Live P r := (live_iff rules).2 .refl
  have rc : Used P r r c := ⟨lr,by simp [Edge,parents]⟩
  have rd : Used P r r d := ⟨lr,by simp [Edge,parents]⟩
  let side (a : V → Bool) : Bool := decide (Odd (f.filter (fun v => a v=true)).card)
  have marked (a) : FalseAt C a (if side a then c else d) := by
    by_cases h : Odd (f.filter (fun v => a v=true)).card <;> simpa [side,h] using mark a
  have route (a) : ∃ k : Leaf P r, FalseAt C a k.val ∧
      Walk (fun i j => Used P r i j ∧ FalseAt C a j) (if side a then c else d) k.val := by
    let u := if side a then c else d
    have lu : u ∈ Live P r := by
      cases h : side a
      · simpa [u,h] using live_closed rules lr rd.2
      · simpa [u,h] using live_closed rules lr rc.2
    have ur := walk_le (bounded_edge rules) ((live_iff rules).1 lu)
    obtain ⟨j,hj,_,fj,w⟩ := localized_route rules a ur (marked a)
    obtain ⟨w',lj⟩ := usedPath rules a lu w
    exact ⟨⟨j,Finset.mem_filter.2 ⟨lj,by simp [hj]⟩⟩,fj,w'⟩
  let ref (k : Leaf P r) := privatePoints.getD (index k).val 0
  have gridBad (x : Nat) (k : Leaf P r) :
      FalseAt C (assignment x) k.val ↔ (index k).val+1∈labels x := by
    change (¬LinClauseSat (assignment x) (C k.val)) ↔ _
    rw [grid,grid_false]
  have only (a : V → Bool) (k : Leaf P r) (ha : a=assignment (ref k))
      (j : Leaf P r) (bad : FalseAt C a j.val) : j=k := by
    subst a
    have m := (gridBad _ _).1 bad
    have t := List.contains_iff_mem.mpr m
    change (labels (privatePoints.getD (index k).val 0)).contains ((index j).val+1) = true at t
    rw [privatePoint,decide_eq_true_eq] at t
    exact inj t.symm
  obtain ⟨pt,hp⟩ := pack (formMask f) (mask_nz (Finset.nonempty_iff_ne_empty.mpr fnz)) (mask_lt f)
  have takeOne (i : Fin 9) : ∃ k : Leaf P r,
      (index k).val+1 ∈ labels (pt i) ∧ own k ≠ r := by
    have block (k : Leaf P r) (bad : FalseAt C (assignment (pt i)) k.val) (_ : own k=r) :
        ∃ b : V → Bool, b=assignment (ref k) ∧ side (assignment (pt i)) ≠ side b := by
      refine ⟨assignment (ref k), rfl, ?_⟩
      change decide (Odd _) ≠ decide (Odd _)
      rw [←parity_form,←parity_form]
      simpa [ref] using (hp i _ ((gridBad _ _).1 bad)).1
    obtain ⟨k,bk,off,_⟩ := rootCoverage rules rc rd ne (fun k : Leaf P r => k.val) own
      (fun k => (home k).2.2) side (fun a k => FalseAt C a k.val)
      (fun a k => a=assignment (ref k)) only marked route (assignment (pt i)) block
    exact ⟨k,(gridBad _ _).1 bk,off⟩
  choose paid bad off using takeOne
  refine ⟨C,P,r,own,index,paid,rules,bottom,grid,inj,home,?_,off⟩
  intro i j same
  apply (hp i _ (bad i)).2 j
  rw [same]
  exact bad j
end PEqualNP.Outside.L_pcx_120.Oldest

namespace PEqualNP.Outside.L_pcx_120.PointPack
open PEqualNP.Outside.L_pcx_120.Oldest PEqualNP.Outside.L_pcx_118.Linear
def boxes : Array Nat := #[183931299671609756222718914729217,183931299670946680267176922981122,93910470564865081017281470931714,170145227053964456829038159520405,183930893373364667596247438247176,102387879691419902030874630165768,102246615914408961543398178694408,173789646664789658390368365847816,183930893372701595582317545530128,102801348451708681165877640434448,102377838386536874830136276427536,173762412811889043001919375680272,93910335132116720769532260655888,173789646664797730811225452843792,173207815674289192640208029360912,173207815674289192647440368411408,171253459057865544986964808639025,169019380935815841065690590438016,175057338378538619868337796301920,89075381993954728137079828792416,102245532716874586835657641960544,173788563467255283682627829113952,89075382027003223068077854049376,104051573606241047930395729085536,173233966329655433319473021461600,102245532716882659256514728182544,173788563467263356103484915335952,168771038573490389742184760877840,168771038573490389734969215820560,173233966329663505740330107683600,168771038573490389733526459130640,168771038573490389733543253123856,175057338377940111466363173741328,102801349245066266053471521219344,89064257491537357750903540826896,173759163219285934638402023736080,102246616707774618853291903165200,173789647458155315707477635375888,173204566081686084275247216083728,89064257458488862821348270941280,173759163186237439708846753850464,104051573606159174463274541663328,102801355593476345533909048771680,173204566048637589345691946198112,102246623056184698330843917337696,173789653806565395177830898484320,102783889069455494355934111605520,173788564260620940992521905906448,168767788980887281370008755639056,168767788980887281370008759051024,173233967123021090627923636921104,168767788947838786440453484979464,102245539858650323623103029056776,173788570609031020470073219622152,168767788947838786440453484980304,173233973471431170108361869891664,173789653844336240968188450580560,180129334660834625393608036262785,173458324431020465521900019540496,174634677020135584375000002920962,175690100725317745515951743656576,86958218729160413193756475933730,51464001922680062637456585162766,46472588772071514452197649294401,184008075466874187790901240464449,46472627683354348374252818859017,194072527693606736381026827800646,184010551346935466344081998783105,184010841460944394370459843985937,52176880993043368597807612314145,52176726250538458171572446855692,52175023680057968691853824262241,183295002363325098052384431808588,52176880993034145512193538462472,188446071131308649492389778464836,183217012098338441922423549894825,189000836106446865580863105573005,169870773093362222966819903021843,167651978343395186761761963713608,169870773092845714179390649673811,164875745958248898515198594589320,183181105453568723843592225109001,61166081221543010395546028712969,169867120195835897186170450289218,185158155561088896327325789267016,182662395316186411830031591973458,61174746801817857186884276560009,63393135673338177222838090801289,185166820876893971009432788959369,183190449868644802394772275011594,185171153931500257913106266923018,183507904117460708402375476650513,63721904886974744852028717277713,87671100221998574461288933038152,182672337823865988470779479925773,224494884466638226087389637715048,223950210536285270726375815783437,183296240223073936526644634784520,188446915660341781456075308213317,189011811878463397292828464063592,175689924212692823897342084653586,47027224150378266326695192043657,265058485718949169428109415972938,264506363856393274505105485636673,265080749267937116915669766808641,184010551271377494605445774746633,182761474380914654184873551766537,193536504746588857072398998246409,176343713718526112372749980931081,251136184739111339993457788234258,174079809016441884898065570398726,209504817304221217998027262009904,210629720460221446898750519861888,177814638177828366591384708481034,210630958929746723052906959360528,175779210708880248491707535303170,173456160747179379728454846030464]
def shifts : Array (List Nat) := #[[27,45,195,245,325,1539,1589,1925,2565],[27,54,195,390,1539,3078],[45,54,325,390,2565,3078],[1,2,4,44,50,52,65,194,218,375,388,513,1537,2604,3074],[27,45,216,360,1560,1960,2600],[216,325,360,1560,1925,1960,2565,2600],[54,360,390,1960,2600,3078],[54,390,1960,2565,2600,3078],[27,54,216,432,1560,3120],[54,325,432,1925,2565,3120],[216,390,432,1560,3078,3120],[216,390,432,1560,2565,3078,3120],[45,54,360,432,2600,3120],[54,432,1925,2565,2600,3120],[245,390,432,1589,2600,3078,3120],[350,390,432,2590,2600,3078,3120],[8,16,19,32,37,38,144,328,352,416,1544,3088],[1,2,4,26,32,41,44,52,218,324,357,386,556,1537,1555,3124],[195,216,325,360,1728,2880],[45,216,360,1589,1728,2565,2880],[54,360,390,1728,2880,3078],[54,390,1728,2565,2880,3078],[45,245,325,1560,1728,2600,2880],[1539,1560,1728,2565,2600,2880],[54,390,1728,2600,2880,3078],[54,360,432,1728,2880,3120],[54,432,1728,2565,2880,3120],[350,390,432,1560,2880,3078,3120],[245,390,432,1560,2880,3078,3120],[54,432,1728,2600,2880,3120],[216,390,432,1589,2880,3078,3120],[216,390,432,2590,2880,3078,3120],[195,216,390,432,1728,3456],[216,325,390,432,1589,2565,3456],[54,432,1728,3078,3456],[54,432,1728,2565,3078,3456],[245,360,390,432,1560,2600,3456],[350,390,432,1560,2565,2600,3456],[54,432,1728,2600,3078,3456],[54,390,1728,3120,3456],[54,390,1728,2565,3120,3456],[1539,1560,1728,3078,3120,3456],[245,325,1560,1728,2565,3078,3120,3456],[54,390,1728,2600,3120,3456],[216,360,1589,1728,2600,3078,3120,3456],[216,1728,2565,2590,2600,3078,3120,3456],[325,350,360,390,432,2880,3456],[245,390,432,1589,2565,2880,3456],[54,432,1925,2880,3078,3456],[54,432,2758,2880,3078,3456],[216,390,432,1560,2600,2880,3456],[54,390,1960,2880,3120,3456],[216,360,1560,1925,1960,2880,3078,3120,3456],[216,1560,1960,2565,2758,2880,3078,3120,3456],[54,390,2800,2880,3120,3456],[245,1589,1925,2600,2800,2880,3078,3120,3456],[2565,2590,2600,2758,2800,2880,3078,3120,3456],[64,128,131,176,256,260,261,262,288,296,576,1600,2032,2624,3200],[1,2,4,18,26,44,50,52,176,194,217,301,386,706,1667,3460],[8,16,19,22,32,36,38,64,134,182,200,333,400,720,1544,2568],[1,2,4,8,16,32,64,128,203,321,436,836,1537,1744,3124,3488],[5,8,24,40,64,192,240,320,512,1536,1538,1590,1920,2560],[4,5,18,24,40,90,192,320,538,1536,1768,1920,2560,2754],[16,26,30,32,40,64,192,198,246,320,512,1536,1542,1590,1733,2560,2912,2992],[4,24,32,40,64,192,218,240,357,364,556,1536,1555,1562,1733,2560,2614],[8,24,30,128,192,198,240,256,320,324,512,1536,1542,1565,1968,2560],[2,4,18,40,155,192,256,301,320,706,1536,1565,1667,1730,2560,2821,2884],[5,24,30,32,44,134,192,320,720,1536,2560],[4,5,22,24,32,40,176,198,211,218,301,364,1562,1667,1744,2560,2597,2604],[2,3,6,16,24,48,53,128,192,384,704,3072],[3,4,6,11,24,48,128,192,344,384,536,1576,2949,3072],[3,6,13,24,36,48,53,88,192,203,384,1024,1541,1736,2584,3488],[1,3,4,8,24,32,48,67,192,422,436,1024,1734,1776,2613,3072,3124],[3,6,16,48,64,69,256,384,388,424,704,1541,2752,3072],[1,3,4,16,24,64,104,217,310,384,704,1566,1776,3072,3334,3460],[2,3,13,24,48,104,192,253,384,1440,1541,1566,2984,3072],[1,4,8,13,32,64,91,104,217,310,436,1412,1541,1566,1776,3110,3376],[1,2,48,128,373,434,512,515,1024,2573,2664,2752,3206,3472],[4,6,16,48,109,128,320,344,536,837,872,1414,1456,1768,2573,2752,3472],[2,5,6,32,48,64,128,373,512,515,872,1024,1414,2752,2881,3122],[4,5,6,32,40,48,67,320,384,704,837,1456,1734,2613,2629,2664,3206,3248],[1,2,6,16,40,256,373,384,512,515,1024,1565,2881,2984,3122],[4,5,6,16,40,48,256,384,512,704,1078,1565,1576,2888,3094],[2,5,6,22,40,48,198,256,384,704,2752],[4,5,6,32,43,48,104,320,323,384,704,1566,1768,2563],[2,5,6,8,11,16,48,64,88,128,222,320,361,552,2584,2752,2949],[4,5,6,8,16,40,48,64,128,182,221,384,406,1408,1576],[2,5,6,32,40,48,64,128,221,320,384,1408,1734],[4,5,6,32,40,43,48,128,221,320,323,1408,1734,1768,2563],[2,5,6,16,40,48,94,320,384,542,2984],[4,5,6,16,40,43,48,94,320,323,384,542,1776,2563],[2,5,6,22,40,176,197,198,344,384,517,2584,2881,3122],[4,5,6,22,40,48,176,198,384,832],[3,6,16,24,48,128,197,384,512,517,1856,2102,2752,2792,3072,3076],[3,4,6,11,24,48,260,384,512,832,1561,1729,2102,2949,3072],[3,6,24,32,36,48,88,192,384,539,832,1547,1736,2480,2584,3072],[1,4,6,32,197,260,436,512,517,1561,1576,1736,2102,2438,3124],[3,16,48,69,192,197,256,384,388,424,517,1541,1624,2752,3072],[3,4,6,24,36,48,64,69,192,217,384,832,1541,1729,3334,3460],[6,24,32,36,91,104,384,512,707,832,1547,1566,1736,2048,3376],[3,4,6,24,32,48,192,197,203,256,384,517,1576,3072,3488],[5,24,40,64,221,240,320,1408,1536,1584,2560,2564,2566,2592,2608],[2,4,8,30,40,64,192,320,1030,1051,1536,2373,2560,2614],[16,30,32,44,64,192,320,1024,1030,1536,1733,2408,2560],[4,16,30,32,108,218,240,1030,1051,1219,1562,1733,2093,2373,2604],[24,30,40,128,192,208,256,320,324,1030,1536,1565,1968,2560],[2,4,8,30,40,128,256,301,1024,1030,1565,1667,2048,2950],[5,16,32,36,128,256,1024,1072,1240,1565,1744,2048,2856],[2,4,30,32,40,211,240,256,320,1024,1030,1536,1565,1733,2048,2597],[832,864,1024,1026,1027,1072,1216,1240,1408,1414,2048,2053,2054,2088,2096,2304],[1,2,4,18,26,44,130,193,386,512,752,1024,2561,2881,3122],[8,16,22,32,36,37,38,144,400,512,710,1544,1547,2048],[1,2,4,8,16,32,260,357,388,436,512,1555,1736,2102,3124],[64,94,128,144,176,256,260,261,304,542,872,1414,1600,1603,2024,2624],[1,2,4,36,176,193,301,512,872,1414,1561,1667,2102,2561,2881,3122],[8,16,18,22,32,134,200,333,400,512,557,1024,2048,2568,2888,3094],[1,2,4,32,52,94,217,256,324,357,512,542,1024,1555,1624,1729,3460]]
def codes : Array Nat := #[163858831824601920211765428240384,490932649685063501426907068662920,327395740754832714516188698478220,689604441393274794562767342895748,899774902516711638765460156385682,1185645104613290080698895887158553,1022427603708313578173318522441373,736238013080409693140636957805462,1472154083772519408839688098189472,1758024285869097850773123828962343,1594806784964121348247546464245163,1308617194336217463214864899609252,2044206390371437724808749844797358,2207750785427232527822967165229491,2085098103729559437639928387590966,1880996375592025233284556544284978,2044206390371437724808749844797358,2207750785427232527822967165229491,2085098103729559437639928387590966,1880996375592025233284556544284978,1472154083772519408839688098189472,1758024285869097850773123828962343,1594806784964121348247546464245163,1308617194336217463214864899609252,899774902516711638765460156385682,1185645104613290080698895887158553,1022427603708313578173318522441373,736238013080409693140636957805462,163858831824601951174012866412601,490932649685063501426907068662920,327395740754832714516188698478220,2433891667307321549498774584394372,776488376024977146977638142053143,1062677966652881031451801889001117,1185647561000620402352853650705562,940022809073948771507123662440723,19653555560547350298460996878853,367646103699400168353223971948045,531183012629630955263942342132745,204109194769169372082873911254912,1921246738536592686563039910844722,2085100560116889758735334244227894,2207753241814562848918373021866419,2044208846758768046462707608344367,1348867557280784917051866083856933,1635057147908688801526029830804907,1758026742256428172427081592509352,1512401990329756541581351604244513,1348867557280784917051866083856933,1635057147908688801526029830804907,1758026742256428172427081592509352,1512401990329756541581351604244513,1921246738536592686563039910844722,2085100560116889758735334244227894,2207753241814562848918373021866419,2044208846758768046462707608344367,20921206160812473188105119187461,367646103699400168353223971948045,531183012629630955263942342132745,204109194769169372100466097299840,776488376024977146977638142053143,1062677966652881031451801889001117,1185647561000620402352853650705562,940022809073948771507123662440723,1799220415507416981305003076080937,1553595663580745350459273087816098,1390375667300580844266567701697318,1676565257928484728740731448645292,2248946915065551657791930818681524,1962764810563211785458418333751472,1962754848556388612075801419749552,2126294233367878567608892041042999,572691122649426882483007646729610,245617304788965299018505735192833,41376907956915077589457115874182,409154213719196095572289276544910,1226841234251609211230775134277147,981216482324937580385045146012308,817996486044773074192339759893528,1104186076672676958666503506841502,1226841234251609211230775134277147,981216482324937580385045146012308,817996486044773074192339759893528,1104186076672676958666503506841502,572691122649426882483007646729610,245617304788965299018643174211841,41386811481951727114525954081670,409154213719196095572289276544910,2248946915065551657791930818681524,1962764810563211785458418333751472,1962754848556388612075801419749552,2126294233367878567608892041042999,1799220415507416981305003076080937,1553595663580745350459273087816098,1390375667300580844266567701697318,1676565257928484728740731448645292,2166542139925115700350521457875896,2003005211500956065912802603997233,2003012717120448918200081839806513,2289194821622788790533560235514421,1716815620873052182577732632892973,1430626030245148297545051068257062,1553598119968075672113230851363107,1839468322064654114046666582135978,1144436439617244412503504691089183,858246848989340527470823126453272,981218938712267902039002909559317,1267089140808846343972438640332188,449404576663763549409324550014735,81448071440007003348614785352455,285867667733532752853123377135746,612941485593994336320042920199435,449404576663763549409324550014735,81448149415722368492196553900807,285867667733532752853124459266178,612941485593994336320042920199435,1144436439617244412503504691089183,858246848989340527470823126453272,981218938712267902039002909559317,1267089140808846343972438640332188,1716815620873052182577732632892973,1430626030245148297545051068257062,1553598119968075672113230851363107,1839468322064654114046666582135978,2166542139925115700350521457875896,2003005211500956065912802603997233,2003012717120448918200081839806513,2289194821622788790533560235514421,2166542139925115700350521457875896,2003005211500956065912802603997233,2003012717120448918200081839806513,2289194821622788790533560235514421,1716815620873052182577732632892973,1430626030245148297545051068257062,1553598119968075672113230851363107,1839468322064654114046666582135978,1144436439617244412503504691089183,858246848989340527470823126453272,981218938712267902039002909559317,1267089140808846343972438640332188,449404576663763549409324550014735,81448227391437733635778322449159,285867667733532752853125541396610,612941485593994336320042920199435,449404576663763549409324550014735,81448305367153098779360090997511,285867667733532752853126623527042,612941485593994336320042920199435,1144436439617244412503504691089183,858246848989340527470823126453272,981218938712267902039002909559317,1267089140808846343972438640332188,1716815620873052182577732632892973,1430626030245148297545051068257062,1553598119968075672113230851363107,1839468322064654114046666582135978,2166542139925115700350521457875896,2003005211500956065912802603997233,2003012717120448918200081839806513,2289194821622788790533560235514421,1799220415507416981305003076080937,1553595663580745350459273087816098,1390375667300580844266567701697318,1676565257928484728740731448645292,2248946915065551657791930818681524,1962764810563211785458418333751472,1962754848556388612075801419749552,2126294233367878567608892041042999,572691122649426882483007646729610,245617304788965299019330369306881,41436329107134974739870145119110,409154213719196095572289276544910,1226841234251609211230775134277147,981216482324937580385045146012308,817996486044773074192339759893528,1104186076672676958666503506841502,1226841234251609211230775134277147,981216482324937580385045146012308,817996486044773074192339759893528,1104186076672676958666503506841502,572691122649426882483007646729610,245617304788965299019467808325889,41446232632171624264938983326598,409154213719196095572289276544910,2248946915065551657791930818681524,1962764810563211785458418333751472,1962754848556388612075801419749552,2126294233367878567608892041042999,1799220415507416981305003076080937,1553595663580745350459273087816098,1390375667300580844266567701697318,1676565257928484728740731448645292,776488376024977146977638142053143,1062677966652881031451801889001117,1185647561000620402352853650705562,940022809073948771507123662440723,32330061563198579194902219964933,367646103699400168353223971948045,531183012629630955263942342132745,204109194769169372258795771704192,1921246738536592686563039910844722,2085100560116889758735334244227894,2207753241814562848918373021866419,2044208846758768046462707608344367,1348867557280784917051866083856933,1635057147908688801526029830804907,1758026742256428172427081592509352,1512401990329756541581351604244513,1348867557280784917051866083856933,1635057147908688801526029830804907,1758026742256428172427081592509352,1512401990329756541581351604244513,1921246738536592686563039910844722,2085100560116889758735334244227894,2207753241814562848918373021866419,2044208846758768046462707608344367,33597712163463702084546342273541,367646103699400168353223971948045,531183012629630955263942342132745,204109194769169372276387957749120,776488376024977146977638142053143,1062677966652881031451801889001117,1185647561000620402352853650705562,940022809073948771507123662440723,163858831824601980447410444320877,490932649685063501426907068662920,327395740754832714516188698478220,4543262266087099020584178690392708,899774902516711638765460156385682,1185645104613290080698895887158553,1022427603708313578173318522441373,736238013080409693140636957805462,1472154083772519408839688098189472,1758024285869097850773123828962343,1594806784964121348247546464245163,1308617194336217463214864899609252,2044206390371437724808749844797358,2207750785427232527822967165229491,2085098103729559437639928387590966,1880996375592025233284556544284978,2044206390371437724808749844797358,2207750785427232527822967165229491,2085098103729559437639928387590966,1880996375592025233284556544284978,1472154083772519408839688098189472,1758024285869097850773123828962343,1594806784964121348247546464245163,1308617194336217463214864899609252,899774902516711638765460156385682,1185645104613290080698895887158553,1022427603708313578173318522441373,736238013080409693140636957805462,163858831824601982699210258006129,490932649685063501426907068662920,327395740754832714516188698478220,4705521542916312672206132852392580]

def key (f : Nat) : Nat := ((codes[f/16]?.getD 0) >>> (7*(f%16))) % 128
def point (q : Nat) (i : Fin 9) : Nat := ((boxes[q]?.getD 0) >>> (12*i.val)) % 4096
def dirs (q : Nat) : List Nat := shifts[q]?.getD []
def row (q : Nat) : Bool :=
  (List.finRange 9).all fun i => (labels (point q i)).all fun k =>
    (dirs q).contains (point q i ^^^ privatePoints.getD (k-1) 0) &&
    (List.finRange 9).all fun j => i == j || !(labels (point q j)).contains k
def phase (f : Nat) : Bool :=
  f == 0 || (decide (key f < 117) && (dirs (key f)).all fun d => parity d f)
theorem unpack {q f : Nat} (hr : row q = true) (hd : (dirs q).all (fun d => parity d f) = true)
    (i : Fin 9) {k : Nat} (hk : k ∈ labels (point q i)) :
    parity (point q i) f ≠ parity (privatePoints.getD (k-1) 0) f ∧
    ∀ j, k ∈ labels (point q j) → i=j := by
  have hi := List.all_eq_true.mp hr i (by simp)
  have m := List.all_eq_true.mp hi k hk
  simp only [Bool.and_eq_true] at m
  have d := List.all_eq_true.mp hd _ (List.contains_iff_mem.mp m.1)
  rw [parity_left] at d
  constructor
  · intro e
    simp [e] at d
  · intro j hj
    have h := List.all_eq_true.mp m.2 j (by simp)
    simpa [hj] using h

set_option maxHeartbeats 0
set_option maxRecDepth 15000
private theorem geom0 : ∀ j : Fin 9, row (min 116 (0*9+j.val)) = true := by decide +kernel
private theorem geom1 : ∀ j : Fin 9, row (min 116 (1*9+j.val)) = true := by decide +kernel
private theorem geom2 : ∀ j : Fin 9, row (min 116 (2*9+j.val)) = true := by decide +kernel
private theorem geom3 : ∀ j : Fin 9, row (min 116 (3*9+j.val)) = true := by decide +kernel
private theorem geom4 : ∀ j : Fin 9, row (min 116 (4*9+j.val)) = true := by decide +kernel
private theorem geom5 : ∀ j : Fin 9, row (min 116 (5*9+j.val)) = true := by decide +kernel
private theorem geom6 : ∀ j : Fin 9, row (min 116 (6*9+j.val)) = true := by decide +kernel
private theorem geom7 : ∀ j : Fin 9, row (min 116 (7*9+j.val)) = true := by decide +kernel
private theorem geom8 : ∀ j : Fin 9, row (min 116 (8*9+j.val)) = true := by decide +kernel
private theorem geom9 : ∀ j : Fin 9, row (min 116 (9*9+j.val)) = true := by decide +kernel
private theorem geom10 : ∀ j : Fin 9, row (min 116 (10*9+j.val)) = true := by decide +kernel
private theorem geom11 : ∀ j : Fin 9, row (min 116 (11*9+j.val)) = true := by decide +kernel
private theorem geom12 : ∀ j : Fin 9, row (min 116 (12*9+j.val)) = true := by decide +kernel
private theorem geomAll (n : Nat) (h : n < 117) : row n = true := by
  let i : Fin 13 := ⟨n/9, by omega⟩
  let j : Fin 9 := ⟨n%9, Nat.mod_lt _ (by decide)⟩
  have site : ∀ i : Fin 13, row (min 116 (i.val*9+j.val)) = true := by
    intro k
    fin_cases k
    · exact geom0 j
    · exact geom1 j
    · exact geom2 j
    · exact geom3 j
    · exact geom4 j
    · exact geom5 j
    · exact geom6 j
    · exact geom7 j
    · exact geom8 j
    · exact geom9 j
    · exact geom10 j
    · exact geom11 j
    · exact geom12 j
  have eq : min 116 (i.val*9+j.val) = n := by dsimp [i,j]; omega
  simpa only [eq] using site i
private theorem sign0 : ∀ j : Fin 64, phase (min 4095 (0*64+j.val)) = true := by decide +kernel
private theorem sign1 : ∀ j : Fin 64, phase (min 4095 (1*64+j.val)) = true := by decide +kernel
private theorem sign2 : ∀ j : Fin 64, phase (min 4095 (2*64+j.val)) = true := by decide +kernel
private theorem sign3 : ∀ j : Fin 64, phase (min 4095 (3*64+j.val)) = true := by decide +kernel
private theorem sign4 : ∀ j : Fin 64, phase (min 4095 (4*64+j.val)) = true := by decide +kernel
private theorem sign5 : ∀ j : Fin 64, phase (min 4095 (5*64+j.val)) = true := by decide +kernel
private theorem sign6 : ∀ j : Fin 64, phase (min 4095 (6*64+j.val)) = true := by decide +kernel
private theorem sign7 : ∀ j : Fin 64, phase (min 4095 (7*64+j.val)) = true := by decide +kernel
private theorem sign8 : ∀ j : Fin 64, phase (min 4095 (8*64+j.val)) = true := by decide +kernel
private theorem sign9 : ∀ j : Fin 64, phase (min 4095 (9*64+j.val)) = true := by decide +kernel
private theorem sign10 : ∀ j : Fin 64, phase (min 4095 (10*64+j.val)) = true := by decide +kernel
private theorem sign11 : ∀ j : Fin 64, phase (min 4095 (11*64+j.val)) = true := by decide +kernel
private theorem sign12 : ∀ j : Fin 64, phase (min 4095 (12*64+j.val)) = true := by decide +kernel
private theorem sign13 : ∀ j : Fin 64, phase (min 4095 (13*64+j.val)) = true := by decide +kernel
private theorem sign14 : ∀ j : Fin 64, phase (min 4095 (14*64+j.val)) = true := by decide +kernel
private theorem sign15 : ∀ j : Fin 64, phase (min 4095 (15*64+j.val)) = true := by decide +kernel
private theorem sign16 : ∀ j : Fin 64, phase (min 4095 (16*64+j.val)) = true := by decide +kernel
private theorem sign17 : ∀ j : Fin 64, phase (min 4095 (17*64+j.val)) = true := by decide +kernel
private theorem sign18 : ∀ j : Fin 64, phase (min 4095 (18*64+j.val)) = true := by decide +kernel
private theorem sign19 : ∀ j : Fin 64, phase (min 4095 (19*64+j.val)) = true := by decide +kernel
private theorem sign20 : ∀ j : Fin 64, phase (min 4095 (20*64+j.val)) = true := by decide +kernel
private theorem sign21 : ∀ j : Fin 64, phase (min 4095 (21*64+j.val)) = true := by decide +kernel
private theorem sign22 : ∀ j : Fin 64, phase (min 4095 (22*64+j.val)) = true := by decide +kernel
private theorem sign23 : ∀ j : Fin 64, phase (min 4095 (23*64+j.val)) = true := by decide +kernel
private theorem sign24 : ∀ j : Fin 64, phase (min 4095 (24*64+j.val)) = true := by decide +kernel
private theorem sign25 : ∀ j : Fin 64, phase (min 4095 (25*64+j.val)) = true := by decide +kernel
private theorem sign26 : ∀ j : Fin 64, phase (min 4095 (26*64+j.val)) = true := by decide +kernel
private theorem sign27 : ∀ j : Fin 64, phase (min 4095 (27*64+j.val)) = true := by decide +kernel
private theorem sign28 : ∀ j : Fin 64, phase (min 4095 (28*64+j.val)) = true := by decide +kernel
private theorem sign29 : ∀ j : Fin 64, phase (min 4095 (29*64+j.val)) = true := by decide +kernel
private theorem sign30 : ∀ j : Fin 64, phase (min 4095 (30*64+j.val)) = true := by decide +kernel
private theorem sign31 : ∀ j : Fin 64, phase (min 4095 (31*64+j.val)) = true := by decide +kernel
private theorem sign32 : ∀ j : Fin 64, phase (min 4095 (32*64+j.val)) = true := by decide +kernel
private theorem sign33 : ∀ j : Fin 64, phase (min 4095 (33*64+j.val)) = true := by decide +kernel
private theorem sign34 : ∀ j : Fin 64, phase (min 4095 (34*64+j.val)) = true := by decide +kernel
private theorem sign35 : ∀ j : Fin 64, phase (min 4095 (35*64+j.val)) = true := by decide +kernel
private theorem sign36 : ∀ j : Fin 64, phase (min 4095 (36*64+j.val)) = true := by decide +kernel
private theorem sign37 : ∀ j : Fin 64, phase (min 4095 (37*64+j.val)) = true := by decide +kernel
private theorem sign38 : ∀ j : Fin 64, phase (min 4095 (38*64+j.val)) = true := by decide +kernel
private theorem sign39 : ∀ j : Fin 64, phase (min 4095 (39*64+j.val)) = true := by decide +kernel
private theorem sign40 : ∀ j : Fin 64, phase (min 4095 (40*64+j.val)) = true := by decide +kernel
private theorem sign41 : ∀ j : Fin 64, phase (min 4095 (41*64+j.val)) = true := by decide +kernel
private theorem sign42 : ∀ j : Fin 64, phase (min 4095 (42*64+j.val)) = true := by decide +kernel
private theorem sign43 : ∀ j : Fin 64, phase (min 4095 (43*64+j.val)) = true := by decide +kernel
private theorem sign44 : ∀ j : Fin 64, phase (min 4095 (44*64+j.val)) = true := by decide +kernel
private theorem sign45 : ∀ j : Fin 64, phase (min 4095 (45*64+j.val)) = true := by decide +kernel
private theorem sign46 : ∀ j : Fin 64, phase (min 4095 (46*64+j.val)) = true := by decide +kernel
private theorem sign47 : ∀ j : Fin 64, phase (min 4095 (47*64+j.val)) = true := by decide +kernel
private theorem sign48 : ∀ j : Fin 64, phase (min 4095 (48*64+j.val)) = true := by decide +kernel
private theorem sign49 : ∀ j : Fin 64, phase (min 4095 (49*64+j.val)) = true := by decide +kernel
private theorem sign50 : ∀ j : Fin 64, phase (min 4095 (50*64+j.val)) = true := by decide +kernel
private theorem sign51 : ∀ j : Fin 64, phase (min 4095 (51*64+j.val)) = true := by decide +kernel
private theorem sign52 : ∀ j : Fin 64, phase (min 4095 (52*64+j.val)) = true := by decide +kernel
private theorem sign53 : ∀ j : Fin 64, phase (min 4095 (53*64+j.val)) = true := by decide +kernel
private theorem sign54 : ∀ j : Fin 64, phase (min 4095 (54*64+j.val)) = true := by decide +kernel
private theorem sign55 : ∀ j : Fin 64, phase (min 4095 (55*64+j.val)) = true := by decide +kernel
private theorem sign56 : ∀ j : Fin 64, phase (min 4095 (56*64+j.val)) = true := by decide +kernel
private theorem sign57 : ∀ j : Fin 64, phase (min 4095 (57*64+j.val)) = true := by decide +kernel
private theorem sign58 : ∀ j : Fin 64, phase (min 4095 (58*64+j.val)) = true := by decide +kernel
private theorem sign59 : ∀ j : Fin 64, phase (min 4095 (59*64+j.val)) = true := by decide +kernel
private theorem sign60 : ∀ j : Fin 64, phase (min 4095 (60*64+j.val)) = true := by decide +kernel
private theorem sign61 : ∀ j : Fin 64, phase (min 4095 (61*64+j.val)) = true := by decide +kernel
private theorem sign62 : ∀ j : Fin 64, phase (min 4095 (62*64+j.val)) = true := by decide +kernel
private theorem sign63 : ∀ j : Fin 64, phase (min 4095 (63*64+j.val)) = true := by decide +kernel
private theorem signAll (n : Nat) (h : n < 4096) : phase n = true := by
  let i : Fin 64 := ⟨n/64, by omega⟩
  let j : Fin 64 := ⟨n%64, Nat.mod_lt _ (by decide)⟩
  have site : ∀ i : Fin 64, phase (min 4095 (i.val*64+j.val)) = true := by
    intro k
    fin_cases k
    · exact sign0 j
    · exact sign1 j
    · exact sign2 j
    · exact sign3 j
    · exact sign4 j
    · exact sign5 j
    · exact sign6 j
    · exact sign7 j
    · exact sign8 j
    · exact sign9 j
    · exact sign10 j
    · exact sign11 j
    · exact sign12 j
    · exact sign13 j
    · exact sign14 j
    · exact sign15 j
    · exact sign16 j
    · exact sign17 j
    · exact sign18 j
    · exact sign19 j
    · exact sign20 j
    · exact sign21 j
    · exact sign22 j
    · exact sign23 j
    · exact sign24 j
    · exact sign25 j
    · exact sign26 j
    · exact sign27 j
    · exact sign28 j
    · exact sign29 j
    · exact sign30 j
    · exact sign31 j
    · exact sign32 j
    · exact sign33 j
    · exact sign34 j
    · exact sign35 j
    · exact sign36 j
    · exact sign37 j
    · exact sign38 j
    · exact sign39 j
    · exact sign40 j
    · exact sign41 j
    · exact sign42 j
    · exact sign43 j
    · exact sign44 j
    · exact sign45 j
    · exact sign46 j
    · exact sign47 j
    · exact sign48 j
    · exact sign49 j
    · exact sign50 j
    · exact sign51 j
    · exact sign52 j
    · exact sign53 j
    · exact sign54 j
    · exact sign55 j
    · exact sign56 j
    · exact sign57 j
    · exact sign58 j
    · exact sign59 j
    · exact sign60 j
    · exact sign61 j
    · exact sign62 j
    · exact sign63 j
  have eq : min 4095 (i.val*64+j.val) = n := by dsimp [i,j]; omega
  simpa only [eq] using site i

theorem nine (f : Nat) (hn : f ≠ 0) (hf : f < 4096) :
    ∃ pt : Fin 9 → Nat, ∀ i k, k ∈ labels (pt i) →
      parity (pt i) f ≠ parity (privatePoints.getD (k-1) 0) f ∧
      ∀ j, k ∈ labels (pt j) → i=j := by
  have h := signAll f hf
  simp only [phase, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · contradiction
  · exact ⟨point (key f), fun i _ m => unpack (geomAll _ h.1) h.2 i m⟩

end PEqualNP.Outside.L_pcx_120.PointPack

namespace PEqualNP.Outside.L_pcx_120.Oldest
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_118.Linear PEqualNP.Outside.L_pcx_118.Graph
open PEqualNP.Outside.L_pcx_118.Bridge PEqualNP.Outside.L_pcx_120_owner
theorem nineDistinct (π : List (LinClause V))
    (proof : IsLinRefutation (PHP 4 3) π) :
    ∃ (C : ClauseMap V) (P : Parents) (r : Nat) (own : Leaf P r → Nat)
      (index : Leaf P r → Fin 22) (paid : Fin 9 → Leaf P r),
      (∀ i ≤ r, Rule (linOfClause '' PHP 4 3) C P i) ∧ (∀ a, FalseAt C a r) ∧
      (∀ k, C k.val = physicalAx (index k)) ∧ Function.Injective index ∧
      (∀ k, own k ∈ Live P r ∧ Stop P r (own k) ∧ Walk (Private P r) (own k) k.val) ∧
      Function.Injective paid ∧ ∀ i, own (paid i) ≠ r :=
  postedOwners PEqualNP.Outside.L_pcx_120.PointPack.nine π proof
end PEqualNP.Outside.L_pcx_120.Oldest
