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
structure Mark where
  point : Nat
  hops : List (Nat × Nat)

def land (x : Nat) : List (Nat × Nat) → Nat
  | [] => x
  | (a,b)::rest => land (x ^^^ a ^^^ b) rest

def goodHop (g : Group) (t : Nat × Nat) : Bool :=
  sub (labels t.1) g.included && sub (labels t.2) g.included

def goodMark (g : Group) (m : Mark) : Bool :=
  m.hops.all (goodHop g) && sub (labels (land m.point m.hops)) g.excluded

theorem stay {c reg} (O : FlatOwner c reg) {g : Group} (mg : Matches c g)
    (hs : List (Nat × Nat)) (ok : hs.all (goodHop g)=true)
    (x : Nat) (hx : reg x) : reg (land x hs) := by
  induction hs generalizing x with
  | nil => exact hx
  | cons t ts ih =>
    simp only [List.all_cons,goodHop,Bool.and_eq_true] at ok
    obtain ⟨⟨a,b⟩,qs⟩ := ok
    exact ih qs _ (O.closed _ _ _ hx
      (O.exclusive _ (fun j hj => mg.1 _ (sub_mem a hj)))
      (O.exclusive _ (fun j hj => mg.1 _ (sub_mem b hj))))

theorem outside {c reg} (O : FlatOwner c reg) {g : Group} (mg : Matches c g)
    {x : Nat} (no : sub (labels x) g.excluded=true) : ¬reg x := by
  intro rx
  obtain ⟨k,hk,hc⟩ := O.upper x rx
  exact Bool.noConfusion ((mg.2 _ (sub_mem no hk)).symm.trans hc)

def clearedAt (row : List Mark) (g : Group) (x : Nat) : Bool :=
  sub (labels x) g.excluded || row.any (fun t => t.point == x)

def record (sample : List Nat) (b : Nat) (g : Group) (row : List Mark) : Bool :=
  row.all (goodMark g) && decide ((sample.filter (fun x => !clearedAt row g x)).length ≤ b)

theorem coverage_sum (xs : List Nat) (v : Fin 5 → Nat → Bool)
    (cov : ∀ x∈xs, ∃ i, v i x=true) :
    xs.length ≤ ∑ i, (xs.filter (v i)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨j,hj⟩ := cov x (by simp)
    have h := ih (fun y hy => cov y (by simp [hy]))
    have one : 1 ≤ ∑ i : Fin 5, (if v i x then 1 else 0 : Nat) := by
      calc
        1 = (if v j x then 1 else 0 : Nat) := by simp [hj]
        _ ≤ _ := Finset.single_le_sum (f := fun i : Fin 5 => if v i x then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have add (i : Fin 5) : (((x::xs).filter (v i)).length) =
        (xs.filter (v i)).length + (if v i x then 1 else 0) := by
      cases hv : v i x <;> simp [hv]
    simp only [List.length_cons, add, Finset.sum_add_distrib]
    omega
structure WideRow where
  flags : Nat
  marks : List Mark

structure Trial where
  form : Nat
  cost : Nat
  indices : List Nat

def validWide (dict : List Nat) (rr : WideRow) (g : Group) : Bool :=
  rr.marks.all (goodMark g) && (List.range dict.length).all (fun i =>
    rr.flags.testBit i || clearedAt rr.marks g (dict.getD i 0))

def fits (r : WideRow) (t : Trial) : Bool :=
  decide ((t.indices.filter r.flags.testBit).length ≤ t.cost)

def legal (dict : List Nat) (baseRows : List WideRow) (t : Trial) : Bool :=
  (t.indices.all (fun i => decide (i < dict.length)) &&
    decide (5*t.cost < t.indices.length)) && baseRows.all (fun r => fits r t)

theorem aligned_point {c reg} (O : FlatOwner c reg) {g : Group} (mg : Matches c g)
    {dict r} (ok : validWide dict r g=true) {i : Nat} (hi : i < dict.length)
    (h : reg (dict.getD i 0)) : r.flags.testBit i=true := by
  simp only [validWide,Bool.and_eq_true] at ok
  have z := List.all_eq_true.mp ok.2 i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true] at z
  rcases z with yes | no
  · exact yes
  · simp only [clearedAt,Bool.or_eq_true] at no
    rcases no with direct | marked
    · exact (outside O mg direct h).elim
    · obtain ⟨m,hm,eq⟩ := List.any_eq_true.mp marked
      have good := List.all_eq_true.mp ok.1 m hm
      simp only [goodMark,Bool.and_eq_true] at good
      have v : m.point = dict.getD i 0 := beq_iff_eq.mp eq
      exact (outside O mg good.2 (stay O mg m.hops good.1 _ (v.symm ▸ h))).elim

def pairedWide (dict : List Nat) : List Group → List WideRow → Bool
  | [],[] => true
  | g::gs,r::rs => validWide dict r g && pairedWide dict gs rs
  | _,_ => false

theorem wide_spec {dict gs rs} (ok : pairedWide dict gs rs=true) (g) (mem : g∈gs) :
    ∃ r∈rs, validWide dict r g=true := by
  induction gs generalizing rs with
  | nil => simp at mem
  | cons h hs ih =>
    cases rs with
    | nil => simp [pairedWide] at ok
    | cons t ts =>
      simp only [pairedWide,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with eq | later
      · exact ⟨t,by simp,eq.symm ▸ ok.1⟩
      · obtain ⟨r,hr,valid⟩ := ih ok.2 later
        exact ⟨r,List.mem_cons_of_mem _ hr,valid⟩

theorem trial_five {dict rows t} (ok : pairedWide dict groups rows=true)
    (test : legal dict rows t=true) (chosen : Fin 5 → Nat → Bool)
    (region : Fin 5 → Nat → Prop) (O : ∀ i, FlatOwner (chosen i) (region i)) :
    ∃ k∈t.indices, ∀ i, ¬ region i (dict.getD k 0) := by
  classical
  simp only [legal,Bool.and_eq_true] at test
  have sel (i : Fin 5) : ∃ r∈rows, ∀ k∈t.indices, region i (dict.getD k 0) → r.flags.testBit k=true := by
    obtain ⟨g,hg,mg⟩ := first_owner (O i)
    obtain ⟨r,hr,valid⟩ := wide_spec ok g hg
    exact ⟨r,hr,fun k hk h => aligned_point (O i) mg valid
      (of_decide_eq_true (List.all_eq_true.mp test.1.1 k hk)) h⟩
  choose row hr showrow using sel
  by_contra! cover
  have reached := coverage_sum t.indices (fun i => (row i).flags.testBit)
    (fun k hk => by obtain ⟨i,hi⟩ := cover k hk; exact ⟨i,showrow i k hk hi⟩)
  have each (i : Fin 5) : (t.indices.filter (row i).flags.testBit).length ≤ t.cost :=
    of_decide_eq_true (List.all_eq_true.mp test.2 _ (hr i))
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun i _ => each i)
  have bound : t.indices.length ≤ 5*t.cost := by simpa using reached.trans sum
  exact (Nat.not_lt_of_ge bound) (of_decide_eq_true test.1.2)
def dictionary : List Nat := [4,14,20,68,70,80,84,85,86,114,116,132,142,156,160,163,177,180,226,270,277,290,298,305,306,401,410,418,421,428,514,518,528,532,533,540,544,597,604,611,618,619,622,640,644,653,662,668,672,681,690,716,737,746,768,772,779,793,804,806,810,820,842,848,849,852,867,914,1028,1037,1038,1059,1060,1068,1073,1076,1094,1101,1110,1126,1129,1138,1166,1172,1180,1186,1187,1201,1236,1249,1250,1274,1280,1285,1286,1291,1298,1299,1305,1306,1316,1317,1324,1345,1352,1353,1354,1364,1380,1425,1612,1633,1649,1684,1686,1697,1698,1705,1758,1800,1801,1802,1810,1892,2067,2069,2070,2081,2118,2123,2131,2136,2137,2150,2158,2164,2179,2190,2194,2195,2202,2212,2213,2220,2231,2238,2249,2258,2284,2316,2318,2324,2325,2333,2337,2338,2346,2353,2403,2432,2434,2444,2448,2455,2465,2580,2634,2641,2652,2659,2673,2689,2696,2697,2714,2724,2725,2788,2822,2836,2837,2844,2850,2851,2868,2923,2926,3092,3098,3116,3154,3161,3172,3203,3210,3214,3217,3219,3221,3232,3235,3239,3249,3300,3329,3333,3336,3340,3356,3360,3361,3363,3368,3410,3424,3466,3473,3507,3554,3558,3673,3750,3890,3978,4002]
def rs0 : List WideRow := [
⟨0x0,[]⟩,
⟨0x524080000010048000000800800100100000008041081100004020,[]⟩,
⟨0x30020004080180000101000000807000101000c01800c0000819,[]⟩,
⟨0x3800002000000000f000000000000ff00000001fc0000007,[]⟩,
⟨0x3fffffff,[]⟩,
⟨0x10000000820020000204001201200204800120200302220000000000,[]⟩]
def gs0 : List Group := [
⟨[],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[1],[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[2],[1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[3],[1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[4],[1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[5],[1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page0 : pairedWide dictionary gs0 rs0=true := by decide +kernel
def rs6 : List WideRow := [
⟨0x1000000082000680400400160001828002012005001002a000000080,[]⟩,
⟨0x10000000860001400014005a00404700080120004028074000000000,[]⟩,
⟨0x1000000002912e80000000000129800000000005031222a400000000,[]⟩,
⟨0x90000000062071400000000003e0400000000000532aa74800000000,[]⟩,
⟨0x10000000060207c0000000000841c00000000007c03807e000000000,[]⟩,
⟨0x4220002050004008000b1c045444000b080240080004400005000300,[]⟩]
def gs6 : List Group := [
⟨[6],[1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[7],[1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[8],[1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[9],[1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[10],[1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[11],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page6 : pairedWide dictionary gs6 rs6=true := by decide +kernel
def rs12 : List WideRow := [
⟨0x1ae80032e00004009000b1f00005400000c640008002440000c049000,[]⟩,
⟨0x30004700000400c000b1c0000462000099800080004c00006032000,[]⟩,
⟨0x1eea8032e50000000000000000654040bcc66d0c00000000000000000,[]⟩,
⟨0x53210470d8000000000000000447280f099a4c000000000000000000,[]⟩,
⟨0x1af800ffe0000000000000000007e20000ffc00000000000000000000,[]⟩,
⟨0x28000a01250380000013e0e00800107000008b002c00040030020400,[]⟩]
def gs12 : List Group := [
⟨[12],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[13],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[14],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[15],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[17],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page12 : pairedWide dictionary gs12 rs12=true := by decide +kernel
def rs18 : List WideRow := [
⟨0x801a000053c000a03e0000008001870600000022c80000030180000,[]⟩,
⟨0x14e5e000007c000107c00000008001070000000043c00000039e00000,[]⟩,
⟨0x2801aa492d3f812a03f3e2e160000000000000000000000000000000,[]⟩,
⟨0x16e5e0f8127c386107c13e0e080000000000000000000000000000000,[]⟩,
⟨0x1cffff00007fc001fffe0000000000000000000000000000000000000,[]⟩,
⟨0x2680420000040121808482000025031220a000000080,[⟨619,[(1121, 1289)]⟩,⟨1101,[(1121, 1289)]⟩,⟨1129,[(1121, 1289)]⟩,⟨1353,[(1121, 1289)]⟩,⟨2123,[(1121, 1289)]⟩,⟨2137,[(1121, 1289)]⟩,⟨2249,[(1121, 1289)]⟩,⟨2923,[(1121, 1289)]⟩,⟨3161,[(1121, 1289)]⟩,⟨3673,[(1121, 1289)]⟩]⟩]
def gs18 : List Group := [
⟨[18],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22]⟩,
⟨[19],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22]⟩,
⟨[20],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22]⟩,
⟨[21],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22]⟩,
⟨[22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]⟩,
⟨[5, 6],[1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page18 : pairedWide dictionary gs18 rs18=true := by decide +kernel
def rs24 : List WideRow := [
⟨0x4002140021000480160450488000020432a254000000000,[⟨619,[(1100, 1289)]⟩,⟨1101,[(1100, 1289)]⟩,⟨1129,[(1100, 1289)]⟩,⟨1353,[(1100, 1289)]⟩,⟨2123,[(1100, 1289)]⟩,⟨2137,[(1100, 1289)]⟩,⟨2249,[(1100, 1289)]⟩,⟨2923,[(1100, 1289)]⟩,⟨3161,[(1100, 1289)]⟩,⟨3673,[(1100, 1289)]⟩]⟩,
⟨0x40007c04010004c0041c5800a000005403805e000000080,[⟨619,[(1100, 1121)]⟩,⟨1101,[(1100, 1121)]⟩,⟨1129,[(1100, 1121)]⟩,⟨1353,[(1100, 1121)]⟩,⟨2123,[(1100, 1121)]⟩,⟨2137,[(1100, 1121)]⟩,⟨2249,[(1100, 1121)]⟩,⟨2923,[(1100, 1121)]⟩,⟨3161,[(1100, 1121)]⟩,⟨3673,[(1100, 1121)]⟩]⟩,
⟨0x80910e80020400120009820480012025001000a400000000,[⟨619,[(673, 1289)]⟩,⟨653,[(673, 1289)]⟩,⟨681,[(673, 1289)]⟩,⟨779,[(673, 1289)]⟩,⟨793,[(673, 1289)]⟩,⟨1705,[(673, 1289)]⟩,⟨1801,[(673, 1289)]⟩,⟨2697,[(673, 1289)]⟩,⟨2923,[(673, 1289)]⟩,⟨3673,[(673, 1289)]⟩]⟩,
⟨0x809128004004001601280280020120000302200400000080,[⟨597,[(673, 1121)]⟩,⟨611,[(673, 1121)]⟩,⟨619,[(673, 1121)]⟩,⟨737,[(673, 1121)]⟩,⟨849,[(673, 1121)]⟩,⟨867,[(673, 1121)]⟩,⟨1633,[(673, 1121)]⟩,⟨1649,[(673, 1121)]⟩,⟨2641,[(673, 1121)]⟩,⟨2659,[(673, 1121)]⟩,⟨2673,[(673, 1121)]⟩,⟨2923,[(673, 1121)]⟩,⟨3673,[(673, 1121)]⟩]⟩,
⟨0x9108000010004800080500080000000000000400000000,[⟨597,[(673, 1100)]⟩,⟨604,[(673, 1100)]⟩,⟨611,[(673, 1100)]⟩,⟨618,[(673, 1100)]⟩,⟨619,[(673, 1100)]⟩,⟨622,[(673, 1100)]⟩,⟨653,[(673, 1100)]⟩,⟨681,[(673, 1100)]⟩,⟨716,[(673, 1100)]⟩,⟨737,[(673, 1100)]⟩,⟨746,[(673, 1100)]⟩,⟨779,[(673, 1100)]⟩,⟨793,[(673, 1100)]⟩,⟨842,[(673, 1100)]⟩,⟨849,[(673, 1100)]⟩,⟨867,[(673, 1100)]⟩,⟨1101,[(673, 1100)]⟩,⟨1129,[(673, 1100)]⟩,⟨1353,[(673, 1100)]⟩,⟨1612,[(673, 1100)]⟩,⟨1633,[(673, 1100)]⟩,⟨1649,[(673, 1100)]⟩,⟨1705,[(673, 1100)]⟩,⟨1758,[(673, 1100)]⟩,⟨1801,[(673, 1100)]⟩,⟨2123,[(673, 1100)]⟩,⟨2137,[(673, 1100)]⟩,⟨2249,[(673, 1100)]⟩,⟨2634,[(673, 1100)]⟩,⟨2641,[(673, 1100)]⟩,⟨2652,[(673, 1100)]⟩,⟨2659,[(673, 1100)]⟩,⟨2673,[(673, 1100)]⟩,⟨2697,[(673, 1100)]⟩,⟨2923,[(673, 1100)]⟩,⟨2926,[(673, 1100)]⟩,⟨3161,[(673, 1100)]⟩,⟨3673,[(673, 1100)]⟩]⟩,
⟨0x80000000842051400204001202c04204800120205028854800000000,[⟨619,[(652, 1289)]⟩,⟨653,[(652, 1289)]⟩,⟨681,[(652, 1289)]⟩,⟨779,[(652, 1289)]⟩,⟨793,[(652, 1289)]⟩,⟨1705,[(652, 1289)]⟩,⟨1801,[(652, 1289)]⟩,⟨2697,[(652, 1289)]⟩,⟨2923,[(652, 1289)]⟩,⟨3673,[(652, 1289)]⟩]⟩]
def gs24 : List Group := [
⟨[5, 7],[1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[6, 7],[1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 8],[1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[6, 8],[1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[7, 8],[1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 9],[1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page24 : pairedWide dictionary gs24 rs24=true := by decide +kernel
def rs30 : List WideRow := [
⟨0x80000000002050004000000402800080020000001000800800000080,[⟨597,[(652, 1121)]⟩,⟨604,[(652, 1121)]⟩,⟨611,[(652, 1121)]⟩,⟨618,[(652, 1121)]⟩,⟨619,[(652, 1121)]⟩,⟨622,[(652, 1121)]⟩,⟨653,[(652, 1121)]⟩,⟨681,[(652, 1121)]⟩,⟨716,[(652, 1121)]⟩,⟨737,[(652, 1121)]⟩,⟨746,[(652, 1121)]⟩,⟨779,[(652, 1121)]⟩,⟨793,[(652, 1121)]⟩,⟨842,[(652, 1121)]⟩,⟨849,[(652, 1121)]⟩,⟨867,[(652, 1121)]⟩,⟨1101,[(652, 1121)]⟩,⟨1129,[(652, 1121)]⟩,⟨1353,[(652, 1121)]⟩,⟨1612,[(652, 1121)]⟩,⟨1633,[(652, 1121)]⟩,⟨1649,[(652, 1121)]⟩,⟨1705,[(652, 1121)]⟩,⟨1758,[(652, 1121)]⟩,⟨1801,[(652, 1121)]⟩,⟨2123,[(652, 1121)]⟩,⟨2137,[(652, 1121)]⟩,⟨2249,[(652, 1121)]⟩,⟨2634,[(652, 1121)]⟩,⟨2641,[(652, 1121)]⟩,⟨2652,[(652, 1121)]⟩,⟨2659,[(652, 1121)]⟩,⟨2673,[(652, 1121)]⟩,⟨2697,[(652, 1121)]⟩,⟨2923,[(652, 1121)]⟩,⟨2926,[(652, 1121)]⟩,⟨3161,[(652, 1121)]⟩,⟨3673,[(652, 1121)]⟩]⟩,
⟨0x80000000802070000014005a03a00700080120001302a00800000000,[⟨604,[(652, 1100)]⟩,⟨618,[(652, 1100)]⟩,⟨619,[(652, 1100)]⟩,⟨622,[(652, 1100)]⟩,⟨716,[(652, 1100)]⟩,⟨746,[(652, 1100)]⟩,⟨842,[(652, 1100)]⟩,⟨1612,[(652, 1100)]⟩,⟨1758,[(652, 1100)]⟩,⟨2634,[(652, 1100)]⟩,⟨2652,[(652, 1100)]⟩,⟨2923,[(652, 1100)]⟩,⟨2926,[(652, 1100)]⟩,⟨3673,[(652, 1100)]⟩]⟩,
⟨0x8000000004b15fc00000000002c9c00000000005503885ec00000000,[⟨619,[(652, 673)]⟩,⟨653,[(652, 673)]⟩,⟨681,[(652, 673)]⟩,⟨779,[(652, 673)]⟩,⟨793,[(652, 673)]⟩,⟨1705,[(652, 673)]⟩,⟨1801,[(652, 673)]⟩,⟨2697,[(652, 673)]⟩,⟨2923,[(652, 673)]⟩,⟨3673,[(652, 673)]⟩]⟩,
⟨0x200000200000008000004800000228000000000000000,[⟨597,[(596, 1289)]⟩,⟨604,[(596, 1289)]⟩,⟨611,[(596, 1289)]⟩,⟨618,[(596, 1289)]⟩,⟨619,[(596, 1289)]⟩,⟨622,[(596, 1289)]⟩,⟨653,[(596, 1289)]⟩,⟨681,[(596, 1289)]⟩,⟨716,[(596, 1289)]⟩,⟨737,[(596, 1289)]⟩,⟨746,[(596, 1289)]⟩,⟨779,[(596, 1289)]⟩,⟨793,[(596, 1289)]⟩,⟨842,[(596, 1289)]⟩,⟨849,[(596, 1289)]⟩,⟨867,[(596, 1289)]⟩,⟨1101,[(596, 1289)]⟩,⟨1129,[(596, 1289)]⟩,⟨1353,[(596, 1289)]⟩,⟨1612,[(596, 1289)]⟩,⟨1633,[(596, 1289)]⟩,⟨1649,[(596, 1289)]⟩,⟨1705,[(596, 1289)]⟩,⟨1758,[(596, 1289)]⟩,⟨1801,[(596, 1289)]⟩,⟨2123,[(596, 1289)]⟩,⟨2137,[(596, 1289)]⟩,⟨2249,[(596, 1289)]⟩,⟨2634,[(596, 1289)]⟩,⟨2641,[(596, 1289)]⟩,⟨2652,[(596, 1289)]⟩,⟨2659,[(596, 1289)]⟩,⟨2673,[(596, 1289)]⟩,⟨2697,[(596, 1289)]⟩,⟨2923,[(596, 1289)]⟩,⟨2926,[(596, 1289)]⟩,⟨3161,[(596, 1289)]⟩,⟨3673,[(596, 1289)]⟩]⟩,
⟨0x84020140400400160840428002012002c028054000000080,[⟨597,[(596, 1121)]⟩,⟨611,[(596, 1121)]⟩,⟨619,[(596, 1121)]⟩,⟨737,[(596, 1121)]⟩,⟨849,[(596, 1121)]⟩,⟨867,[(596, 1121)]⟩,⟨1633,[(596, 1121)]⟩,⟨1649,[(596, 1121)]⟩,⟨2641,[(596, 1121)]⟩,⟨2659,[(596, 1121)]⟩,⟨2673,[(596, 1121)]⟩,⟨2923,[(596, 1121)]⟩,⟨3673,[(596, 1121)]⟩]⟩,
⟨0x800206800014005a0801870008012007801000a000000000,[⟨604,[(596, 1100)]⟩,⟨618,[(596, 1100)]⟩,⟨619,[(596, 1100)]⟩,⟨622,[(596, 1100)]⟩,⟨716,[(596, 1100)]⟩,⟨746,[(596, 1100)]⟩,⟨842,[(596, 1100)]⟩,⟨1612,[(596, 1100)]⟩,⟨1758,[(596, 1100)]⟩,⟨2634,[(596, 1100)]⟩,⟨2652,[(596, 1100)]⟩,⟨2923,[(596, 1100)]⟩,⟨2926,[(596, 1100)]⟩,⟨3673,[(596, 1100)]⟩]⟩]
def gs30 : List Group := [
⟨[6, 9],[1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[7, 9],[1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[8, 9],[1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 10],[1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[6, 10],[1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[7, 10],[1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page30 : pairedWide dictionary gs30 rs30=true := by decide +kernel
def rs36 : List WideRow := [
⟨0x4932940000000000968400000000002c32a254400000000,[⟨597,[(596, 673)]⟩,⟨611,[(596, 673)]⟩,⟨619,[(596, 673)]⟩,⟨737,[(596, 673)]⟩,⟨849,[(596, 673)]⟩,⟨867,[(596, 673)]⟩,⟨1633,[(596, 673)]⟩,⟨1649,[(596, 673)]⟩,⟨2641,[(596, 673)]⟩,⟨2659,[(596, 673)]⟩,⟨2673,[(596, 673)]⟩,⟨2923,[(596, 673)]⟩,⟨3673,[(596, 673)]⟩]⟩,
⟨0x8000000000227680000000000ba18000000000079312a0a800000000,[⟨604,[(596, 652)]⟩,⟨618,[(596, 652)]⟩,⟨619,[(596, 652)]⟩,⟨622,[(596, 652)]⟩,⟨716,[(596, 652)]⟩,⟨746,[(596, 652)]⟩,⟨842,[(596, 652)]⟩,⟨1612,[(596, 652)]⟩,⟨1758,[(596, 652)]⟩,⟨2634,[(596, 652)]⟩,⟨2652,[(596, 652)]⟩,⟨2923,[(596, 652)]⟩,⟨2926,[(596, 652)]⟩,⟨3673,[(596, 652)]⟩]⟩,
⟨0x4020000040002000000c040045240201000360280006600001000300,[⟨410,[(786, 1289)]⟩,⟨619,[(786, 1289)]⟩,⟨779,[(786, 1289)]⟩,⟨793,[(786, 1289)]⟩,⟨1274,[(786, 1289)]⟩,⟨1291,[(786, 1289)]⟩,⟨1299,[(786, 1289)]⟩,⟨1305,[(786, 1289)]⟩,⟨1306,[(786, 1289)]⟩,⟨1758,[(786, 1289)]⟩,⟨2067,[(786, 1289)]⟩,⟨2123,[(786, 1289)]⟩,⟨2131,[(786, 1289)]⟩,⟨2137,[(786, 1289)]⟩,⟨2195,[(786, 1289)]⟩,⟨2202,[(786, 1289)]⟩,⟨2231,[(786, 1289)]⟩,⟨2238,[(786, 1289)]⟩,⟨2333,[(786, 1289)]⟩,⟨2455,[(786, 1289)]⟩,⟨2714,[(786, 1289)]⟩,⟨2923,[(786, 1289)]⟩,⟨3098,[(786, 1289)]⟩,⟨3161,[(786, 1289)]⟩,⟨3219,[(786, 1289)]⟩,⟨3507,[(786, 1289)]⟩,⟨3673,[(786, 1289)]⟩]⟩,
⟨0x1b080000c80004481000216100015828000252009000440200c001080,[⟨163,[(674, 1121)]⟩,⟨226,[(674, 1121)]⟩,⟨611,[(674, 1121)]⟩,⟨619,[(674, 1121)]⟩,⟨737,[(674, 1121)]⟩,⟨746,[(674, 1121)]⟩,⟨867,[(674, 1121)]⟩,⟨1187,[(674, 1121)]⟩,⟨1249,[(674, 1121)]⟩,⟨1250,[(674, 1121)]⟩,⟨1274,[(674, 1121)]⟩,⟨1758,[(674, 1121)]⟩,⟨2123,[(674, 1121)]⟩,⟨2131,[(674, 1121)]⟩,⟨2179,[(674, 1121)]⟩,⟨2195,[(674, 1121)]⟩,⟨2231,[(674, 1121)]⟩,⟨2249,[(674, 1121)]⟩,⟨2258,[(674, 1121)]⟩,⟨2403,[(674, 1121)]⟩,⟨2455,[(674, 1121)]⟩,⟨2659,[(674, 1121)]⟩,⟨2923,[(674, 1121)]⟩,⟨3203,[(674, 1121)]⟩,⟨3219,[(674, 1121)]⟩,⟨3235,[(674, 1121)]⟩,⟨3239,[(674, 1121)]⟩,⟨3507,[(674, 1121)]⟩,⟨3554,[(674, 1121)]⟩,⟨3558,[(674, 1121)]⟩]⟩,
⟨0x1eca0030e50000001000003045410000b046640000020000009049300,[⟨410,[(674, 786)]⟩,⟨662,[(674, 786)]⟩,⟨690,[(674, 786)]⟩,⟨914,[(674, 786)]⟩,⟨1274,[(674, 786)]⟩,⟨1686,[(674, 786)]⟩,⟨1758,[(674, 786)]⟩,⟨2194,[(674, 786)]⟩,⟨2195,[(674, 786)]⟩,⟨2202,[(674, 786)]⟩,⟨2231,[(674, 786)]⟩,⟨2238,[(674, 786)]⟩,⟨2258,[(674, 786)]⟩,⟨2455,[(674, 786)]⟩,⟨2714,[(674, 786)]⟩,⟨3219,[(674, 786)]⟩,⟨3507,[(674, 786)]⟩]⟩,
⟨0x30004700600004c00010c4200066700008920084004470002030000,[⟨156,[(660, 1100)]⟩,⟨410,[(660, 1100)]⟩,⟨604,[(660, 1100)]⟩,⟨668,[(660, 1100)]⟩,⟨716,[(660, 1100)]⟩,⟨746,[(660, 1100)]⟩,⟨1180,[(660, 1100)]⟩,⟨1236,[(660, 1100)]⟩,⟨1274,[(660, 1100)]⟩,⟨1758,[(660, 1100)]⟩,⟨2136,[(660, 1100)]⟩,⟨2137,[(660, 1100)]⟩,⟨2202,[(660, 1100)]⟩,⟨2238,[(660, 1100)]⟩,⟨2249,[(660, 1100)]⟩,⟨2258,[(660, 1100)]⟩,⟨2284,[(660, 1100)]⟩,⟨2652,[(660, 1100)]⟩,⟨2714,[(660, 1100)]⟩,⟨3161,[(660, 1100)]⟩,⟨3673,[(660, 1100)]⟩]⟩]
def gs36 : List Group := [
⟨[8, 10],[1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[9, 10],[1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 11],[1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[6, 12],[1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[11, 12],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[7, 13],[1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page36 : pairedWide dictionary gs36 rs36=true := by decide +kernel
def rs42 : List WideRow := [
⟨0x4120045050000004000000045402200b019a40000000800003032300,[⟨410,[(660, 786)]⟩,⟨662,[(660, 786)]⟩,⟨690,[(660, 786)]⟩,⟨914,[(660, 786)]⟩,⟨1274,[(660, 786)]⟩,⟨1686,[(660, 786)]⟩,⟨1758,[(660, 786)]⟩,⟨2194,[(660, 786)]⟩,⟨2195,[(660, 786)]⟩,⟨2202,[(660, 786)]⟩,⟨2231,[(660, 786)]⟩,⟨2238,[(660, 786)]⟩,⟨2258,[(660, 786)]⟩,⟨2455,[(660, 786)]⟩,⟨2714,[(660, 786)]⟩,⟨3219,[(660, 786)]⟩,⟨3507,[(660, 786)]⟩]⟩,
⟨0x1ad80075e00000005000003000012200005fc0000002080000a07b000,[⟨410,[(660, 674)]⟩,⟨662,[(660, 674)]⟩,⟨690,[(660, 674)]⟩,⟨914,[(660, 674)]⟩,⟨1274,[(660, 674)]⟩,⟨1686,[(660, 674)]⟩,⟨1758,[(660, 674)]⟩,⟨2194,[(660, 674)]⟩,⟨2195,[(660, 674)]⟩,⟨2202,[(660, 674)]⟩,⟨2231,[(660, 674)]⟩,⟨2238,[(660, 674)]⟩,⟨2258,[(660, 674)]⟩,⟨2455,[(660, 674)]⟩,⟨2714,[(660, 674)]⟩,⟨3219,[(660, 674)]⟩,⟨3507,[(660, 674)]⟩]⟩,
⟨0xca0000c50112c8000000000000004094c26d0410212202400000000,[⟨611,[(673, 1122)]⟩,⟨619,[(673, 1122)]⟩,⟨779,[(673, 1122)]⟩,⟨867,[(673, 1122)]⟩,⟨1059,[(673, 1122)]⟩,⟨1187,[(673, 1122)]⟩,⟨1291,[(673, 1122)]⟩,⟨1299,[(673, 1122)]⟩,⟨1633,[(673, 1122)]⟩,⟨1649,[(673, 1122)]⟩,⟨1686,[(673, 1122)]⟩,⟨1697,[(673, 1122)]⟩,⟨1698,[(673, 1122)]⟩,⟨1705,[(673, 1122)]⟩,⟨1758,[(673, 1122)]⟩,⟨1801,[(673, 1122)]⟩,⟨1802,[(673, 1122)]⟩,⟨1810,[(673, 1122)]⟩,⟨2659,[(673, 1122)]⟩,⟨2851,[(673, 1122)]⟩,⟨2923,[(673, 1122)]⟩,⟨3203,[(673, 1122)]⟩,⟨3219,[(673, 1122)]⟩,⟨3235,[(673, 1122)]⟩,⟨3239,[(673, 1122)]⟩,⟨3363,[(673, 1122)]⟩,⟨3507,[(673, 1122)]⟩,⟨3673,[(673, 1122)]⟩,⟨3750,[(673, 1122)]⟩,⟨3890,[(673, 1122)]⟩,⟨3978,[(673, 1122)]⟩,⟨4002,[(673, 1122)]⟩]⟩,
⟨0x1ac88030e00004008000b1c0452100400c46490c80004400005000300,[⟨1110,[(786, 1122)]⟩,⟨1138,[(786, 1122)]⟩,⟨1274,[(786, 1122)]⟩,⟨1298,[(786, 1122)]⟩,⟨1299,[(786, 1122)]⟩,⟨1306,[(786, 1122)]⟩,⟨1686,[(786, 1122)]⟩,⟨1758,[(786, 1122)]⟩,⟨1810,[(786, 1122)]⟩,⟨3098,[(786, 1122)]⟩,⟨3154,[(786, 1122)]⟩,⟨3219,[(786, 1122)]⟩,⟨3410,[(786, 1122)]⟩,⟨3507,[(786, 1122)]⟩,⟨3890,[(786, 1122)]⟩]⟩,
⟨0x4028000050004009000b1f000600040bc002d0c8002440000c049000,[⟨1166,[(674, 1122)]⟩,⟨1186,[(674, 1122)]⟩,⟨1187,[(674, 1122)]⟩,⟨1250,[(674, 1122)]⟩,⟨1274,[(674, 1122)]⟩,⟨1686,[(674, 1122)]⟩,⟨1698,[(674, 1122)]⟩,⟨1758,[(674, 1122)]⟩,⟨3203,[(674, 1122)]⟩,⟨3210,[(674, 1122)]⟩,⟨3214,[(674, 1122)]⟩,⟨3219,[(674, 1122)]⟩,⟨3235,[(674, 1122)]⟩,⟨3239,[(674, 1122)]⟩,⟨3466,[(674, 1122)]⟩,⟨3507,[(674, 1122)]⟩,⟨3554,[(674, 1122)]⟩,⟨3558,[(674, 1122)]⟩,⟨3750,[(674, 1122)]⟩,⟨3978,[(674, 1122)]⟩,⟨4002,[(674, 1122)]⟩]⟩,
⟨0x80000000000040000000002000400c00090c00000800002032000,[⟨410,[(660, 1122)]⟩,⟨662,[(660, 1122)]⟩,⟨690,[(660, 1122)]⟩,⟨914,[(660, 1122)]⟩,⟨1110,[(660, 1122)]⟩,⟨1138,[(660, 1122)]⟩,⟨1166,[(660, 1122)]⟩,⟨1172,[(660, 1122)]⟩,⟨1180,[(660, 1122)]⟩,⟨1186,[(660, 1122)]⟩,⟨1187,[(660, 1122)]⟩,⟨1201,[(660, 1122)]⟩,⟨1236,[(660, 1122)]⟩,⟨1250,[(660, 1122)]⟩,⟨1274,[(660, 1122)]⟩,⟨1298,[(660, 1122)]⟩,⟨1299,[(660, 1122)]⟩,⟨1306,[(660, 1122)]⟩,⟨1425,[(660, 1122)]⟩,⟨1684,[(660, 1122)]⟩,⟨1686,[(660, 1122)]⟩,⟨1698,[(660, 1122)]⟩,⟨1758,[(660, 1122)]⟩,⟨1810,[(660, 1122)]⟩,⟨2194,[(660, 1122)]⟩,⟨2195,[(660, 1122)]⟩,⟨2202,[(660, 1122)]⟩,⟨2231,[(660, 1122)]⟩,⟨2238,[(660, 1122)]⟩,⟨2258,[(660, 1122)]⟩,⟨2455,[(660, 1122)]⟩,⟨2714,[(660, 1122)]⟩,⟨3098,[(660, 1122)]⟩,⟨3154,[(660, 1122)]⟩,⟨3203,[(660, 1122)]⟩,⟨3210,[(660, 1122)]⟩,⟨3214,[(660, 1122)]⟩,⟨3217,[(660, 1122)]⟩,⟨3219,[(660, 1122)]⟩,⟨3221,[(660, 1122)]⟩,⟨3235,[(660, 1122)]⟩,⟨3239,[(660, 1122)]⟩,⟨3249,[(660, 1122)]⟩,⟨3410,[(660, 1122)]⟩,⟨3466,[(660, 1122)]⟩,⟨3473,[(660, 1122)]⟩,⟨3507,[(660, 1122)]⟩,⟨3554,[(660, 1122)]⟩,⟨3558,[(660, 1122)]⟩,⟨3750,[(660, 1122)]⟩,⟨3890,[(660, 1122)]⟩,⟨3978,[(660, 1122)]⟩,⟨4002,[(660, 1122)]⟩]⟩]
def gs42 : List Group := [
⟨[11, 13],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[12, 13],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[8, 14],[1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[11, 14],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[12, 14],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[13, 14],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page42 : pairedWide dictionary gs42 rs42=true := by decide +kernel
def rs48 : List WideRow := [
⟨0x32004704e0030400000000000002803018a4c00512a270000000000,[⟨540,[(652, 1108)]⟩,⟨604,[(652, 1108)]⟩,⟨668,[(652, 1108)]⟩,⟨793,[(652, 1108)]⟩,⟨1180,[(652, 1108)]⟩,⟨1274,[(652, 1108)]⟩,⟨1305,[(652, 1108)]⟩,⟨1306,[(652, 1108)]⟩,⟨1612,[(652, 1108)]⟩,⟨1649,[(652, 1108)]⟩,⟨1684,[(652, 1108)]⟩,⟨1686,[(652, 1108)]⟩,⟨1705,[(652, 1108)]⟩,⟨1758,[(652, 1108)]⟩,⟨1800,[(652, 1108)]⟩,⟨1801,[(652, 1108)]⟩,⟨1802,[(652, 1108)]⟩,⟨1810,[(652, 1108)]⟩,⟨2652,[(652, 1108)]⟩,⟨2714,[(652, 1108)]⟩,⟨2844,[(652, 1108)]⟩,⟨3098,[(652, 1108)]⟩,⟨3161,[(652, 1108)]⟩,⟨3356,[(652, 1108)]⟩,⟨3673,[(652, 1108)]⟩,⟨3890,[(652, 1108)]⟩,⟨3978,[(652, 1108)]⟩]⟩,
⟨0x1101045088004008000b1c045003280401980c080004400005000300,[⟨1110,[(786, 1108)]⟩,⟨1138,[(786, 1108)]⟩,⟨1274,[(786, 1108)]⟩,⟨1298,[(786, 1108)]⟩,⟨1299,[(786, 1108)]⟩,⟨1306,[(786, 1108)]⟩,⟨1686,[(786, 1108)]⟩,⟨1758,[(786, 1108)]⟩,⟨1810,[(786, 1108)]⟩,⟨3098,[(786, 1108)]⟩,⟨3154,[(786, 1108)]⟩,⟨3219,[(786, 1108)]⟩,⟨3410,[(786, 1108)]⟩,⟨3507,[(786, 1108)]⟩,⟨3890,[(786, 1108)]⟩]⟩,
⟨0x1001000088000001000003000001080400000c000020000008049000,[⟨410,[(674, 1108)]⟩,⟨662,[(674, 1108)]⟩,⟨690,[(674, 1108)]⟩,⟨914,[(674, 1108)]⟩,⟨1110,[(674, 1108)]⟩,⟨1138,[(674, 1108)]⟩,⟨1166,[(674, 1108)]⟩,⟨1172,[(674, 1108)]⟩,⟨1180,[(674, 1108)]⟩,⟨1186,[(674, 1108)]⟩,⟨1187,[(674, 1108)]⟩,⟨1201,[(674, 1108)]⟩,⟨1236,[(674, 1108)]⟩,⟨1250,[(674, 1108)]⟩,⟨1274,[(674, 1108)]⟩,⟨1298,[(674, 1108)]⟩,⟨1299,[(674, 1108)]⟩,⟨1306,[(674, 1108)]⟩,⟨1425,[(674, 1108)]⟩,⟨1684,[(674, 1108)]⟩,⟨1686,[(674, 1108)]⟩,⟨1698,[(674, 1108)]⟩,⟨1758,[(674, 1108)]⟩,⟨1810,[(674, 1108)]⟩,⟨2194,[(674, 1108)]⟩,⟨2195,[(674, 1108)]⟩,⟨2202,[(674, 1108)]⟩,⟨2231,[(674, 1108)]⟩,⟨2238,[(674, 1108)]⟩,⟨2258,[(674, 1108)]⟩,⟨2455,[(674, 1108)]⟩,⟨2714,[(674, 1108)]⟩,⟨3098,[(674, 1108)]⟩,⟨3154,[(674, 1108)]⟩,⟨3203,[(674, 1108)]⟩,⟨3210,[(674, 1108)]⟩,⟨3214,[(674, 1108)]⟩,⟨3217,[(674, 1108)]⟩,⟨3219,[(674, 1108)]⟩,⟨3221,[(674, 1108)]⟩,⟨3235,[(674, 1108)]⟩,⟨3239,[(674, 1108)]⟩,⟨3249,[(674, 1108)]⟩,⟨3410,[(674, 1108)]⟩,⟨3466,[(674, 1108)]⟩,⟨3473,[(674, 1108)]⟩,⟨3507,[(674, 1108)]⟩,⟨3554,[(674, 1108)]⟩,⟨3558,[(674, 1108)]⟩,⟨3750,[(674, 1108)]⟩,⟨3890,[(674, 1108)]⟩,⟨3978,[(674, 1108)]⟩,⟨4002,[(674, 1108)]⟩]⟩,
⟨0x50210000d800400c000b1c000401080f00024c080004c00006032000,[⟨1172,[(660, 1108)]⟩,⟨1180,[(660, 1108)]⟩,⟨1201,[(660, 1108)]⟩,⟨1236,[(660, 1108)]⟩,⟨1274,[(660, 1108)]⟩,⟨1425,[(660, 1108)]⟩,⟨1684,[(660, 1108)]⟩,⟨1686,[(660, 1108)]⟩,⟨1758,[(660, 1108)]⟩,⟨3217,[(660, 1108)]⟩,⟨3219,[(660, 1108)]⟩,⟨3221,[(660, 1108)]⟩,⟨3249,[(660, 1108)]⟩,⟨3473,[(660, 1108)]⟩,⟨3507,[(660, 1108)]⟩]⟩,
⟨0x1bd89075e880000000000000002132c04c5fc9cc00000000000000000,[⟨1110,[(1108, 1122)]⟩,⟨1138,[(1108, 1122)]⟩,⟨1274,[(1108, 1122)]⟩,⟨1298,[(1108, 1122)]⟩,⟨1299,[(1108, 1122)]⟩,⟨1306,[(1108, 1122)]⟩,⟨1686,[(1108, 1122)]⟩,⟨1758,[(1108, 1122)]⟩,⟨1810,[(1108, 1122)]⟩,⟨3098,[(1108, 1122)]⟩,⟨3154,[(1108, 1122)]⟩,⟨3219,[(1108, 1122)]⟩,⟨3410,[(1108, 1122)]⟩,⟨3507,[(1108, 1122)]⟩,⟨3890,[(1108, 1122)]⟩]⟩,
⟨0x38007fe060007c0000000000000200000fc0007c00007e000000000,[⟨716,[(596, 1164)]⟩,⟨737,[(596, 1164)]⟩,⟨746,[(596, 1164)]⟩,⟨1236,[(596, 1164)]⟩,⟨1249,[(596, 1164)]⟩,⟨1250,[(596, 1164)]⟩,⟨1274,[(596, 1164)]⟩,⟨1612,[(596, 1164)]⟩,⟨1633,[(596, 1164)]⟩,⟨1649,[(596, 1164)]⟩,⟨1684,[(596, 1164)]⟩,⟨1686,[(596, 1164)]⟩,⟨1697,[(596, 1164)]⟩,⟨1698,[(596, 1164)]⟩,⟨1705,[(596, 1164)]⟩,⟨1758,[(596, 1164)]⟩,⟨1892,[(596, 1164)]⟩,⟨2788,[(596, 1164)]⟩,⟨3300,[(596, 1164)]⟩,⟨3554,[(596, 1164)]⟩,⟨3558,[(596, 1164)]⟩,⟨3673,[(596, 1164)]⟩,⟨3750,[(596, 1164)]⟩,⟨3978,[(596, 1164)]⟩,⟨4002,[(596, 1164)]⟩]⟩]
def gs48 : List Group := [
⟨[9, 15],[1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[11, 15],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[12, 15],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[13, 15],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[14, 15],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[10, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page48 : pairedWide dictionary gs48 rs48=true := by decide +kernel
def rs54 : List WideRow := [
⟨0x880000000000000000450280000020000000000000001000300,[⟨410,[(786, 1164)]⟩,⟨662,[(786, 1164)]⟩,⟨690,[(786, 1164)]⟩,⟨914,[(786, 1164)]⟩,⟨1110,[(786, 1164)]⟩,⟨1138,[(786, 1164)]⟩,⟨1166,[(786, 1164)]⟩,⟨1172,[(786, 1164)]⟩,⟨1180,[(786, 1164)]⟩,⟨1186,[(786, 1164)]⟩,⟨1187,[(786, 1164)]⟩,⟨1201,[(786, 1164)]⟩,⟨1236,[(786, 1164)]⟩,⟨1250,[(786, 1164)]⟩,⟨1274,[(786, 1164)]⟩,⟨1298,[(786, 1164)]⟩,⟨1299,[(786, 1164)]⟩,⟨1306,[(786, 1164)]⟩,⟨1425,[(786, 1164)]⟩,⟨1684,[(786, 1164)]⟩,⟨1686,[(786, 1164)]⟩,⟨1698,[(786, 1164)]⟩,⟨1758,[(786, 1164)]⟩,⟨1810,[(786, 1164)]⟩,⟨2194,[(786, 1164)]⟩,⟨2195,[(786, 1164)]⟩,⟨2202,[(786, 1164)]⟩,⟨2231,[(786, 1164)]⟩,⟨2238,[(786, 1164)]⟩,⟨2258,[(786, 1164)]⟩,⟨2455,[(786, 1164)]⟩,⟨2714,[(786, 1164)]⟩,⟨3098,[(786, 1164)]⟩,⟨3154,[(786, 1164)]⟩,⟨3203,[(786, 1164)]⟩,⟨3210,[(786, 1164)]⟩,⟨3214,[(786, 1164)]⟩,⟨3217,[(786, 1164)]⟩,⟨3219,[(786, 1164)]⟩,⟨3221,[(786, 1164)]⟩,⟨3235,[(786, 1164)]⟩,⟨3239,[(786, 1164)]⟩,⟨3249,[(786, 1164)]⟩,⟨3410,[(786, 1164)]⟩,⟨3466,[(786, 1164)]⟩,⟨3473,[(786, 1164)]⟩,⟨3507,[(786, 1164)]⟩,⟨3554,[(786, 1164)]⟩,⟨3558,[(786, 1164)]⟩,⟨3750,[(786, 1164)]⟩,⟨3890,[(786, 1164)]⟩,⟨3978,[(786, 1164)]⟩,⟨4002,[(786, 1164)]⟩]⟩,
⟨0x1000cd000004009000b1f00002a200003980008002440000c049000,[⟨1166,[(674, 1164)]⟩,⟨1186,[(674, 1164)]⟩,⟨1187,[(674, 1164)]⟩,⟨1250,[(674, 1164)]⟩,⟨1274,[(674, 1164)]⟩,⟨1686,[(674, 1164)]⟩,⟨1698,[(674, 1164)]⟩,⟨1758,[(674, 1164)]⟩,⟨3203,[(674, 1164)]⟩,⟨3210,[(674, 1164)]⟩,⟨3214,[(674, 1164)]⟩,⟨3219,[(674, 1164)]⟩,⟨3235,[(674, 1164)]⟩,⟨3239,[(674, 1164)]⟩,⟨3466,[(674, 1164)]⟩,⟨3507,[(674, 1164)]⟩,⟨3554,[(674, 1164)]⟩,⟨3558,[(674, 1164)]⟩,⟨3750,[(674, 1164)]⟩,⟨3978,[(674, 1164)]⟩,⟨4002,[(674, 1164)]⟩]⟩,
⟨0x1ac800b8e0000400c000b1c0000380000066400080004c00006032000,[⟨1172,[(660, 1164)]⟩,⟨1180,[(660, 1164)]⟩,⟨1201,[(660, 1164)]⟩,⟨1236,[(660, 1164)]⟩,⟨1274,[(660, 1164)]⟩,⟨1425,[(660, 1164)]⟩,⟨1684,[(660, 1164)]⟩,⟨1686,[(660, 1164)]⟩,⟨1758,[(660, 1164)]⟩,⟨3217,[(660, 1164)]⟩,⟨3219,[(660, 1164)]⟩,⟨3221,[(660, 1164)]⟩,⟨3249,[(660, 1164)]⟩,⟨3473,[(660, 1164)]⟩,⟨3507,[(660, 1164)]⟩]⟩,
⟨0x41280cd05000000000000000062a240bc39ad0c00000000000000000,[⟨1166,[(1122, 1164)]⟩,⟨1186,[(1122, 1164)]⟩,⟨1187,[(1122, 1164)]⟩,⟨1250,[(1122, 1164)]⟩,⟨1274,[(1122, 1164)]⟩,⟨1686,[(1122, 1164)]⟩,⟨1698,[(1122, 1164)]⟩,⟨1758,[(1122, 1164)]⟩,⟨3203,[(1122, 1164)]⟩,⟨3210,[(1122, 1164)]⟩,⟨3214,[(1122, 1164)]⟩,⟨3219,[(1122, 1164)]⟩,⟨3235,[(1122, 1164)]⟩,⟨3239,[(1122, 1164)]⟩,⟨3466,[(1122, 1164)]⟩,⟨3507,[(1122, 1164)]⟩,⟨3554,[(1122, 1164)]⟩,⟨3558,[(1122, 1164)]⟩,⟨3750,[(1122, 1164)]⟩,⟨3978,[(1122, 1164)]⟩,⟨4002,[(1122, 1164)]⟩]⟩,
⟨0x1fca10b8ed8000000000000000439080f06664c000000000000000000,[⟨1172,[(1108, 1164)]⟩,⟨1180,[(1108, 1164)]⟩,⟨1201,[(1108, 1164)]⟩,⟨1236,[(1108, 1164)]⟩,⟨1274,[(1108, 1164)]⟩,⟨1425,[(1108, 1164)]⟩,⟨1684,[(1108, 1164)]⟩,⟨1686,[(1108, 1164)]⟩,⟨1758,[(1108, 1164)]⟩,⟨3217,[(1108, 1164)]⟩,⟨3219,[(1108, 1164)]⟩,⟨3221,[(1108, 1164)]⟩,⟨3249,[(1108, 1164)]⟩,⟨3473,[(1108, 1164)]⟩,⟨3507,[(1108, 1164)]⟩]⟩,
⟨0x380008018102a000000420b209001214800089002f00000000020400,[⟨421,[(676, 1289)]⟩,⟨428,[(676, 1289)]⟩,⟨619,[(676, 1289)]⟩,⟨622,[(676, 1289)]⟩,⟨653,[(676, 1289)]⟩,⟨681,[(676, 1289)]⟩,⟨1037,[(676, 1289)]⟩,⟨1068,[(676, 1289)]⟩,⟨1101,[(676, 1289)]⟩,⟨1129,[(676, 1289)]⟩,⟨1317,[(676, 1289)]⟩,⟨1324,[(676, 1289)]⟩,⟨1705,[(676, 1289)]⟩,⟨2158,[(676, 1289)]⟩,⟨2213,[(676, 1289)]⟩,⟨2220,[(676, 1289)]⟩,⟨2231,[(676, 1289)]⟩,⟨2238,[(676, 1289)]⟩,⟨2284,[(676, 1289)]⟩,⟨2333,[(676, 1289)]⟩,⟨2725,[(676, 1289)]⟩,⟨2923,[(676, 1289)]⟩,⟨2926,[(676, 1289)]⟩,⟨3116,[(676, 1289)]⟩,⟨3239,[(676, 1289)]⟩]⟩]
def gs54 : List Group := [
⟨[11, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[12, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[13, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[14, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[15, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 17],[1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page54 : pairedWide dictionary gs54 rs54=true := by decide +kernel
def rs60 : List WideRow := [
⟨0x2008217003c0000018fc041c00107b000003080400000034000000,[⟨86,[(676, 786)]⟩,⟨114,[(676, 786)]⟩,⟨116,[(676, 786)]⟩,⟨180,[(676, 786)]⟩,⟨306,[(676, 786)]⟩,⟨622,[(676, 786)]⟩,⟨662,[(676, 786)]⟩,⟨690,[(676, 786)]⟩,⟨806,[(676, 786)]⟩,⟨820,[(676, 786)]⟩,⟨1076,[(676, 786)]⟩,⟨1110,[(676, 786)]⟩,⟨1126,[(676, 786)]⟩,⟨1138,[(676, 786)]⟩,⟨1274,[(676, 786)]⟩,⟨1686,[(676, 786)]⟩,⟨1758,[(676, 786)]⟩,⟨2070,[(676, 786)]⟩,⟨2150,[(676, 786)]⟩,⟨2158,[(676, 786)]⟩,⟨2164,[(676, 786)]⟩,⟨2231,[(676, 786)]⟩,⟨2238,[(676, 786)]⟩,⟨2455,[(676, 786)]⟩,⟨2868,[(676, 786)]⟩,⟨2926,[(676, 786)]⟩,⟨3239,[(676, 786)]⟩,⟨3507,[(676, 786)]⟩,⟨3558,[(676, 786)]⟩,⟨3750,[(676, 786)]⟩,⟨3890,[(676, 786)]⟩]⟩,
⟨0x10018000812c068200e4001600018050420100002c90028020080000,[⟨85,[(788, 1121)]⟩,⟨277,[(788, 1121)]⟩,⟨421,[(788, 1121)]⟩,⟨597,[(788, 1121)]⟩,⟨849,[(788, 1121)]⟩,⟨852,[(788, 1121)]⟩,⟨867,[(788, 1121)]⟩,⟨1101,[(788, 1121)]⟩,⟨1285,[(788, 1121)]⟩,⟨1317,[(788, 1121)]⟩,⟨1345,[(788, 1121)]⟩,⟨1353,[(788, 1121)]⟩,⟨1364,[(788, 1121)]⟩,⟨1380,[(788, 1121)]⟩,⟨1892,[(788, 1121)]⟩,⟨2325,[(788, 1121)]⟩,⟨2333,[(788, 1121)]⟩,⟨2403,[(788, 1121)]⟩,⟨2455,[(788, 1121)]⟩,⟨2837,[(788, 1121)]⟩,⟨2923,[(788, 1121)]⟩,⟨2926,[(788, 1121)]⟩,⟨3333,[(788, 1121)]⟩,⟨3558,[(788, 1121)]⟩]⟩,
⟨0x1a1260138400003a81d00081018702c60000224a4000000148000,[⟨142,[(674, 788)]⟩,⟨270,[(674, 788)]⟩,⟨410,[(674, 788)]⟩,⟨418,[(674, 788)]⟩,⟨421,[(674, 788)]⟩,⟨428,[(674, 788)]⟩,⟨662,[(674, 788)]⟩,⟨806,[(674, 788)]⟩,⟨914,[(674, 788)]⟩,⟨1166,[(674, 788)]⟩,⟨1286,[(674, 788)]⟩,⟨1686,[(674, 788)]⟩,⟨1758,[(674, 788)]⟩,⟨2190,[(674, 788)]⟩,⟨2231,[(674, 788)]⟩,⟨2238,[(674, 788)]⟩,⟨2318,[(674, 788)]⟩,⟨2434,[(674, 788)]⟩,⟨2444,[(674, 788)]⟩,⟨2455,[(674, 788)]⟩,⟨2822,[(674, 788)]⟩,⟨2926,[(674, 788)]⟩,⟨3214,[(674, 788)]⟩,⟨3239,[(674, 788)]⟩,⟨3466,[(674, 788)]⟩,⟨3507,[(674, 788)]⟩,⟨3554,[(674, 788)]⟩,⟨3558,[(674, 788)]⟩,⟨3750,[(674, 788)]⟩,⟨3978,[(674, 788)]⟩,⟨4002,[(674, 788)]⟩]⟩,
⟨0x2001aa01203f800a03f3e0e00000080060008b0200800400001a0400,[⟨421,[(676, 788)]⟩,⟨428,[(676, 788)]⟩,⟨804,[(676, 788)]⟩,⟨806,[(676, 788)]⟩,⟨820,[(676, 788)]⟩,⟨1316,[(676, 788)]⟩,⟨1317,[(676, 788)]⟩,⟨1324,[(676, 788)]⟩,⟨1380,[(676, 788)]⟩,⟨1892,[(676, 788)]⟩,⟨2868,[(676, 788)]⟩,⟨2926,[(676, 788)]⟩,⟨3558,[(676, 788)]⟩]⟩,
⟨0x1520e000081c001502c04001a00404030000020002c08004019a00000,[⟨298,[(802, 1100)]⟩,⟨428,[(802, 1100)]⟩,⟨618,[(802, 1100)]⟩,⟨619,[(802, 1100)]⟩,⟨622,[(802, 1100)]⟩,⟨746,[(802, 1100)]⟩,⟨810,[(802, 1100)]⟩,⟨842,[(802, 1100)]⟩,⟨867,[(802, 1100)]⟩,⟨1129,[(802, 1100)]⟩,⟨1274,[(802, 1100)]⟩,⟨1324,[(802, 1100)]⟩,⟨1352,[(802, 1100)]⟩,⟨1353,[(802, 1100)]⟩,⟨1354,[(802, 1100)]⟩,⟨1380,[(802, 1100)]⟩,⟨1892,[(802, 1100)]⟩,⟨2158,[(802, 1100)]⟩,⟨2284,[(802, 1100)]⟩,⟨2346,[(802, 1100)]⟩,⟨2403,[(802, 1100)]⟩,⟨2923,[(802, 1100)]⟩,⟨2926,[(802, 1100)]⟩,⟨3368,[(802, 1100)]⟩,⟨3424,[(802, 1100)]⟩,⟨3554,[(802, 1100)]⟩,⟨3558,[(802, 1100)]⟩]⟩,
⟨0x5e007006c040005c081c0008461070011800041c00c00000602000,[⟨177,[(660, 802)]⟩,⟨180,[(660, 802)]⟩,⟨305,[(660, 802)]⟩,⟨306,[(660, 802)]⟩,⟨401,[(660, 802)]⟩,⟨410,[(660, 802)]⟩,⟨418,[(660, 802)]⟩,⟨421,[(660, 802)]⟩,⟨428,[(660, 802)]⟩,⟨690,[(660, 802)]⟩,⟨820,[(660, 802)]⟩,⟨914,[(660, 802)]⟩,⟨1201,[(660, 802)]⟩,⟨1274,[(660, 802)]⟩,⟨1425,[(660, 802)]⟩,⟨2231,[(660, 802)]⟩,⟨2238,[(660, 802)]⟩,⟨2353,[(660, 802)]⟩,⟨2448,[(660, 802)]⟩,⟨2455,[(660, 802)]⟩,⟨2465,[(660, 802)]⟩,⟨2868,[(660, 802)]⟩,⟨3249,[(660, 802)]⟩,⟨3473,[(660, 802)]⟩,⟨3507,[(660, 802)]⟩,⟨3554,[(660, 802)]⟩,⟨3558,[(660, 802)]⟩,⟨3890,[(660, 802)]⟩,⟨4002,[(660, 802)]⟩]⟩]
def gs60 : List Group := [
⟨[11, 17],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22]⟩,
⟨[6, 18],[1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22]⟩,
⟨[12, 18],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22]⟩,
⟨[17, 18],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22]⟩,
⟨[7, 19],[1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22]⟩,
⟨[13, 19],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page60 : pairedWide dictionary gs60 rs60=true := by decide +kernel
def rs66 : List WideRow := [
⟨0x1665e0a0122c380107c13e0e00000000000008b041000040009e20400,[⟨421,[(676, 802)]⟩,⟨428,[(676, 802)]⟩,⟨804,[(676, 802)]⟩,⟨806,[(676, 802)]⟩,⟨820,[(676, 802)]⟩,⟨1316,[(676, 802)]⟩,⟨1317,[(676, 802)]⟩,⟨1324,[(676, 802)]⟩,⟨1380,[(676, 802)]⟩,⟨1892,[(676, 802)]⟩,⟨2868,[(676, 802)]⟩,⟨2926,[(676, 802)]⟩,⟨3558,[(676, 802)]⟩]⟩,
⟨0x1465fa00002fc001a7fe0000000000800600000061080000009f80000,[⟨421,[(788, 802)]⟩,⟨428,[(788, 802)]⟩,⟨804,[(788, 802)]⟩,⟨806,[(788, 802)]⟩,⟨820,[(788, 802)]⟩,⟨1316,[(788, 802)]⟩,⟨1317,[(788, 802)]⟩,⟨1324,[(788, 802)]⟩,⟨1380,[(788, 802)]⟩,⟨1892,[(788, 802)]⟩,⟨2868,[(788, 802)]⟩,⟨2926,[(788, 802)]⟩,⟨3558,[(788, 802)]⟩]⟩,
⟨0x80188092800000200f2a2e141298000000000050312028000000000,[⟨533,[(673, 2132)]⟩,⟨597,[(673, 2132)]⟩,⟨653,[(673, 2132)]⟩,⟨2069,[(673, 2132)]⟩,⟨2213,[(673, 2132)]⟩,⟨2231,[(673, 2132)]⟩,⟨2325,[(673, 2132)]⟩,⟨2333,[(673, 2132)]⟩,⟨2455,[(673, 2132)]⟩,⟨2580,[(673, 2132)]⟩,⟨2641,[(673, 2132)]⟩,⟨2652,[(673, 2132)]⟩,⟨2659,[(673, 2132)]⟩,⟨2673,[(673, 2132)]⟩,⟨2689,[(673, 2132)]⟩,⟨2697,[(673, 2132)]⟩,⟨2724,[(673, 2132)]⟩,⟨2725,[(673, 2132)]⟩,⟨2788,[(673, 2132)]⟩,⟨2822,[(673, 2132)]⟩,⟨2836,[(673, 2132)]⟩,⟨2837,[(673, 2132)]⟩,⟨2844,[(673, 2132)]⟩,⟨2851,[(673, 2132)]⟩,⟨2868,[(673, 2132)]⟩,⟨2923,[(673, 2132)]⟩,⟨2926,[(673, 2132)]⟩,⟨3221,[(673, 2132)]⟩,⟨3239,[(673, 2132)]⟩,⟨3333,[(673, 2132)]⟩,⟨3673,[(673, 2132)]⟩,⟨3750,[(673, 2132)]⟩]⟩,
⟨0x13b812203b0e0802610040b8c6200800000000000000000,[⟨1038,[(1122, 2132)]⟩,⟨1094,[(1122, 2132)]⟩,⟨1110,[(1122, 2132)]⟩,⟨1126,[(1122, 2132)]⟩,⟨1166,[(1122, 2132)]⟩,⟨1286,[(1122, 2132)]⟩,⟨1686,[(1122, 2132)]⟩,⟨1758,[(1122, 2132)]⟩,⟨2070,[(1122, 2132)]⟩,⟨2118,[(1122, 2132)]⟩,⟨2150,[(1122, 2132)]⟩,⟨2158,[(1122, 2132)]⟩,⟨2190,[(1122, 2132)]⟩,⟨2231,[(1122, 2132)]⟩,⟨2238,[(1122, 2132)]⟩,⟨2318,[(1122, 2132)]⟩,⟨2455,[(1122, 2132)]⟩,⟨2822,[(1122, 2132)]⟩,⟨2926,[(1122, 2132)]⟩,⟨3092,[(1122, 2132)]⟩,⟨3098,[(1122, 2132)]⟩,⟨3116,[(1122, 2132)]⟩,⟨3154,[(1122, 2132)]⟩,⟨3172,[(1122, 2132)]⟩,⟨3203,[(1122, 2132)]⟩,⟨3210,[(1122, 2132)]⟩,⟨3214,[(1122, 2132)]⟩,⟨3219,[(1122, 2132)]⟩,⟨3221,[(1122, 2132)]⟩,⟨3235,[(1122, 2132)]⟩,⟨3239,[(1122, 2132)]⟩,⟨3300,[(1122, 2132)]⟩,⟨3333,[(1122, 2132)]⟩,⟨3340,[(1122, 2132)]⟩,⟨3356,[(1122, 2132)]⟩,⟨3363,[(1122, 2132)]⟩,⟨3410,[(1122, 2132)]⟩,⟨3466,[(1122, 2132)]⟩,⟨3507,[(1122, 2132)]⟩,⟨3554,[(1122, 2132)]⟩,⟨3558,[(1122, 2132)]⟩,⟨3750,[(1122, 2132)]⟩,⟨3890,[(1122, 2132)]⟩,⟨3978,[(1122, 2132)]⟩,⟨4002,[(1122, 2132)]⟩]⟩,
⟨0x1a048083c012a03e002016800107000008b002c00040030020400,[⟨2150,[(676, 2132)]⟩,⟨2158,[(676, 2132)]⟩,⟨2164,[(676, 2132)]⟩,⟨2212,[(676, 2132)]⟩,⟨2213,[(676, 2132)]⟩,⟨2220,[(676, 2132)]⟩,⟨2231,[(676, 2132)]⟩,⟨2238,[(676, 2132)]⟩,⟨2284,[(676, 2132)]⟩,⟨2724,[(676, 2132)]⟩,⟨2725,[(676, 2132)]⟩,⟨2788,[(676, 2132)]⟩,⟨2868,[(676, 2132)]⟩,⟨2926,[(676, 2132)]⟩,⟨3116,[(676, 2132)]⟩,⟨3172,[(676, 2132)]⟩,⟨3239,[(676, 2132)]⟩,⟨3300,[(676, 2132)]⟩,⟨3558,[(676, 2132)]⟩,⟨3750,[(676, 2132)]⟩]⟩,
⟨0x20000a49280381200013e2e168001870600000022c80000030180000,[⟨2316,[(788, 2132)]⟩,⟨2318,[(788, 2132)]⟩,⟨2324,[(788, 2132)]⟩,⟨2325,[(788, 2132)]⟩,⟨2333,[(788, 2132)]⟩,⟨2444,[(788, 2132)]⟩,⟨2455,[(788, 2132)]⟩,⟨2822,[(788, 2132)]⟩,⟨2836,[(788, 2132)]⟩,⟨2837,[(788, 2132)]⟩,⟨2844,[(788, 2132)]⟩,⟨2868,[(788, 2132)]⟩,⟨2926,[(788, 2132)]⟩,⟨3333,[(788, 2132)]⟩,⟨3340,[(788, 2132)]⟩,⟨3356,[(788, 2132)]⟩,⟨3558,[(788, 2132)]⟩]⟩]
def gs66 : List Group := [
⟨[17, 19],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22]⟩,
⟨[18, 19],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22]⟩,
⟨[8, 20],[1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22]⟩,
⟨[14, 20],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22]⟩,
⟨[17, 20],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22]⟩,
⟨[18, 20],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page66 : pairedWide dictionary gs66 rs66=true := by decide +kernel
def rs72 : List WideRow := [
⟨0x48080001200000020160000000000000041000000009e00000,[⟨421,[(802, 2132)]⟩,⟨428,[(802, 2132)]⟩,⟨804,[(802, 2132)]⟩,⟨806,[(802, 2132)]⟩,⟨820,[(802, 2132)]⟩,⟨1316,[(802, 2132)]⟩,⟨1317,[(802, 2132)]⟩,⟨1324,[(802, 2132)]⟩,⟨1380,[(802, 2132)]⟩,⟨1892,[(802, 2132)]⟩,⟨2150,[(802, 2132)]⟩,⟨2158,[(802, 2132)]⟩,⟨2164,[(802, 2132)]⟩,⟨2212,[(802, 2132)]⟩,⟨2213,[(802, 2132)]⟩,⟨2220,[(802, 2132)]⟩,⟨2231,[(802, 2132)]⟩,⟨2238,[(802, 2132)]⟩,⟨2284,[(802, 2132)]⟩,⟨2316,[(802, 2132)]⟩,⟨2318,[(802, 2132)]⟩,⟨2324,[(802, 2132)]⟩,⟨2325,[(802, 2132)]⟩,⟨2333,[(802, 2132)]⟩,⟨2337,[(802, 2132)]⟩,⟨2338,[(802, 2132)]⟩,⟨2346,[(802, 2132)]⟩,⟨2353,[(802, 2132)]⟩,⟨2403,[(802, 2132)]⟩,⟨2444,[(802, 2132)]⟩,⟨2455,[(802, 2132)]⟩,⟨2465,[(802, 2132)]⟩,⟨2724,[(802, 2132)]⟩,⟨2725,[(802, 2132)]⟩,⟨2788,[(802, 2132)]⟩,⟨2822,[(802, 2132)]⟩,⟨2836,[(802, 2132)]⟩,⟨2837,[(802, 2132)]⟩,⟨2844,[(802, 2132)]⟩,⟨2850,[(802, 2132)]⟩,⟨2851,[(802, 2132)]⟩,⟨2868,[(802, 2132)]⟩,⟨2923,[(802, 2132)]⟩,⟨2926,[(802, 2132)]⟩,⟨3116,[(802, 2132)]⟩,⟨3172,[(802, 2132)]⟩,⟨3239,[(802, 2132)]⟩,⟨3300,[(802, 2132)]⟩,⟨3333,[(802, 2132)]⟩,⟨3340,[(802, 2132)]⟩,⟨3356,[(802, 2132)]⟩,⟨3360,[(802, 2132)]⟩,⟨3361,[(802, 2132)]⟩,⟨3363,[(802, 2132)]⟩,⟨3368,[(802, 2132)]⟩,⟨3424,[(802, 2132)]⟩,⟨3507,[(802, 2132)]⟩,⟨3554,[(802, 2132)]⟩,⟨3558,[(802, 2132)]⟩,⟨3750,[(802, 2132)]⟩,⟨3890,[(802, 2132)]⟩,⟨4002,[(802, 2132)]⟩]⟩,
⟨0xe4e0f81000000106c0160a083c04000000000004308a04800000000,[⟨618,[(652, 2146)]⟩,⟨619,[(652, 2146)]⟩,⟨622,[(652, 2146)]⟩,⟨681,[(652, 2146)]⟩,⟨746,[(652, 2146)]⟩,⟨810,[(652, 2146)]⟩,⟨1705,[(652, 2146)]⟩,⟨2158,[(652, 2146)]⟩,⟨2220,[(652, 2146)]⟩,⟨2238,[(652, 2146)]⟩,⟨2284,[(652, 2146)]⟩,⟨2346,[(652, 2146)]⟩,⟨2634,[(652, 2146)]⟩,⟨2652,[(652, 2146)]⟩,⟨2659,[(652, 2146)]⟩,⟨2673,[(652, 2146)]⟩,⟨2696,[(652, 2146)]⟩,⟨2697,[(652, 2146)]⟩,⟨2714,[(652, 2146)]⟩,⟨2724,[(652, 2146)]⟩,⟨2725,[(652, 2146)]⟩,⟨2788,[(652, 2146)]⟩,⟨2844,[(652, 2146)]⟩,⟨2850,[(652, 2146)]⟩,⟨2851,[(652, 2146)]⟩,⟨2868,[(652, 2146)]⟩,⟨2923,[(652, 2146)]⟩,⟨2926,[(652, 2146)]⟩,⟨3116,[(652, 2146)]⟩,⟨3368,[(652, 2146)]⟩,⟨3673,[(652, 2146)]⟩,⟨3750,[(652, 2146)]⟩,⟨3890,[(652, 2146)]⟩,⟨3978,[(652, 2146)]⟩,⟨4002,[(652, 2146)]⟩]⟩,
⟨0x6c382105c10e0608446280f011840000000000000000000,[⟨1073,[(1108, 2146)]⟩,⟨1076,[(1108, 2146)]⟩,⟨1138,[(1108, 2146)]⟩,⟨1201,[(1108, 2146)]⟩,⟨1274,[(1108, 2146)]⟩,⟨1649,[(1108, 2146)]⟩,⟨2164,[(1108, 2146)]⟩,⟨2231,[(1108, 2146)]⟩,⟨2238,[(1108, 2146)]⟩,⟨2353,[(1108, 2146)]⟩,⟨2673,[(1108, 2146)]⟩,⟨2868,[(1108, 2146)]⟩,⟨3092,[(1108, 2146)]⟩,⟨3098,[(1108, 2146)]⟩,⟨3116,[(1108, 2146)]⟩,⟨3154,[(1108, 2146)]⟩,⟨3161,[(1108, 2146)]⟩,⟨3172,[(1108, 2146)]⟩,⟨3217,[(1108, 2146)]⟩,⟨3219,[(1108, 2146)]⟩,⟨3221,[(1108, 2146)]⟩,⟨3232,[(1108, 2146)]⟩,⟨3235,[(1108, 2146)]⟩,⟨3239,[(1108, 2146)]⟩,⟨3249,[(1108, 2146)]⟩,⟨3300,[(1108, 2146)]⟩,⟨3356,[(1108, 2146)]⟩,⟨3360,[(1108, 2146)]⟩,⟨3361,[(1108, 2146)]⟩,⟨3363,[(1108, 2146)]⟩,⟨3368,[(1108, 2146)]⟩,⟨3410,[(1108, 2146)]⟩,⟨3424,[(1108, 2146)]⟩,⟨3473,[(1108, 2146)]⟩,⟨3507,[(1108, 2146)]⟩,⟨3554,[(1108, 2146)]⟩,⟨3558,[(1108, 2146)]⟩,⟨3673,[(1108, 2146)]⟩,⟨3750,[(1108, 2146)]⟩,⟨3890,[(1108, 2146)]⟩,⟨4002,[(1108, 2146)]⟩]⟩,
⟨0x1465e058002c006107c0000008800107000008b002c00040030020400,[⟨2150,[(676, 2146)]⟩,⟨2158,[(676, 2146)]⟩,⟨2164,[(676, 2146)]⟩,⟨2212,[(676, 2146)]⟩,⟨2213,[(676, 2146)]⟩,⟨2220,[(676, 2146)]⟩,⟨2231,[(676, 2146)]⟩,⟨2238,[(676, 2146)]⟩,⟨2284,[(676, 2146)]⟩,⟨2724,[(676, 2146)]⟩,⟨2725,[(676, 2146)]⟩,⟨2788,[(676, 2146)]⟩,⟨2868,[(676, 2146)]⟩,⟨2926,[(676, 2146)]⟩,⟨3116,[(676, 2146)]⟩,⟨3172,[(676, 2146)]⟩,⟨3239,[(676, 2146)]⟩,⟨3300,[(676, 2146)]⟩,⟨3558,[(676, 2146)]⟩,⟨3750,[(676, 2146)]⟩]⟩,
⟨0x580000006000000000080000800600000020080000000180000,[⟨421,[(788, 2146)]⟩,⟨428,[(788, 2146)]⟩,⟨804,[(788, 2146)]⟩,⟨806,[(788, 2146)]⟩,⟨820,[(788, 2146)]⟩,⟨1316,[(788, 2146)]⟩,⟨1317,[(788, 2146)]⟩,⟨1324,[(788, 2146)]⟩,⟨1380,[(788, 2146)]⟩,⟨1892,[(788, 2146)]⟩,⟨2150,[(788, 2146)]⟩,⟨2158,[(788, 2146)]⟩,⟨2164,[(788, 2146)]⟩,⟨2212,[(788, 2146)]⟩,⟨2213,[(788, 2146)]⟩,⟨2220,[(788, 2146)]⟩,⟨2231,[(788, 2146)]⟩,⟨2238,[(788, 2146)]⟩,⟨2284,[(788, 2146)]⟩,⟨2316,[(788, 2146)]⟩,⟨2318,[(788, 2146)]⟩,⟨2324,[(788, 2146)]⟩,⟨2325,[(788, 2146)]⟩,⟨2333,[(788, 2146)]⟩,⟨2337,[(788, 2146)]⟩,⟨2338,[(788, 2146)]⟩,⟨2346,[(788, 2146)]⟩,⟨2353,[(788, 2146)]⟩,⟨2403,[(788, 2146)]⟩,⟨2444,[(788, 2146)]⟩,⟨2455,[(788, 2146)]⟩,⟨2465,[(788, 2146)]⟩,⟨2724,[(788, 2146)]⟩,⟨2725,[(788, 2146)]⟩,⟨2788,[(788, 2146)]⟩,⟨2822,[(788, 2146)]⟩,⟨2836,[(788, 2146)]⟩,⟨2837,[(788, 2146)]⟩,⟨2844,[(788, 2146)]⟩,⟨2850,[(788, 2146)]⟩,⟨2851,[(788, 2146)]⟩,⟨2868,[(788, 2146)]⟩,⟨2923,[(788, 2146)]⟩,⟨2926,[(788, 2146)]⟩,⟨3116,[(788, 2146)]⟩,⟨3172,[(788, 2146)]⟩,⟨3239,[(788, 2146)]⟩,⟨3300,[(788, 2146)]⟩,⟨3333,[(788, 2146)]⟩,⟨3340,[(788, 2146)]⟩,⟨3356,[(788, 2146)]⟩,⟨3360,[(788, 2146)]⟩,⟨3361,[(788, 2146)]⟩,⟨3363,[(788, 2146)]⟩,⟨3368,[(788, 2146)]⟩,⟨3424,[(788, 2146)]⟩,⟨3507,[(788, 2146)]⟩,⟨3554,[(788, 2146)]⟩,⟨3558,[(788, 2146)]⟩,⟨3750,[(788, 2146)]⟩,⟨3890,[(788, 2146)]⟩,⟨4002,[(788, 2146)]⟩]⟩,
⟨0x20000f81200386000013e0e088001070000000043c00000039e00000,[⟨2337,[(802, 2146)]⟩,⟨2338,[(802, 2146)]⟩,⟨2346,[(802, 2146)]⟩,⟨2353,[(802, 2146)]⟩,⟨2403,[(802, 2146)]⟩,⟨2465,[(802, 2146)]⟩,⟨2850,[(802, 2146)]⟩,⟨2851,[(802, 2146)]⟩,⟨2868,[(802, 2146)]⟩,⟨2923,[(802, 2146)]⟩,⟨2926,[(802, 2146)]⟩,⟨3360,[(802, 2146)]⟩,⟨3361,[(802, 2146)]⟩,⟨3363,[(802, 2146)]⟩,⟨3368,[(802, 2146)]⟩,⟨3424,[(802, 2146)]⟩,⟨3507,[(802, 2146)]⟩,⟨3554,[(802, 2146)]⟩,⟨3558,[(802, 2146)]⟩,⟨3890,[(802, 2146)]⟩,⟨4002,[(802, 2146)]⟩]⟩]
def gs72 : List Group := [
⟨[19, 20],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22]⟩,
⟨[9, 21],[1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22]⟩,
⟨[15, 21],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22]⟩,
⟨[17, 21],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22]⟩,
⟨[18, 21],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22]⟩,
⟨[19, 21],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page72 : pairedWide dictionary gs72 rs72=true := by decide +kernel
def rs78 : List WideRow := [
⟨0x1465fa5c80afc073a7fe00201e0000000000000000000000000000000,[⟨2150,[(2132, 2146)]⟩,⟨2158,[(2132, 2146)]⟩,⟨2164,[(2132, 2146)]⟩,⟨2212,[(2132, 2146)]⟩,⟨2213,[(2132, 2146)]⟩,⟨2220,[(2132, 2146)]⟩,⟨2231,[(2132, 2146)]⟩,⟨2238,[(2132, 2146)]⟩,⟨2284,[(2132, 2146)]⟩,⟨2724,[(2132, 2146)]⟩,⟨2725,[(2132, 2146)]⟩,⟨2788,[(2132, 2146)]⟩,⟨2868,[(2132, 2146)]⟩,⟨2926,[(2132, 2146)]⟩,⟨3116,[(2132, 2146)]⟩,⟨3172,[(2132, 2146)]⟩,⟨3239,[(2132, 2146)]⟩,⟨3300,[(2132, 2146)]⟩,⟨3558,[(2132, 2146)]⟩,⟨3750,[(2132, 2146)]⟩]⟩,
⟨0x39ff0000000001fbfe000000041c00000000000003807e000000000,[⟨842,[(596, 2314)]⟩,⟨848,[(596, 2314)]⟩,⟨849,[(596, 2314)]⟩,⟨852,[(596, 2314)]⟩,⟨867,[(596, 2314)]⟩,⟨1892,[(596, 2314)]⟩,⟨2403,[(596, 2314)]⟩,⟨2634,[(596, 2314)]⟩,⟨2641,[(596, 2314)]⟩,⟨2652,[(596, 2314)]⟩,⟨2659,[(596, 2314)]⟩,⟨2673,[(596, 2314)]⟩,⟨2788,[(596, 2314)]⟩,⟨2822,[(596, 2314)]⟩,⟨2836,[(596, 2314)]⟩,⟨2837,[(596, 2314)]⟩,⟨2844,[(596, 2314)]⟩,⟨2850,[(596, 2314)]⟩,⟨2851,[(596, 2314)]⟩,⟨2868,[(596, 2314)]⟩,⟨2923,[(596, 2314)]⟩,⟨2926,[(596, 2314)]⟩,⟨3410,[(596, 2314)]⟩,⟨3424,[(596, 2314)]⟩,⟨3554,[(596, 2314)]⟩,⟨3558,[(596, 2314)]⟩,⟨3673,[(596, 2314)]⟩,⟨3890,[(596, 2314)]⟩,⟨3978,[(596, 2314)]⟩,⟨4002,[(596, 2314)]⟩]⟩,
⟨0x7fc00007fe00000007e00000ffc00000000000000000000,[⟨1425,[(1164, 2314)]⟩,⟨2432,[(1164, 2314)]⟩,⟨2434,[(1164, 2314)]⟩,⟨2444,[(1164, 2314)]⟩,⟨2448,[(1164, 2314)]⟩,⟨2455,[(1164, 2314)]⟩,⟨2465,[(1164, 2314)]⟩,⟨3203,[(1164, 2314)]⟩,⟨3210,[(1164, 2314)]⟩,⟨3214,[(1164, 2314)]⟩,⟨3217,[(1164, 2314)]⟩,⟨3219,[(1164, 2314)]⟩,⟨3221,[(1164, 2314)]⟩,⟨3232,[(1164, 2314)]⟩,⟨3235,[(1164, 2314)]⟩,⟨3239,[(1164, 2314)]⟩,⟨3249,[(1164, 2314)]⟩,⟨3300,[(1164, 2314)]⟩,⟨3329,[(1164, 2314)]⟩,⟨3333,[(1164, 2314)]⟩,⟨3336,[(1164, 2314)]⟩,⟨3340,[(1164, 2314)]⟩,⟨3356,[(1164, 2314)]⟩,⟨3360,[(1164, 2314)]⟩,⟨3361,[(1164, 2314)]⟩,⟨3363,[(1164, 2314)]⟩,⟨3368,[(1164, 2314)]⟩,⟨3410,[(1164, 2314)]⟩,⟨3424,[(1164, 2314)]⟩,⟨3466,[(1164, 2314)]⟩,⟨3473,[(1164, 2314)]⟩,⟨3507,[(1164, 2314)]⟩,⟨3554,[(1164, 2314)]⟩,⟨3558,[(1164, 2314)]⟩,⟨3750,[(1164, 2314)]⟩,⟨3890,[(1164, 2314)]⟩,⟨3978,[(1164, 2314)]⟩,⟨4002,[(1164, 2314)]⟩]⟩,
⟨0x81a0500000000005800000000000000000008b000000040000020400,[⟨421,[(676, 2314)]⟩,⟨428,[(676, 2314)]⟩,⟨804,[(676, 2314)]⟩,⟨806,[(676, 2314)]⟩,⟨820,[(676, 2314)]⟩,⟨1316,[(676, 2314)]⟩,⟨1317,[(676, 2314)]⟩,⟨1324,[(676, 2314)]⟩,⟨1380,[(676, 2314)]⟩,⟨1892,[(676, 2314)]⟩,⟨2150,[(676, 2314)]⟩,⟨2158,[(676, 2314)]⟩,⟨2164,[(676, 2314)]⟩,⟨2212,[(676, 2314)]⟩,⟨2213,[(676, 2314)]⟩,⟨2220,[(676, 2314)]⟩,⟨2231,[(676, 2314)]⟩,⟨2238,[(676, 2314)]⟩,⟨2284,[(676, 2314)]⟩,⟨2316,[(676, 2314)]⟩,⟨2318,[(676, 2314)]⟩,⟨2324,[(676, 2314)]⟩,⟨2325,[(676, 2314)]⟩,⟨2333,[(676, 2314)]⟩,⟨2337,[(676, 2314)]⟩,⟨2338,[(676, 2314)]⟩,⟨2346,[(676, 2314)]⟩,⟨2353,[(676, 2314)]⟩,⟨2403,[(676, 2314)]⟩,⟨2444,[(676, 2314)]⟩,⟨2455,[(676, 2314)]⟩,⟨2465,[(676, 2314)]⟩,⟨2724,[(676, 2314)]⟩,⟨2725,[(676, 2314)]⟩,⟨2788,[(676, 2314)]⟩,⟨2822,[(676, 2314)]⟩,⟨2836,[(676, 2314)]⟩,⟨2837,[(676, 2314)]⟩,⟨2844,[(676, 2314)]⟩,⟨2850,[(676, 2314)]⟩,⟨2851,[(676, 2314)]⟩,⟨2868,[(676, 2314)]⟩,⟨2923,[(676, 2314)]⟩,⟨2926,[(676, 2314)]⟩,⟨3116,[(676, 2314)]⟩,⟨3172,[(676, 2314)]⟩,⟨3239,[(676, 2314)]⟩,⟨3300,[(676, 2314)]⟩,⟨3333,[(676, 2314)]⟩,⟨3340,[(676, 2314)]⟩,⟨3356,[(676, 2314)]⟩,⟨3360,[(676, 2314)]⟩,⟨3361,[(676, 2314)]⟩,⟨3363,[(676, 2314)]⟩,⟨3368,[(676, 2314)]⟩,⟨3424,[(676, 2314)]⟩,⟨3507,[(676, 2314)]⟩,⟨3554,[(676, 2314)]⟩,⟨3558,[(676, 2314)]⟩,⟨3750,[(676, 2314)]⟩,⟨3890,[(676, 2314)]⟩,⟨4002,[(676, 2314)]⟩]⟩,
⟨0x1c7fe500002c00015fc00000008001870600000022c80000030180000,[⟨2316,[(788, 2314)]⟩,⟨2318,[(788, 2314)]⟩,⟨2324,[(788, 2314)]⟩,⟨2325,[(788, 2314)]⟩,⟨2333,[(788, 2314)]⟩,⟨2444,[(788, 2314)]⟩,⟨2455,[(788, 2314)]⟩,⟨2822,[(788, 2314)]⟩,⟨2836,[(788, 2314)]⟩,⟨2837,[(788, 2314)]⟩,⟨2844,[(788, 2314)]⟩,⟨2868,[(788, 2314)]⟩,⟨2926,[(788, 2314)]⟩,⟨3333,[(788, 2314)]⟩,⟨3340,[(788, 2314)]⟩,⟨3356,[(788, 2314)]⟩,⟨3558,[(788, 2314)]⟩]⟩,
⟨0x81a1f000003c000f83e0000008001070000000043c00000039e00000,[⟨2337,[(802, 2314)]⟩,⟨2338,[(802, 2314)]⟩,⟨2346,[(802, 2314)]⟩,⟨2353,[(802, 2314)]⟩,⟨2403,[(802, 2314)]⟩,⟨2465,[(802, 2314)]⟩,⟨2850,[(802, 2314)]⟩,⟨2851,[(802, 2314)]⟩,⟨2868,[(802, 2314)]⟩,⟨2923,[(802, 2314)]⟩,⟨2926,[(802, 2314)]⟩,⟨3360,[(802, 2314)]⟩,⟨3361,[(802, 2314)]⟩,⟨3363,[(802, 2314)]⟩,⟨3368,[(802, 2314)]⟩,⟨3424,[(802, 2314)]⟩,⟨3507,[(802, 2314)]⟩,⟨3554,[(802, 2314)]⟩,⟨3558,[(802, 2314)]⟩,⟨3890,[(802, 2314)]⟩,⟨4002,[(802, 2314)]⟩]⟩]
def gs78 : List Group := [
⟨[20, 21],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22]⟩,
⟨[10, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]⟩,
⟨[16, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21]⟩,
⟨[17, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21]⟩,
⟨[18, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21]⟩,
⟨[19, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page78 : pairedWide dictionary gs78 rs78=true := by decide +kernel
def rs84 : List WideRow := [
⟨0x1e7fe5a492ac38135fc13e2e160000000000000000000000000000000,[⟨2316,[(2132, 2314)]⟩,⟨2318,[(2132, 2314)]⟩,⟨2324,[(2132, 2314)]⟩,⟨2325,[(2132, 2314)]⟩,⟨2333,[(2132, 2314)]⟩,⟨2444,[(2132, 2314)]⟩,⟨2455,[(2132, 2314)]⟩,⟨2822,[(2132, 2314)]⟩,⟨2836,[(2132, 2314)]⟩,⟨2837,[(2132, 2314)]⟩,⟨2844,[(2132, 2314)]⟩,⟨2868,[(2132, 2314)]⟩,⟨2926,[(2132, 2314)]⟩,⟨3333,[(2132, 2314)]⟩,⟨3340,[(2132, 2314)]⟩,⟨3356,[(2132, 2314)]⟩,⟨3558,[(2132, 2314)]⟩]⟩,
⟨0xa1a1ff81203f860f83f3e0e080000000000000000000000000000000,[⟨2337,[(2146, 2314)]⟩,⟨2338,[(2146, 2314)]⟩,⟨2346,[(2146, 2314)]⟩,⟨2353,[(2146, 2314)]⟩,⟨2403,[(2146, 2314)]⟩,⟨2465,[(2146, 2314)]⟩,⟨2850,[(2146, 2314)]⟩,⟨2851,[(2146, 2314)]⟩,⟨2868,[(2146, 2314)]⟩,⟨2923,[(2146, 2314)]⟩,⟨2926,[(2146, 2314)]⟩,⟨3360,[(2146, 2314)]⟩,⟨3361,[(2146, 2314)]⟩,⟨3363,[(2146, 2314)]⟩,⟨3368,[(2146, 2314)]⟩,⟨3424,[(2146, 2314)]⟩,⟨3507,[(2146, 2314)]⟩,⟨3554,[(2146, 2314)]⟩,⟨3558,[(2146, 2314)]⟩,⟨3890,[(2146, 2314)]⟩,⟨4002,[(2146, 2314)]⟩]⟩,
⟨0x10000000029108004200000400080084820000200000020400000080,[⟨597,[(673, 1121)]⟩,⟨611,[(673, 1121)]⟩,⟨653,[(673, 1289)]⟩,⟨681,[(673, 1289)]⟩,⟨737,[(673, 1121)]⟩,⟨779,[(673, 1289)]⟩,⟨793,[(673, 1289)]⟩,⟨849,[(673, 1121)]⟩,⟨867,[(673, 1121)]⟩,⟨1101,[(1121, 1289)]⟩,⟨1129,[(1121, 1289)]⟩,⟨1353,[(1121, 1289)]⟩,⟨1633,[(673, 1121)]⟩,⟨1649,[(673, 1121)]⟩,⟨1705,[(673, 1289)]⟩,⟨1801,[(673, 1289)]⟩,⟨2123,[(1121, 1289)]⟩,⟨2137,[(1121, 1289)]⟩,⟨2249,[(1121, 1289)]⟩,⟨2641,[(673, 1121)]⟩,⟨2659,[(673, 1121)]⟩,⟨2673,[(673, 1121)]⟩,⟨2697,[(673, 1289)]⟩,⟨3161,[(1121, 1289)]⟩]⟩,
⟨0x90000000022050000210004802800504880000201000820800000000,[⟨604,[(652, 1100)]⟩,⟨618,[(652, 1100)]⟩,⟨622,[(652, 1100)]⟩,⟨653,[(652, 1289)]⟩,⟨681,[(652, 1289)]⟩,⟨716,[(652, 1100)]⟩,⟨746,[(652, 1100)]⟩,⟨779,[(652, 1289)]⟩,⟨793,[(652, 1289)]⟩,⟨842,[(652, 1100)]⟩,⟨1101,[(1100, 1289)]⟩,⟨1129,[(1100, 1289)]⟩,⟨1353,[(1100, 1289)]⟩,⟨1612,[(652, 1100)]⟩,⟨1705,[(652, 1289)]⟩,⟨1758,[(652, 1100)]⟩,⟨1801,[(652, 1289)]⟩,⟨2123,[(1100, 1289)]⟩,⟨2137,[(1100, 1289)]⟩,⟨2249,[(1100, 1289)]⟩,⟨2634,[(652, 1100)]⟩,⟨2652,[(652, 1100)]⟩,⟨2697,[(652, 1289)]⟩,⟨2926,[(652, 1100)]⟩,⟨3161,[(1100, 1289)]⟩]⟩,
⟨0x10000000020200004010004c080005800a0000028000020000000080,[⟨597,[(596, 1121)]⟩,⟨604,[(596, 1100)]⟩,⟨611,[(596, 1121)]⟩,⟨618,[(596, 1100)]⟩,⟨622,[(596, 1100)]⟩,⟨716,[(596, 1100)]⟩,⟨737,[(596, 1121)]⟩,⟨746,[(596, 1100)]⟩,⟨842,[(596, 1100)]⟩,⟨849,[(596, 1121)]⟩,⟨867,[(596, 1121)]⟩,⟨1101,[(1100, 1121)]⟩,⟨1129,[(1100, 1121)]⟩,⟨1353,[(1100, 1121)]⟩,⟨1612,[(596, 1100)]⟩,⟨1633,[(596, 1121)]⟩,⟨1649,[(596, 1121)]⟩,⟨1758,[(596, 1100)]⟩,⟨2123,[(1100, 1121)]⟩,⟨2137,[(1100, 1121)]⟩,⟨2249,[(1100, 1121)]⟩,⟨2634,[(596, 1100)]⟩,⟨2641,[(596, 1121)]⟩,⟨2652,[(596, 1100)]⟩,⟨2659,[(596, 1121)]⟩,⟨2673,[(596, 1121)]⟩,⟨2926,[(596, 1100)]⟩,⟨3161,[(1100, 1121)]⟩]⟩,
⟨0x9000000002b35800000000000a880000000000029000820c00000000,[⟨597,[(596, 673)]⟩,⟨604,[(596, 652)]⟩,⟨611,[(596, 673)]⟩,⟨618,[(596, 652)]⟩,⟨622,[(596, 652)]⟩,⟨653,[(652, 673)]⟩,⟨681,[(652, 673)]⟩,⟨716,[(596, 652)]⟩,⟨737,[(596, 673)]⟩,⟨746,[(596, 652)]⟩,⟨779,[(652, 673)]⟩,⟨793,[(652, 673)]⟩,⟨842,[(596, 652)]⟩,⟨849,[(596, 673)]⟩,⟨867,[(596, 673)]⟩,⟨1612,[(596, 652)]⟩,⟨1633,[(596, 673)]⟩,⟨1649,[(596, 673)]⟩,⟨1705,[(652, 673)]⟩,⟨1758,[(596, 652)]⟩,⟨1801,[(652, 673)]⟩,⟨2634,[(596, 652)]⟩,⟨2641,[(596, 673)]⟩,⟨2652,[(596, 652)]⟩,⟨2659,[(596, 673)]⟩,⟨2673,[(596, 673)]⟩,⟨2697,[(652, 673)]⟩,⟨2926,[(596, 652)]⟩]⟩]
def gs84 : List Group := [
⟨[20, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21]⟩,
⟨[21, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
⟨[5, 6, 8],[1, 2, 3, 4, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 7, 9],[1, 2, 3, 4, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[6, 7, 10],[1, 2, 3, 4, 5, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[8, 9, 10],[1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page84 : pairedWide dictionary gs84 rs84=true := by decide +kernel
def rs90 : List WideRow := [
⟨0x2080020000000010000030452440400c80090c00020000009049300,[⟨410,[(674, 786)]⟩,⟨662,[(674, 786)]⟩,⟨690,[(674, 786)]⟩,⟨914,[(674, 786)]⟩,⟨1110,[(786, 1122)]⟩,⟨1138,[(786, 1122)]⟩,⟨1166,[(674, 1122)]⟩,⟨1186,[(674, 1122)]⟩,⟨1187,[(674, 1122)]⟩,⟨1250,[(674, 1122)]⟩,⟨1298,[(786, 1122)]⟩,⟨1299,[(786, 1122)]⟩,⟨1306,[(786, 1122)]⟩,⟨1698,[(674, 1122)]⟩,⟨1810,[(786, 1122)]⟩,⟨2194,[(674, 786)]⟩,⟨2195,[(674, 786)]⟩,⟨2202,[(674, 786)]⟩,⟨2231,[(674, 786)]⟩,⟨2238,[(674, 786)]⟩,⟨2258,[(674, 786)]⟩,⟨2455,[(674, 786)]⟩,⟨2714,[(674, 786)]⟩,⟨3098,[(786, 1122)]⟩,⟨3154,[(786, 1122)]⟩,⟨3203,[(674, 1122)]⟩,⟨3210,[(674, 1122)]⟩,⟨3214,[(674, 1122)]⟩,⟨3235,[(674, 1122)]⟩,⟨3239,[(674, 1122)]⟩,⟨3410,[(786, 1122)]⟩,⟨3466,[(674, 1122)]⟩,⟨3554,[(674, 1122)]⟩,⟨3558,[(674, 1122)]⟩,⟨3750,[(674, 1122)]⟩,⟨3890,[(786, 1122)]⟩,⟨3978,[(674, 1122)]⟩,⟨4002,[(674, 1122)]⟩]⟩,
⟨0x1201002088000004000000045045080408000c000000800003032300,[⟨410,[(660, 786)]⟩,⟨662,[(660, 786)]⟩,⟨690,[(660, 786)]⟩,⟨914,[(660, 786)]⟩,⟨1110,[(786, 1108)]⟩,⟨1138,[(786, 1108)]⟩,⟨1172,[(660, 1108)]⟩,⟨1180,[(660, 1108)]⟩,⟨1201,[(660, 1108)]⟩,⟨1236,[(660, 1108)]⟩,⟨1298,[(786, 1108)]⟩,⟨1299,[(786, 1108)]⟩,⟨1306,[(786, 1108)]⟩,⟨1425,[(660, 1108)]⟩,⟨1684,[(660, 1108)]⟩,⟨1810,[(786, 1108)]⟩,⟨2194,[(660, 786)]⟩,⟨2195,[(660, 786)]⟩,⟨2202,[(660, 786)]⟩,⟨2231,[(660, 786)]⟩,⟨2238,[(660, 786)]⟩,⟨2258,[(660, 786)]⟩,⟨2455,[(660, 786)]⟩,⟨2714,[(660, 786)]⟩,⟨3098,[(786, 1108)]⟩,⟨3154,[(786, 1108)]⟩,⟨3217,[(660, 1108)]⟩,⟨3221,[(660, 1108)]⟩,⟨3249,[(660, 1108)]⟩,⟨3410,[(786, 1108)]⟩,⟨3473,[(660, 1108)]⟩,⟨3890,[(786, 1108)]⟩]⟩,
⟨0x20008a00000000500000300006c00000a000000002080000a07b000,[⟨410,[(660, 674)]⟩,⟨662,[(660, 674)]⟩,⟨690,[(660, 674)]⟩,⟨914,[(660, 674)]⟩,⟨1166,[(674, 1164)]⟩,⟨1172,[(660, 1164)]⟩,⟨1180,[(660, 1164)]⟩,⟨1186,[(674, 1164)]⟩,⟨1187,[(674, 1164)]⟩,⟨1201,[(660, 1164)]⟩,⟨1236,[(660, 1164)]⟩,⟨1250,[(674, 1164)]⟩,⟨1425,[(660, 1164)]⟩,⟨1684,[(660, 1164)]⟩,⟨1698,[(674, 1164)]⟩,⟨2194,[(660, 674)]⟩,⟨2195,[(660, 674)]⟩,⟨2202,[(660, 674)]⟩,⟨2231,[(660, 674)]⟩,⟨2238,[(660, 674)]⟩,⟨2258,[(660, 674)]⟩,⟨2455,[(660, 674)]⟩,⟨2714,[(660, 674)]⟩,⟨3203,[(674, 1164)]⟩,⟨3210,[(674, 1164)]⟩,⟨3214,[(674, 1164)]⟩,⟨3217,[(660, 1164)]⟩,⟨3221,[(660, 1164)]⟩,⟨3235,[(674, 1164)]⟩,⟨3239,[(674, 1164)]⟩,⟨3249,[(660, 1164)]⟩,⟨3466,[(674, 1164)]⟩,⟨3473,[(660, 1164)]⟩,⟨3554,[(674, 1164)]⟩,⟨3558,[(674, 1164)]⟩,⟨3750,[(674, 1164)]⟩,⟨3978,[(674, 1164)]⟩,⟨4002,[(674, 1164)]⟩]⟩,
⟨0x120908a08800000000000000026d0c04ca009cc00000000000000000,[⟨1110,[(1108, 1122)]⟩,⟨1138,[(1108, 1122)]⟩,⟨1166,[(1122, 1164)]⟩,⟨1172,[(1108, 1164)]⟩,⟨1180,[(1108, 1164)]⟩,⟨1186,[(1122, 1164)]⟩,⟨1187,[(1122, 1164)]⟩,⟨1201,[(1108, 1164)]⟩,⟨1236,[(1108, 1164)]⟩,⟨1250,[(1122, 1164)]⟩,⟨1298,[(1108, 1122)]⟩,⟨1299,[(1108, 1122)]⟩,⟨1306,[(1108, 1122)]⟩,⟨1425,[(1108, 1164)]⟩,⟨1684,[(1108, 1164)]⟩,⟨1698,[(1122, 1164)]⟩,⟨1810,[(1108, 1122)]⟩,⟨3098,[(1108, 1122)]⟩,⟨3154,[(1108, 1122)]⟩,⟨3203,[(1122, 1164)]⟩,⟨3210,[(1122, 1164)]⟩,⟨3214,[(1122, 1164)]⟩,⟨3217,[(1108, 1164)]⟩,⟨3221,[(1108, 1164)]⟩,⟨3235,[(1122, 1164)]⟩,⟨3239,[(1122, 1164)]⟩,⟨3249,[(1108, 1164)]⟩,⟨3410,[(1108, 1122)]⟩,⟨3466,[(1122, 1164)]⟩,⟨3473,[(1108, 1164)]⟩,⟨3554,[(1122, 1164)]⟩,⟨3558,[(1122, 1164)]⟩,⟨3750,[(1122, 1164)]⟩,⟨3890,[(1108, 1122)]⟩,⟨3978,[(1122, 1164)]⟩,⟨4002,[(1122, 1164)]⟩]⟩,
⟨0x2008014002a000000c24000d001211000001080400000000000000,[⟨86,[(676, 786)]⟩,⟨114,[(676, 786)]⟩,⟨116,[(676, 786)]⟩,⟨180,[(676, 786)]⟩,⟨306,[(676, 786)]⟩,⟨410,[(786, 1289)]⟩,⟨421,[(676, 1289)]⟩,⟨428,[(676, 1289)]⟩,⟨619,[(676, 1289)]⟩,⟨622,[(676, 786)]⟩,⟨653,[(676, 1289)]⟩,⟨662,[(676, 786)]⟩,⟨681,[(676, 1289)]⟩,⟨690,[(676, 786)]⟩,⟨779,[(786, 1289)]⟩,⟨793,[(786, 1289)]⟩,⟨806,[(676, 786)]⟩,⟨820,[(676, 786)]⟩,⟨1037,[(676, 1289)]⟩,⟨1068,[(676, 1289)]⟩,⟨1076,[(676, 786)]⟩,⟨1101,[(676, 1289)]⟩,⟨1110,[(676, 786)]⟩,⟨1126,[(676, 786)]⟩,⟨1129,[(676, 1289)]⟩,⟨1138,[(676, 786)]⟩,⟨1274,[(676, 786)]⟩,⟨1291,[(786, 1289)]⟩,⟨1299,[(786, 1289)]⟩,⟨1305,[(786, 1289)]⟩,⟨1306,[(786, 1289)]⟩,⟨1317,[(676, 1289)]⟩,⟨1324,[(676, 1289)]⟩,⟨1686,[(676, 786)]⟩,⟨1705,[(676, 1289)]⟩,⟨1758,[(676, 786)]⟩,⟨2067,[(786, 1289)]⟩,⟨2070,[(676, 786)]⟩,⟨2123,[(786, 1289)]⟩,⟨2131,[(786, 1289)]⟩,⟨2137,[(786, 1289)]⟩,⟨2150,[(676, 786)]⟩,⟨2158,[(676, 786)]⟩,⟨2164,[(676, 786)]⟩,⟨2195,[(786, 1289)]⟩,⟨2202,[(786, 1289)]⟩,⟨2213,[(676, 1289)]⟩,⟨2220,[(676, 1289)]⟩,⟨2231,[(676, 786)]⟩,⟨2238,[(676, 786)]⟩,⟨2284,[(676, 1289)]⟩,⟨2333,[(676, 1289)]⟩,⟨2455,[(676, 786)]⟩,⟨2714,[(786, 1289)]⟩,⟨2725,[(676, 1289)]⟩,⟨2868,[(676, 786)]⟩,⟨2923,[(676, 1289)]⟩,⟨2926,[(676, 786)]⟩,⟨3098,[(786, 1289)]⟩,⟨3116,[(676, 1289)]⟩,⟨3161,[(786, 1289)]⟩,⟨3219,[(786, 1289)]⟩,⟨3239,[(676, 786)]⟩,⟨3507,[(676, 786)]⟩,⟨3558,[(676, 786)]⟩,⟨3673,[(786, 1289)]⟩,⟨3750,[(676, 786)]⟩,⟨3890,[(676, 786)]⟩]⟩,
⟨0x100180048128448000a0141000118050002100002484000000000000,[⟨85,[(788, 1121)]⟩,⟨142,[(674, 788)]⟩,⟨163,[(674, 1121)]⟩,⟨226,[(674, 1121)]⟩,⟨270,[(674, 788)]⟩,⟨277,[(788, 1121)]⟩,⟨410,[(674, 788)]⟩,⟨418,[(674, 788)]⟩,⟨421,[(674, 788)]⟩,⟨428,[(674, 788)]⟩,⟨597,[(788, 1121)]⟩,⟨611,[(674, 1121)]⟩,⟨619,[(674, 1121)]⟩,⟨662,[(674, 788)]⟩,⟨737,[(674, 1121)]⟩,⟨746,[(674, 1121)]⟩,⟨806,[(674, 788)]⟩,⟨849,[(788, 1121)]⟩,⟨852,[(788, 1121)]⟩,⟨867,[(674, 1121)]⟩,⟨914,[(674, 788)]⟩,⟨1101,[(788, 1121)]⟩,⟨1166,[(674, 788)]⟩,⟨1187,[(674, 1121)]⟩,⟨1249,[(674, 1121)]⟩,⟨1250,[(674, 1121)]⟩,⟨1274,[(674, 1121)]⟩,⟨1285,[(788, 1121)]⟩,⟨1286,[(674, 788)]⟩,⟨1317,[(788, 1121)]⟩,⟨1345,[(788, 1121)]⟩,⟨1353,[(788, 1121)]⟩,⟨1364,[(788, 1121)]⟩,⟨1380,[(788, 1121)]⟩,⟨1686,[(674, 788)]⟩,⟨1758,[(674, 788)]⟩,⟨1892,[(788, 1121)]⟩,⟨2123,[(674, 1121)]⟩,⟨2131,[(674, 1121)]⟩,⟨2179,[(674, 1121)]⟩,⟨2190,[(674, 788)]⟩,⟨2195,[(674, 1121)]⟩,⟨2231,[(674, 788)]⟩,⟨2238,[(674, 788)]⟩,⟨2249,[(674, 1121)]⟩,⟨2258,[(674, 1121)]⟩,⟨2318,[(674, 788)]⟩,⟨2325,[(788, 1121)]⟩,⟨2333,[(788, 1121)]⟩,⟨2403,[(674, 1121)]⟩,⟨2434,[(674, 788)]⟩,⟨2444,[(674, 788)]⟩,⟨2455,[(674, 788)]⟩,⟨2659,[(674, 1121)]⟩,⟨2822,[(674, 788)]⟩,⟨2837,[(788, 1121)]⟩,⟨2923,[(674, 1121)]⟩,⟨2926,[(674, 788)]⟩,⟨3203,[(674, 1121)]⟩,⟨3214,[(674, 788)]⟩,⟨3219,[(674, 1121)]⟩,⟨3235,[(674, 1121)]⟩,⟨3239,[(674, 788)]⟩,⟨3333,[(788, 1121)]⟩,⟨3466,[(674, 788)]⟩,⟨3507,[(674, 788)]⟩,⟨3554,[(674, 788)]⟩,⟨3558,[(674, 788)]⟩,⟨3750,[(674, 788)]⟩,⟨3978,[(674, 788)]⟩,⟨4002,[(674, 788)]⟩]⟩]
def gs90 : List Group := [
⟨[11, 12, 14],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[11, 13, 15],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[12, 13, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[14, 15, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 11, 17],[1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22]⟩,
⟨[6, 12, 18],[1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page90 : pairedWide dictionary gs90 rs90=true := by decide +kernel
def rs96 : List WideRow := [
⟨0xe007000c000400c000c0200064030000820000c00400000200000,[⟨156,[(660, 1100)]⟩,⟨177,[(660, 802)]⟩,⟨180,[(660, 802)]⟩,⟨298,[(802, 1100)]⟩,⟨305,[(660, 802)]⟩,⟨306,[(660, 802)]⟩,⟨401,[(660, 802)]⟩,⟨410,[(660, 802)]⟩,⟨418,[(660, 802)]⟩,⟨421,[(660, 802)]⟩,⟨428,[(660, 802)]⟩,⟨604,[(660, 1100)]⟩,⟨618,[(802, 1100)]⟩,⟨619,[(802, 1100)]⟩,⟨622,[(802, 1100)]⟩,⟨668,[(660, 1100)]⟩,⟨690,[(660, 802)]⟩,⟨716,[(660, 1100)]⟩,⟨746,[(660, 1100)]⟩,⟨810,[(802, 1100)]⟩,⟨820,[(660, 802)]⟩,⟨842,[(802, 1100)]⟩,⟨867,[(802, 1100)]⟩,⟨914,[(660, 802)]⟩,⟨1129,[(802, 1100)]⟩,⟨1180,[(660, 1100)]⟩,⟨1201,[(660, 802)]⟩,⟨1236,[(660, 1100)]⟩,⟨1274,[(660, 1100)]⟩,⟨1324,[(802, 1100)]⟩,⟨1352,[(802, 1100)]⟩,⟨1353,[(802, 1100)]⟩,⟨1354,[(802, 1100)]⟩,⟨1380,[(802, 1100)]⟩,⟨1425,[(660, 802)]⟩,⟨1758,[(660, 1100)]⟩,⟨1892,[(802, 1100)]⟩,⟨2136,[(660, 1100)]⟩,⟨2137,[(660, 1100)]⟩,⟨2158,[(802, 1100)]⟩,⟨2202,[(660, 1100)]⟩,⟨2231,[(660, 802)]⟩,⟨2238,[(660, 802)]⟩,⟨2249,[(660, 1100)]⟩,⟨2258,[(660, 1100)]⟩,⟨2284,[(660, 1100)]⟩,⟨2346,[(802, 1100)]⟩,⟨2353,[(660, 802)]⟩,⟨2403,[(802, 1100)]⟩,⟨2448,[(660, 802)]⟩,⟨2455,[(660, 802)]⟩,⟨2465,[(660, 802)]⟩,⟨2652,[(660, 1100)]⟩,⟨2714,[(660, 1100)]⟩,⟨2868,[(660, 802)]⟩,⟨2923,[(802, 1100)]⟩,⟨2926,[(802, 1100)]⟩,⟨3161,[(660, 1100)]⟩,⟨3249,[(660, 802)]⟩,⟨3368,[(802, 1100)]⟩,⟨3424,[(802, 1100)]⟩,⟨3473,[(660, 802)]⟩,⟨3507,[(660, 802)]⟩,⟨3554,[(660, 802)]⟩,⟨3558,[(660, 802)]⟩,⟨3673,[(660, 1100)]⟩,⟨3890,[(660, 802)]⟩,⟨4002,[(660, 802)]⟩]⟩,
⟨0x200b0a080000004090c2200010212000000000000,[⟨533,[(673, 2132)]⟩,⟨597,[(673, 2132)]⟩,⟨611,[(673, 1122)]⟩,⟨619,[(673, 1122)]⟩,⟨653,[(673, 2132)]⟩,⟨779,[(673, 1122)]⟩,⟨867,[(673, 1122)]⟩,⟨1038,[(1122, 2132)]⟩,⟨1059,[(673, 1122)]⟩,⟨1094,[(1122, 2132)]⟩,⟨1110,[(1122, 2132)]⟩,⟨1126,[(1122, 2132)]⟩,⟨1166,[(1122, 2132)]⟩,⟨1187,[(673, 1122)]⟩,⟨1286,[(1122, 2132)]⟩,⟨1291,[(673, 1122)]⟩,⟨1299,[(673, 1122)]⟩,⟨1633,[(673, 1122)]⟩,⟨1649,[(673, 1122)]⟩,⟨1686,[(673, 1122)]⟩,⟨1697,[(673, 1122)]⟩,⟨1698,[(673, 1122)]⟩,⟨1705,[(673, 1122)]⟩,⟨1758,[(673, 1122)]⟩,⟨1801,[(673, 1122)]⟩,⟨1802,[(673, 1122)]⟩,⟨1810,[(673, 1122)]⟩,⟨2069,[(673, 2132)]⟩,⟨2070,[(1122, 2132)]⟩,⟨2118,[(1122, 2132)]⟩,⟨2150,[(1122, 2132)]⟩,⟨2158,[(1122, 2132)]⟩,⟨2190,[(1122, 2132)]⟩,⟨2213,[(673, 2132)]⟩,⟨2231,[(673, 2132)]⟩,⟨2238,[(1122, 2132)]⟩,⟨2318,[(1122, 2132)]⟩,⟨2325,[(673, 2132)]⟩,⟨2333,[(673, 2132)]⟩,⟨2455,[(673, 2132)]⟩,⟨2580,[(673, 2132)]⟩,⟨2641,[(673, 2132)]⟩,⟨2652,[(673, 2132)]⟩,⟨2659,[(673, 1122)]⟩,⟨2673,[(673, 2132)]⟩,⟨2689,[(673, 2132)]⟩,⟨2697,[(673, 2132)]⟩,⟨2724,[(673, 2132)]⟩,⟨2725,[(673, 2132)]⟩,⟨2788,[(673, 2132)]⟩,⟨2822,[(673, 2132)]⟩,⟨2836,[(673, 2132)]⟩,⟨2837,[(673, 2132)]⟩,⟨2844,[(673, 2132)]⟩,⟨2851,[(673, 1122)]⟩,⟨2868,[(673, 2132)]⟩,⟨2923,[(673, 1122)]⟩,⟨2926,[(673, 2132)]⟩,⟨3092,[(1122, 2132)]⟩,⟨3098,[(1122, 2132)]⟩,⟨3116,[(1122, 2132)]⟩,⟨3154,[(1122, 2132)]⟩,⟨3172,[(1122, 2132)]⟩,⟨3203,[(673, 1122)]⟩,⟨3210,[(1122, 2132)]⟩,⟨3214,[(1122, 2132)]⟩,⟨3219,[(673, 1122)]⟩,⟨3221,[(673, 2132)]⟩,⟨3235,[(673, 1122)]⟩,⟨3239,[(1122, 2132)]⟩,⟨3300,[(1122, 2132)]⟩,⟨3333,[(673, 2132)]⟩,⟨3340,[(1122, 2132)]⟩,⟨3356,[(1122, 2132)]⟩,⟨3363,[(673, 1122)]⟩,⟨3410,[(1122, 2132)]⟩,⟨3466,[(1122, 2132)]⟩,⟨3507,[(673, 1122)]⟩,⟨3554,[(1122, 2132)]⟩,⟨3558,[(1122, 2132)]⟩,⟨3673,[(673, 1122)]⟩,⟨3750,[(1122, 2132)]⟩,⟨3890,[(673, 1122)]⟩,⟨3978,[(673, 1122)]⟩,⟨4002,[(673, 1122)]⟩]⟩,
⟨0x80000480d000120000002016000080060008b0200800400001a0400,[⟨421,[(676, 788)]⟩,⟨428,[(676, 788)]⟩,⟨804,[(676, 788)]⟩,⟨806,[(676, 788)]⟩,⟨820,[(676, 788)]⟩,⟨1316,[(676, 788)]⟩,⟨1317,[(676, 788)]⟩,⟨1324,[(676, 788)]⟩,⟨1380,[(676, 788)]⟩,⟨1892,[(676, 788)]⟩,⟨2150,[(676, 2132)]⟩,⟨2158,[(676, 2132)]⟩,⟨2164,[(676, 2132)]⟩,⟨2212,[(676, 2132)]⟩,⟨2213,[(676, 2132)]⟩,⟨2220,[(676, 2132)]⟩,⟨2231,[(676, 2132)]⟩,⟨2238,[(676, 2132)]⟩,⟨2284,[(676, 2132)]⟩,⟨2316,[(788, 2132)]⟩,⟨2318,[(788, 2132)]⟩,⟨2324,[(788, 2132)]⟩,⟨2325,[(788, 2132)]⟩,⟨2333,[(788, 2132)]⟩,⟨2444,[(788, 2132)]⟩,⟨2455,[(788, 2132)]⟩,⟨2724,[(676, 2132)]⟩,⟨2725,[(676, 2132)]⟩,⟨2788,[(676, 2132)]⟩,⟨2822,[(788, 2132)]⟩,⟨2836,[(788, 2132)]⟩,⟨2837,[(788, 2132)]⟩,⟨2844,[(788, 2132)]⟩,⟨3116,[(676, 2132)]⟩,⟨3172,[(676, 2132)]⟩,⟨3239,[(676, 2132)]⟩,⟨3300,[(676, 2132)]⟩,⟨3333,[(788, 2132)]⟩,⟨3340,[(788, 2132)]⟩,⟨3356,[(788, 2132)]⟩,⟨3750,[(676, 2132)]⟩]⟩,
⟨0x104c00602080002803010840004108200000000000,[⟨540,[(652, 1108)]⟩,⟨604,[(652, 1108)]⟩,⟨618,[(652, 2146)]⟩,⟨619,[(652, 2146)]⟩,⟨622,[(652, 2146)]⟩,⟨668,[(652, 1108)]⟩,⟨681,[(652, 2146)]⟩,⟨746,[(652, 2146)]⟩,⟨793,[(652, 1108)]⟩,⟨810,[(652, 2146)]⟩,⟨1073,[(1108, 2146)]⟩,⟨1076,[(1108, 2146)]⟩,⟨1138,[(1108, 2146)]⟩,⟨1180,[(652, 1108)]⟩,⟨1201,[(1108, 2146)]⟩,⟨1274,[(652, 1108)]⟩,⟨1305,[(652, 1108)]⟩,⟨1306,[(652, 1108)]⟩,⟨1612,[(652, 1108)]⟩,⟨1649,[(652, 1108)]⟩,⟨1684,[(652, 1108)]⟩,⟨1686,[(652, 1108)]⟩,⟨1705,[(652, 1108)]⟩,⟨1758,[(652, 1108)]⟩,⟨1800,[(652, 1108)]⟩,⟨1801,[(652, 1108)]⟩,⟨1802,[(652, 1108)]⟩,⟨1810,[(652, 1108)]⟩,⟨2158,[(652, 2146)]⟩,⟨2164,[(1108, 2146)]⟩,⟨2220,[(652, 2146)]⟩,⟨2231,[(1108, 2146)]⟩,⟨2238,[(652, 2146)]⟩,⟨2284,[(652, 2146)]⟩,⟨2346,[(652, 2146)]⟩,⟨2353,[(1108, 2146)]⟩,⟨2634,[(652, 2146)]⟩,⟨2652,[(652, 1108)]⟩,⟨2659,[(652, 2146)]⟩,⟨2673,[(652, 2146)]⟩,⟨2696,[(652, 2146)]⟩,⟨2697,[(652, 2146)]⟩,⟨2714,[(652, 1108)]⟩,⟨2724,[(652, 2146)]⟩,⟨2725,[(652, 2146)]⟩,⟨2788,[(652, 2146)]⟩,⟨2844,[(652, 1108)]⟩,⟨2850,[(652, 2146)]⟩,⟨2851,[(652, 2146)]⟩,⟨2868,[(652, 2146)]⟩,⟨2923,[(652, 2146)]⟩,⟨2926,[(652, 2146)]⟩,⟨3092,[(1108, 2146)]⟩,⟨3098,[(652, 1108)]⟩,⟨3116,[(652, 2146)]⟩,⟨3154,[(1108, 2146)]⟩,⟨3161,[(652, 1108)]⟩,⟨3172,[(1108, 2146)]⟩,⟨3217,[(1108, 2146)]⟩,⟨3219,[(1108, 2146)]⟩,⟨3221,[(1108, 2146)]⟩,⟨3232,[(1108, 2146)]⟩,⟨3235,[(1108, 2146)]⟩,⟨3239,[(1108, 2146)]⟩,⟨3249,[(1108, 2146)]⟩,⟨3300,[(1108, 2146)]⟩,⟨3356,[(652, 1108)]⟩,⟨3360,[(1108, 2146)]⟩,⟨3361,[(1108, 2146)]⟩,⟨3363,[(1108, 2146)]⟩,⟨3368,[(652, 2146)]⟩,⟨3410,[(1108, 2146)]⟩,⟨3424,[(1108, 2146)]⟩,⟨3473,[(1108, 2146)]⟩,⟨3507,[(1108, 2146)]⟩,⟨3554,[(1108, 2146)]⟩,⟨3558,[(1108, 2146)]⟩,⟨3673,[(652, 1108)]⟩,⟨3750,[(652, 2146)]⟩,⟨3890,[(1108, 2146)]⟩,⟨3978,[(652, 1108)]⟩,⟨4002,[(652, 2146)]⟩]⟩,
⟨0x800058005000600000000008000000000008b041000040009e20400,[⟨421,[(676, 802)]⟩,⟨428,[(676, 802)]⟩,⟨804,[(676, 802)]⟩,⟨806,[(676, 802)]⟩,⟨820,[(676, 802)]⟩,⟨1316,[(676, 802)]⟩,⟨1317,[(676, 802)]⟩,⟨1324,[(676, 802)]⟩,⟨1380,[(676, 802)]⟩,⟨1892,[(676, 802)]⟩,⟨2150,[(676, 2146)]⟩,⟨2158,[(676, 2146)]⟩,⟨2164,[(676, 2146)]⟩,⟨2212,[(676, 2146)]⟩,⟨2213,[(676, 2146)]⟩,⟨2220,[(676, 2146)]⟩,⟨2231,[(676, 2146)]⟩,⟨2238,[(676, 2146)]⟩,⟨2284,[(676, 2146)]⟩,⟨2337,[(802, 2146)]⟩,⟨2338,[(802, 2146)]⟩,⟨2346,[(802, 2146)]⟩,⟨2353,[(802, 2146)]⟩,⟨2403,[(802, 2146)]⟩,⟨2465,[(802, 2146)]⟩,⟨2724,[(676, 2146)]⟩,⟨2725,[(676, 2146)]⟩,⟨2788,[(676, 2146)]⟩,⟨2850,[(802, 2146)]⟩,⟨2851,[(802, 2146)]⟩,⟨2923,[(802, 2146)]⟩,⟨3116,[(676, 2146)]⟩,⟨3172,[(676, 2146)]⟩,⟨3239,[(676, 2146)]⟩,⟨3300,[(676, 2146)]⟩,⟨3360,[(802, 2146)]⟩,⟨3361,[(802, 2146)]⟩,⟨3363,[(802, 2146)]⟩,⟨3368,[(802, 2146)]⟩,⟨3424,[(802, 2146)]⟩,⟨3507,[(802, 2146)]⟩,⟨3554,[(802, 2146)]⟩,⟨3750,[(676, 2146)]⟩,⟨3890,[(802, 2146)]⟩,⟨4002,[(802, 2146)]⟩]⟩,
⟨0x3fe000000000000000fc0000000007e000000000,[⟨716,[(596, 1164)]⟩,⟨737,[(596, 1164)]⟩,⟨746,[(596, 1164)]⟩,⟨842,[(596, 2314)]⟩,⟨848,[(596, 2314)]⟩,⟨849,[(596, 2314)]⟩,⟨852,[(596, 2314)]⟩,⟨867,[(596, 2314)]⟩,⟨1236,[(596, 1164)]⟩,⟨1249,[(596, 1164)]⟩,⟨1250,[(596, 1164)]⟩,⟨1274,[(596, 1164)]⟩,⟨1425,[(1164, 2314)]⟩,⟨1612,[(596, 1164)]⟩,⟨1633,[(596, 1164)]⟩,⟨1649,[(596, 1164)]⟩,⟨1684,[(596, 1164)]⟩,⟨1686,[(596, 1164)]⟩,⟨1697,[(596, 1164)]⟩,⟨1698,[(596, 1164)]⟩,⟨1705,[(596, 1164)]⟩,⟨1758,[(596, 1164)]⟩,⟨1892,[(596, 1164)]⟩,⟨2403,[(596, 2314)]⟩,⟨2432,[(1164, 2314)]⟩,⟨2434,[(1164, 2314)]⟩,⟨2444,[(1164, 2314)]⟩,⟨2448,[(1164, 2314)]⟩,⟨2455,[(1164, 2314)]⟩,⟨2465,[(1164, 2314)]⟩,⟨2634,[(596, 2314)]⟩,⟨2641,[(596, 2314)]⟩,⟨2652,[(596, 2314)]⟩,⟨2659,[(596, 2314)]⟩,⟨2673,[(596, 2314)]⟩,⟨2788,[(596, 1164)]⟩,⟨2822,[(596, 2314)]⟩,⟨2836,[(596, 2314)]⟩,⟨2837,[(596, 2314)]⟩,⟨2844,[(596, 2314)]⟩,⟨2850,[(596, 2314)]⟩,⟨2851,[(596, 2314)]⟩,⟨2868,[(596, 2314)]⟩,⟨2923,[(596, 2314)]⟩,⟨2926,[(596, 2314)]⟩,⟨3203,[(1164, 2314)]⟩,⟨3210,[(1164, 2314)]⟩,⟨3214,[(1164, 2314)]⟩,⟨3217,[(1164, 2314)]⟩,⟨3219,[(1164, 2314)]⟩,⟨3221,[(1164, 2314)]⟩,⟨3232,[(1164, 2314)]⟩,⟨3235,[(1164, 2314)]⟩,⟨3239,[(1164, 2314)]⟩,⟨3249,[(1164, 2314)]⟩,⟨3300,[(596, 1164)]⟩,⟨3329,[(1164, 2314)]⟩,⟨3333,[(1164, 2314)]⟩,⟨3336,[(1164, 2314)]⟩,⟨3340,[(1164, 2314)]⟩,⟨3356,[(1164, 2314)]⟩,⟨3360,[(1164, 2314)]⟩,⟨3361,[(1164, 2314)]⟩,⟨3363,[(1164, 2314)]⟩,⟨3368,[(1164, 2314)]⟩,⟨3410,[(596, 2314)]⟩,⟨3424,[(596, 2314)]⟩,⟨3466,[(1164, 2314)]⟩,⟨3473,[(1164, 2314)]⟩,⟨3507,[(1164, 2314)]⟩,⟨3554,[(1164, 2314)]⟩,⟨3558,[(1164, 2314)]⟩,⟨3673,[(596, 1164)]⟩,⟨3750,[(596, 1164)]⟩,⟨3890,[(596, 2314)]⟩,⟨3978,[(1164, 2314)]⟩,⟨4002,[(1164, 2314)]⟩]⟩]
def gs96 : List Group := [
⟨[7, 13, 19],[1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22]⟩,
⟨[8, 14, 20],[1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22]⟩,
⟨[17, 18, 20],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22]⟩,
⟨[9, 15, 21],[1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22]⟩,
⟨[17, 19, 21],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22]⟩,
⟨[10, 16, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page96 : pairedWide dictionary gs96 rs96=true := by decide +kernel
def rs102 : List WideRow := [
⟨0x89a05000050000058000000000000800600000061080000009f80000,[⟨421,[(788, 802)]⟩,⟨428,[(788, 802)]⟩,⟨804,[(788, 802)]⟩,⟨806,[(788, 802)]⟩,⟨820,[(788, 802)]⟩,⟨1316,[(788, 802)]⟩,⟨1317,[(788, 802)]⟩,⟨1324,[(788, 802)]⟩,⟨1380,[(788, 802)]⟩,⟨1892,[(788, 802)]⟩,⟨2316,[(788, 2314)]⟩,⟨2318,[(788, 2314)]⟩,⟨2324,[(788, 2314)]⟩,⟨2325,[(788, 2314)]⟩,⟨2333,[(788, 2314)]⟩,⟨2337,[(802, 2314)]⟩,⟨2338,[(802, 2314)]⟩,⟨2346,[(802, 2314)]⟩,⟨2353,[(802, 2314)]⟩,⟨2403,[(802, 2314)]⟩,⟨2444,[(788, 2314)]⟩,⟨2455,[(788, 2314)]⟩,⟨2465,[(802, 2314)]⟩,⟨2822,[(788, 2314)]⟩,⟨2836,[(788, 2314)]⟩,⟨2837,[(788, 2314)]⟩,⟨2844,[(788, 2314)]⟩,⟨2850,[(802, 2314)]⟩,⟨2851,[(802, 2314)]⟩,⟨2923,[(802, 2314)]⟩,⟨3333,[(788, 2314)]⟩,⟨3340,[(788, 2314)]⟩,⟨3356,[(788, 2314)]⟩,⟨3360,[(802, 2314)]⟩,⟨3361,[(802, 2314)]⟩,⟨3363,[(802, 2314)]⟩,⟨3368,[(802, 2314)]⟩,⟨3424,[(802, 2314)]⟩,⟨3507,[(802, 2314)]⟩,⟨3554,[(802, 2314)]⟩,⟨3890,[(802, 2314)]⟩,⟨4002,[(802, 2314)]⟩]⟩,
⟨0x89a055c80d00072580000201e0000000000000000000000000000000,[⟨2150,[(2132, 2146)]⟩,⟨2158,[(2132, 2146)]⟩,⟨2164,[(2132, 2146)]⟩,⟨2212,[(2132, 2146)]⟩,⟨2213,[(2132, 2146)]⟩,⟨2220,[(2132, 2146)]⟩,⟨2231,[(2132, 2146)]⟩,⟨2238,[(2132, 2146)]⟩,⟨2284,[(2132, 2146)]⟩,⟨2316,[(2132, 2314)]⟩,⟨2318,[(2132, 2314)]⟩,⟨2324,[(2132, 2314)]⟩,⟨2325,[(2132, 2314)]⟩,⟨2333,[(2132, 2314)]⟩,⟨2337,[(2146, 2314)]⟩,⟨2338,[(2146, 2314)]⟩,⟨2346,[(2146, 2314)]⟩,⟨2353,[(2146, 2314)]⟩,⟨2403,[(2146, 2314)]⟩,⟨2444,[(2132, 2314)]⟩,⟨2455,[(2132, 2314)]⟩,⟨2465,[(2146, 2314)]⟩,⟨2724,[(2132, 2146)]⟩,⟨2725,[(2132, 2146)]⟩,⟨2788,[(2132, 2146)]⟩,⟨2822,[(2132, 2314)]⟩,⟨2836,[(2132, 2314)]⟩,⟨2837,[(2132, 2314)]⟩,⟨2844,[(2132, 2314)]⟩,⟨2850,[(2146, 2314)]⟩,⟨2851,[(2146, 2314)]⟩,⟨2923,[(2146, 2314)]⟩,⟨3116,[(2132, 2146)]⟩,⟨3172,[(2132, 2146)]⟩,⟨3239,[(2132, 2146)]⟩,⟨3300,[(2132, 2146)]⟩,⟨3333,[(2132, 2314)]⟩,⟨3340,[(2132, 2314)]⟩,⟨3356,[(2132, 2314)]⟩,⟨3360,[(2146, 2314)]⟩,⟨3361,[(2146, 2314)]⟩,⟨3363,[(2146, 2314)]⟩,⟨3368,[(2146, 2314)]⟩,⟨3424,[(2146, 2314)]⟩,⟨3507,[(2146, 2314)]⟩,⟨3554,[(2146, 2314)]⟩,⟨3750,[(2132, 2146)]⟩,⟨3890,[(2146, 2314)]⟩,⟨4002,[(2146, 2314)]⟩]⟩,
⟨0x10504000000008000000000000080084020000000041081100000020,[⟨85,[(672, 673)]⟩,⟨160,[(672, 673)]⟩,⟨533,[(672, 673)]⟩,⟨597,[(672, 673)]⟩,⟨611,[(672, 673)]⟩,⟨619,[(672, 673)]⟩,⟨653,[(672, 673)]⟩,⟨681,[(672, 1288)]⟩,⟨737,[(672, 1120)]⟩,⟨779,[(672, 673)]⟩,⟨793,[(672, 1288)]⟩,⟨848,[(672, 1121)]⟩,⟨849,[(672, 1120)]⟩,⟨867,[(672, 673)]⟩,⟨1037,[(672, 673)]⟩,⟨1101,[(672, 673)]⟩,⟨1129,[(1120, 1288)]⟩,⟨1280,[(672, 673)]⟩,⟨1291,[(672, 673)]⟩,⟨1352,[(1120, 1289)]⟩,⟨1353,[(1120, 1288)]⟩,⟨1633,[(672, 1120)]⟩,⟨1649,[(672, 1120)]⟩,⟨1705,[(672, 1288)]⟩,⟨1800,[(672, 1289)]⟩,⟨1801,[(672, 1288)]⟩,⟨2123,[(672, 673)]⟩,⟨2131,[(672, 673)]⟩,⟨2136,[(1120, 1289)]⟩,⟨2137,[(1120, 1288)]⟩,⟨2249,[(1120, 1288)]⟩,⟨2333,[(672, 673)]⟩,⟨2403,[(672, 673)]⟩,⟨2432,[(672, 673)]⟩,⟨2448,[(672, 673)]⟩,⟨2641,[(672, 1120)]⟩,⟨2659,[(672, 673)]⟩,⟨2673,[(672, 1120)]⟩,⟨2696,[(672, 1289)]⟩,⟨2697,[(672, 1288)]⟩,⟨2725,[(672, 673)]⟩,⟨2837,[(672, 673)]⟩,⟨2851,[(672, 673)]⟩,⟨2923,[(672, 673)]⟩,⟨3161,[(1120, 1288)]⟩,⟨3232,[(672, 673)]⟩,⟨3360,[(672, 673)]⟩]⟩,
⟨0x80003002000410000000010102800500a000102000c01800c0000018,[⟨4,[(644, 652)]⟩,⟨132,[(644, 652)]⟩,⟨540,[(644, 652)]⟩,⟨604,[(644, 652)]⟩,⟨618,[(644, 652)]⟩,⟨619,[(644, 652)]⟩,⟨622,[(644, 652)]⟩,⟨653,[(644, 1281)]⟩,⟨668,[(644, 652)]⟩,⟨681,[(644, 652)]⟩,⟨716,[(644, 1092)]⟩,⟨746,[(644, 652)]⟩,⟨779,[(644, 1281)]⟩,⟨793,[(644, 652)]⟩,⟨810,[(644, 652)]⟩,⟨842,[(644, 1092)]⟩,⟨1028,[(644, 652)]⟩,⟨1101,[(1092, 1281)]⟩,⟨1129,[(644, 652)]⟩,⟨1274,[(644, 652)]⟩,⟨1280,[(644, 652)]⟩,⟨1286,[(644, 652)]⟩,⟨1305,[(644, 652)]⟩,⟨1345,[(1092, 1289)]⟩,⟨1353,[(1092, 1281)]⟩,⟨1612,[(644, 1092)]⟩,⟨1705,[(644, 652)]⟩,⟨1758,[(644, 652)]⟩,⟨1801,[(644, 1281)]⟩,⟨2123,[(1092, 1281)]⟩,⟨2136,[(644, 652)]⟩,⟨2137,[(644, 652)]⟩,⟨2158,[(644, 652)]⟩,⟨2249,[(1092, 1281)]⟩,⟨2284,[(644, 652)]⟩,⟨2333,[(644, 652)]⟩,⟨2432,[(644, 652)]⟩,⟨2434,[(644, 652)]⟩,⟨2634,[(644, 1092)]⟩,⟨2652,[(644, 652)]⟩,⟨2689,[(644, 1289)]⟩,⟨2697,[(644, 1281)]⟩,⟨2714,[(644, 652)]⟩,⟨2844,[(644, 652)]⟩,⟨2923,[(644, 652)]⟩,⟨2926,[(644, 652)]⟩,⟨3161,[(644, 652)]⟩,⟨3673,[(644, 652)]⟩]⟩,
⟨0x8000000000b158004010004c028805800a0000001000800c00000080,[⟨597,[(652, 1100)]⟩,⟨604,[(652, 1100)]⟩,⟨611,[(652, 1100)]⟩,⟨618,[(652, 1100)]⟩,⟨619,[(652, 673)]⟩,⟨622,[(652, 1100)]⟩,⟨653,[(652, 673)]⟩,⟨681,[(652, 673)]⟩,⟨716,[(652, 1100)]⟩,⟨737,[(652, 1100)]⟩,⟨746,[(652, 1100)]⟩,⟨779,[(652, 673)]⟩,⟨793,[(652, 673)]⟩,⟨842,[(652, 1100)]⟩,⟨849,[(652, 1100)]⟩,⟨867,[(652, 1100)]⟩,⟨1101,[(652, 673)]⟩,⟨1129,[(652, 673)]⟩,⟨1353,[(652, 673)]⟩,⟨1612,[(652, 1100)]⟩,⟨1633,[(652, 1100)]⟩,⟨1649,[(652, 1100)]⟩,⟨1705,[(652, 673)]⟩,⟨1758,[(652, 1100)]⟩,⟨1801,[(652, 673)]⟩,⟨2123,[(652, 673)]⟩,⟨2137,[(652, 673)]⟩,⟨2249,[(652, 673)]⟩,⟨2634,[(652, 1100)]⟩,⟨2641,[(652, 1100)]⟩,⟨2652,[(652, 1100)]⟩,⟨2659,[(652, 1100)]⟩,⟨2673,[(652, 1100)]⟩,⟨2697,[(652, 673)]⟩,⟨2923,[(652, 673)]⟩,⟨2926,[(652, 1100)]⟩,⟨3161,[(652, 673)]⟩,⟨3673,[(652, 673)]⟩]⟩,
⟨0x10000000300000200000004cb0000000000006c000000213c0000082,[⟨4,[(532, 596)]⟩,⟨20,[(532, 596)]⟩,⟨533,[(532, 1121)]⟩,⟨540,[(532, 1100)]⟩,⟨597,[(532, 1057)]⟩,⟨604,[(532, 1036)]⟩,⟨611,[(532, 1057)]⟩,⟨618,[(532, 1036)]⟩,⟨622,[(532, 1036)]⟩,⟨716,[(532, 596)]⟩,⟨737,[(532, 596)]⟩,⟨746,[(532, 596)]⟩,⟨842,[(532, 596)]⟩,⟨848,[(532, 596)]⟩,⟨849,[(532, 596)]⟩,⟨852,[(532, 596)]⟩,⟨867,[(532, 596)]⟩,⟨1028,[(532, 596)]⟩,⟨1037,[(1036, 1121)]⟩,⟨1060,[(532, 596)]⟩,⟨1076,[(532, 596)]⟩,⟨1101,[(1036, 1057)]⟩,⟨1129,[(1036, 1057)]⟩,⟨1249,[(532, 596)]⟩,⟨1274,[(532, 596)]⟩,⟨1345,[(532, 596)]⟩,⟨1352,[(532, 596)]⟩,⟨1353,[(532, 596)]⟩,⟨1354,[(532, 596)]⟩,⟨1612,[(532, 1036)]⟩,⟨1633,[(532, 1057)]⟩,⟨1649,[(532, 1057)]⟩,⟨1758,[(532, 596)]⟩,⟨1892,[(532, 596)]⟩,⟨2070,[(532, 596)]⟩,⟨2123,[(1036, 1057)]⟩,⟨2137,[(1036, 1057)]⟩,⟨2249,[(532, 596)]⟩,⟨2284,[(532, 596)]⟩,⟨2403,[(532, 596)]⟩,⟨2634,[(532, 1036)]⟩,⟨2641,[(532, 1057)]⟩,⟨2652,[(532, 1036)]⟩,⟨2659,[(532, 1057)]⟩,⟨2673,[(532, 1057)]⟩,⟨2788,[(532, 596)]⟩,⟨2923,[(532, 596)]⟩,⟨2926,[(532, 596)]⟩,⟨3092,[(532, 596)]⟩,⟨3161,[(1036, 1057)]⟩]⟩]
def gs102 : List Group := [
⟨[18, 19, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21]⟩,
⟨[20, 21, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
⟨[1, 5, 6, 8],[2, 3, 4, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[2, 5, 7, 9],[1, 3, 4, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[6, 7, 8, 9],[1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[3, 6, 7, 10],[1, 2, 4, 5, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page102 : pairedWide dictionary gs102 rs102=true := by decide +kernel
def rs108 : List WideRow := [
⟨0x9308000210004808080504880000228000000400000000,[⟨597,[(596, 673)]⟩,⟨604,[(596, 1100)]⟩,⟨611,[(596, 673)]⟩,⟨618,[(596, 1100)]⟩,⟨619,[(596, 673)]⟩,⟨622,[(596, 1100)]⟩,⟨653,[(596, 1100)]⟩,⟨681,[(596, 1100)]⟩,⟨716,[(596, 1100)]⟩,⟨737,[(596, 673)]⟩,⟨746,[(596, 1100)]⟩,⟨779,[(596, 1100)]⟩,⟨793,[(596, 1100)]⟩,⟨842,[(596, 1100)]⟩,⟨849,[(596, 673)]⟩,⟨867,[(596, 673)]⟩,⟨1101,[(596, 673)]⟩,⟨1129,[(596, 673)]⟩,⟨1353,[(596, 673)]⟩,⟨1612,[(596, 1100)]⟩,⟨1633,[(596, 673)]⟩,⟨1649,[(596, 673)]⟩,⟨1705,[(596, 1100)]⟩,⟨1758,[(596, 1100)]⟩,⟨1801,[(596, 1100)]⟩,⟨2123,[(596, 673)]⟩,⟨2137,[(596, 673)]⟩,⟨2249,[(596, 673)]⟩,⟨2634,[(596, 1100)]⟩,⟨2641,[(596, 673)]⟩,⟨2652,[(596, 1100)]⟩,⟨2659,[(596, 673)]⟩,⟨2673,[(596, 673)]⟩,⟨2697,[(596, 1100)]⟩,⟨2923,[(596, 673)]⟩,⟨2926,[(596, 1100)]⟩,⟨3161,[(596, 673)]⟩,⟨3673,[(596, 673)]⟩]⟩,
⟨0x8000000000225000420000040a800084820000229000800800000080,[⟨597,[(596, 1121)]⟩,⟨604,[(596, 652)]⟩,⟨611,[(596, 1121)]⟩,⟨618,[(596, 652)]⟩,⟨619,[(596, 652)]⟩,⟨622,[(596, 652)]⟩,⟨653,[(596, 1121)]⟩,⟨681,[(596, 1121)]⟩,⟨716,[(596, 652)]⟩,⟨737,[(596, 1121)]⟩,⟨746,[(596, 652)]⟩,⟨779,[(596, 1121)]⟩,⟨793,[(596, 1121)]⟩,⟨842,[(596, 652)]⟩,⟨849,[(596, 1121)]⟩,⟨867,[(596, 1121)]⟩,⟨1101,[(596, 652)]⟩,⟨1129,[(596, 652)]⟩,⟨1353,[(596, 652)]⟩,⟨1612,[(596, 652)]⟩,⟨1633,[(596, 1121)]⟩,⟨1649,[(596, 1121)]⟩,⟨1705,[(596, 1121)]⟩,⟨1758,[(596, 652)]⟩,⟨1801,[(596, 1121)]⟩,⟨2123,[(596, 652)]⟩,⟨2137,[(596, 652)]⟩,⟨2249,[(596, 652)]⟩,⟨2634,[(596, 652)]⟩,⟨2641,[(596, 1121)]⟩,⟨2652,[(596, 652)]⟩,⟨2659,[(596, 1121)]⟩,⟨2673,[(596, 1121)]⟩,⟨2697,[(596, 1121)]⟩,⟨2923,[(596, 652)]⟩,⟨2926,[(596, 652)]⟩,⟨3161,[(596, 652)]⟩,⟨3673,[(596, 652)]⟩]⟩,
⟨0x29000820c36ddb77a,[⟨4,[(84, 596)]⟩,⟨20,[(84, 596)]⟩,⟨85,[(84, 673)]⟩,⟨132,[(84, 596)]⟩,⟨160,[(84, 596)]⟩,⟨180,[(84, 596)]⟩,⟨290,[(84, 596)]⟩,⟨306,[(84, 596)]⟩,⟨418,[(84, 596)]⟩,⟨597,[(84, 161)]⟩,⟨604,[(84, 140)]⟩,⟨611,[(84, 161)]⟩,⟨618,[(84, 140)]⟩,⟨622,[(84, 140)]⟩,⟨653,[(140, 161)]⟩,⟨681,[(140, 161)]⟩,⟨716,[(84, 140)]⟩,⟨737,[(84, 161)]⟩,⟨746,[(84, 140)]⟩,⟨779,[(140, 161)]⟩,⟨793,[(140, 161)]⟩,⟨842,[(84, 140)]⟩,⟨849,[(84, 161)]⟩,⟨867,[(84, 161)]⟩,⟨1612,[(84, 140)]⟩,⟨1633,[(84, 161)]⟩,⟨1649,[(84, 161)]⟩,⟨1697,[(84, 596)]⟩,⟨1705,[(84, 596)]⟩,⟨1758,[(84, 140)]⟩,⟨1800,[(84, 596)]⟩,⟨1801,[(84, 596)]⟩,⟨1802,[(84, 596)]⟩,⟨1892,[(84, 596)]⟩,⟨2634,[(84, 140)]⟩,⟨2641,[(84, 161)]⟩,⟨2652,[(84, 140)]⟩,⟨2659,[(84, 161)]⟩,⟨2673,[(84, 161)]⟩,⟨2689,[(84, 596)]⟩,⟨2696,[(84, 596)]⟩,⟨2697,[(84, 596)]⟩,⟨2714,[(84, 596)]⟩,⟨2725,[(84, 596)]⟩,⟨2788,[(84, 596)]⟩,⟨2837,[(84, 596)]⟩,⟨2844,[(84, 596)]⟩,⟨2851,[(84, 596)]⟩,⟨2923,[(84, 596)]⟩,⟨2926,[(84, 140)]⟩,⟨3673,[(84, 596)]⟩,⟨3978,[(84, 596)]⟩]⟩,
⟨0x524000000010018000000802800500180000008021080109044220,[⟨86,[(672, 674)]⟩,⟨142,[(672, 674)]⟩,⟨163,[(672, 674)]⟩,⟨410,[(672, 784)]⟩,⟨544,[(672, 674)]⟩,⟨662,[(672, 674)]⟩,⟨690,[(672, 784)]⟩,⟨768,[(672, 674)]⟩,⟨914,[(672, 784)]⟩,⟨1038,[(672, 674)]⟩,⟨1059,[(672, 674)]⟩,⟨1094,[(672, 674)]⟩,⟨1110,[(672, 674)]⟩,⟨1126,[(672, 674)]⟩,⟨1138,[(784, 1120)]⟩,⟨1166,[(672, 674)]⟩,⟨1186,[(672, 1120)]⟩,⟨1187,[(672, 674)]⟩,⟨1250,[(672, 1120)]⟩,⟨1286,[(672, 674)]⟩,⟨1291,[(672, 674)]⟩,⟨1298,[(784, 1120)]⟩,⟨1299,[(672, 674)]⟩,⟨1306,[(784, 1120)]⟩,⟨1686,[(672, 674)]⟩,⟨1698,[(672, 1120)]⟩,⟨1758,[(672, 674)]⟩,⟨1810,[(784, 1120)]⟩,⟨2067,[(672, 674)]⟩,⟨2070,[(672, 674)]⟩,⟨2131,[(672, 674)]⟩,⟨2179,[(672, 674)]⟩,⟨2190,[(672, 674)]⟩,⟨2194,[(672, 784)]⟩,⟨2195,[(672, 674)]⟩,⟨2202,[(672, 784)]⟩,⟨2231,[(672, 674)]⟩,⟨2238,[(672, 674)]⟩,⟨2258,[(672, 784)]⟩,⟨2448,[(672, 786)]⟩,⟨2455,[(672, 674)]⟩,⟨2714,[(672, 784)]⟩,⟨3098,[(784, 1120)]⟩,⟨3154,[(784, 1120)]⟩,⟨3203,[(672, 674)]⟩,⟨3210,[(672, 1120)]⟩,⟨3214,[(672, 674)]⟩,⟨3219,[(672, 674)]⟩,⟨3232,[(672, 1122)]⟩,⟨3235,[(672, 674)]⟩,⟨3239,[(672, 674)]⟩,⟨3363,[(672, 674)]⟩,⟨3410,[(784, 1120)]⟩,⟨3466,[(672, 1120)]⟩,⟨3507,[(672, 674)]⟩,⟨3554,[(672, 1120)]⟩,⟨3558,[(672, 674)]⟩,⟨3750,[(672, 674)]⟩,⟨3890,[(784, 1120)]⟩,⟨3978,[(672, 1120)]⟩,⟨4002,[(672, 1120)]⟩]⟩,
⟨0x30220804080480000005500408803000001000001800c2000910,[⟨4,[(644, 660)]⟩,⟨68,[(644, 660)]⟩,⟨114,[(644, 660)]⟩,⟨156,[(644, 660)]⟩,⟨177,[(644, 660)]⟩,⟨180,[(644, 660)]⟩,⟨306,[(644, 660)]⟩,⟨410,[(644, 660)]⟩,⟨662,[(644, 770)]⟩,⟨668,[(644, 660)]⟩,⟨690,[(644, 660)]⟩,⟨768,[(644, 660)]⟩,⟨772,[(644, 660)]⟩,⟨914,[(644, 770)]⟩,⟨1073,[(644, 660)]⟩,⟨1076,[(644, 660)]⟩,⟨1094,[(770, 1108)]⟩,⟨1110,[(770, 1092)]⟩,⟨1138,[(644, 660)]⟩,⟨1172,[(644, 1092)]⟩,⟨1180,[(644, 660)]⟩,⟨1201,[(644, 660)]⟩,⟨1236,[(644, 1092)]⟩,⟨1274,[(644, 660)]⟩,⟨1286,[(770, 1108)]⟩,⟨1298,[(770, 1092)]⟩,⟨1299,[(770, 1092)]⟩,⟨1305,[(644, 660)]⟩,⟨1306,[(644, 660)]⟩,⟨1425,[(644, 1092)]⟩,⟨1649,[(644, 660)]⟩,⟨1684,[(644, 1092)]⟩,⟨1758,[(644, 660)]⟩,⟨1810,[(770, 1092)]⟩,⟨2179,[(644, 786)]⟩,⟨2194,[(644, 770)]⟩,⟨2195,[(644, 770)]⟩,⟨2202,[(644, 660)]⟩,⟨2231,[(644, 660)]⟩,⟨2238,[(644, 660)]⟩,⟨2258,[(644, 770)]⟩,⟨2434,[(644, 786)]⟩,⟨2455,[(644, 770)]⟩,⟨2714,[(644, 660)]⟩,⟨3098,[(644, 660)]⟩,⟨3154,[(770, 1092)]⟩,⟨3161,[(644, 660)]⟩,⟨3217,[(644, 1092)]⟩,⟨3221,[(644, 1092)]⟩,⟨3249,[(644, 660)]⟩,⟨3356,[(644, 660)]⟩,⟨3410,[(770, 1092)]⟩,⟨3473,[(644, 1092)]⟩,⟨3507,[(644, 660)]⟩,⟨3673,[(644, 660)]⟩,⟨3890,[(644, 660)]⟩]⟩,
⟨0x10090000880000050000030002010c04c0009cc0002080000a07b000,[⟨410,[(660, 674)]⟩,⟨662,[(660, 674)]⟩,⟨690,[(660, 674)]⟩,⟨914,[(660, 674)]⟩,⟨1110,[(660, 674)]⟩,⟨1138,[(660, 674)]⟩,⟨1166,[(660, 1108)]⟩,⟨1172,[(660, 1108)]⟩,⟨1180,[(660, 1108)]⟩,⟨1186,[(660, 1108)]⟩,⟨1187,[(660, 1108)]⟩,⟨1201,[(660, 1108)]⟩,⟨1236,[(660, 1108)]⟩,⟨1250,[(660, 1108)]⟩,⟨1274,[(660, 674)]⟩,⟨1298,[(660, 674)]⟩,⟨1299,[(660, 674)]⟩,⟨1306,[(660, 674)]⟩,⟨1425,[(660, 1108)]⟩,⟨1684,[(660, 1108)]⟩,⟨1686,[(660, 674)]⟩,⟨1698,[(660, 1108)]⟩,⟨1758,[(660, 674)]⟩,⟨1810,[(660, 674)]⟩,⟨2194,[(660, 674)]⟩,⟨2195,[(660, 674)]⟩,⟨2202,[(660, 674)]⟩,⟨2231,[(660, 674)]⟩,⟨2238,[(660, 674)]⟩,⟨2258,[(660, 674)]⟩,⟨2455,[(660, 674)]⟩,⟨2714,[(660, 674)]⟩,⟨3098,[(660, 674)]⟩,⟨3154,[(660, 674)]⟩,⟨3203,[(660, 1108)]⟩,⟨3210,[(660, 1108)]⟩,⟨3214,[(660, 1108)]⟩,⟨3217,[(660, 1108)]⟩,⟨3219,[(660, 674)]⟩,⟨3221,[(660, 1108)]⟩,⟨3235,[(660, 1108)]⟩,⟨3239,[(660, 1108)]⟩,⟨3249,[(660, 1108)]⟩,⟨3410,[(660, 674)]⟩,⟨3466,[(660, 1108)]⟩,⟨3473,[(660, 1108)]⟩,⟨3507,[(660, 674)]⟩,⟨3554,[(660, 1108)]⟩,⟨3558,[(660, 1108)]⟩,⟨3750,[(660, 1108)]⟩,⟨3890,[(660, 674)]⟩,⟨3978,[(660, 1108)]⟩,⟨4002,[(660, 1108)]⟩]⟩]
def gs108 : List Group := [
⟨[5, 7, 8, 10],[1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[5, 6, 9, 10],[1, 2, 3, 4, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[4, 8, 9, 10],[1, 2, 3, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[1, 11, 12, 14],[2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[2, 11, 13, 15],[1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[12, 13, 14, 15],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page108 : pairedWide dictionary gs108 rs108=true := by decide +kernel
def rs114 : List WideRow := [
⟨0xa03000002000000300202c0000000003300000800fc003b006,[⟨4,[(532, 660)]⟩,⟨226,[(532, 660)]⟩,⟨401,[(532, 660)]⟩,⟨410,[(532, 546)]⟩,⟨418,[(532, 660)]⟩,⟨544,[(532, 660)]⟩,⟨662,[(532, 546)]⟩,⟨690,[(532, 546)]⟩,⟨746,[(532, 660)]⟩,⟨914,[(532, 546)]⟩,⟨1038,[(546, 1164)]⟩,⟨1059,[(546, 1164)]⟩,⟨1073,[(532, 1164)]⟩,⟨1076,[(532, 1164)]⟩,⟨1166,[(546, 1036)]⟩,⟨1172,[(532, 1036)]⟩,⟨1180,[(532, 1036)]⟩,⟨1186,[(546, 1036)]⟩,⟨1187,[(546, 1036)]⟩,⟨1201,[(532, 1036)]⟩,⟨1236,[(532, 660)]⟩,⟨1249,[(532, 660)]⟩,⟨1250,[(532, 660)]⟩,⟨1274,[(532, 660)]⟩,⟨1425,[(532, 660)]⟩,⟨1684,[(532, 1036)]⟩,⟨1698,[(546, 1036)]⟩,⟨1758,[(532, 660)]⟩,⟨2067,[(532, 674)]⟩,⟨2070,[(532, 674)]⟩,⟨2081,[(532, 660)]⟩,⟨2194,[(532, 546)]⟩,⟨2195,[(532, 546)]⟩,⟨2202,[(532, 546)]⟩,⟨2231,[(532, 546)]⟩,⟨2238,[(532, 546)]⟩,⟨2258,[(532, 546)]⟩,⟨2434,[(532, 660)]⟩,⟨2448,[(532, 660)]⟩,⟨2455,[(532, 546)]⟩,⟨2714,[(532, 546)]⟩,⟨3092,[(532, 1164)]⟩,⟨3203,[(546, 1036)]⟩,⟨3210,[(546, 1036)]⟩,⟨3214,[(546, 1036)]⟩,⟨3217,[(532, 1036)]⟩,⟨3221,[(532, 1036)]⟩,⟨3235,[(546, 1036)]⟩,⟨3239,[(546, 1036)]⟩,⟨3249,[(532, 1036)]⟩,⟨3300,[(532, 660)]⟩,⟨3466,[(532, 660)]⟩,⟨3473,[(532, 660)]⟩,⟨3507,[(532, 660)]⟩,⟨3554,[(532, 660)]⟩,⟨3558,[(532, 660)]⟩,⟨3750,[(546, 1036)]⟩,⟨3978,[(532, 660)]⟩,⟨4002,[(532, 660)]⟩]⟩,
⟨0x80880000000040000000452280400c20090c00000800003032300,[⟨410,[(660, 786)]⟩,⟨662,[(660, 786)]⟩,⟨690,[(660, 786)]⟩,⟨914,[(660, 786)]⟩,⟨1110,[(660, 1122)]⟩,⟨1138,[(660, 1122)]⟩,⟨1166,[(660, 786)]⟩,⟨1172,[(660, 1122)]⟩,⟨1180,[(660, 1122)]⟩,⟨1186,[(660, 786)]⟩,⟨1187,[(660, 786)]⟩,⟨1201,[(660, 1122)]⟩,⟨1236,[(660, 1122)]⟩,⟨1250,[(660, 786)]⟩,⟨1274,[(660, 786)]⟩,⟨1298,[(660, 1122)]⟩,⟨1299,[(660, 1122)]⟩,⟨1306,[(660, 1122)]⟩,⟨1425,[(660, 1122)]⟩,⟨1684,[(660, 1122)]⟩,⟨1686,[(660, 786)]⟩,⟨1698,[(660, 786)]⟩,⟨1758,[(660, 786)]⟩,⟨1810,[(660, 1122)]⟩,⟨2194,[(660, 786)]⟩,⟨2195,[(660, 786)]⟩,⟨2202,[(660, 786)]⟩,⟨2231,[(660, 786)]⟩,⟨2238,[(660, 786)]⟩,⟨2258,[(660, 786)]⟩,⟨2455,[(660, 786)]⟩,⟨2714,[(660, 786)]⟩,⟨3098,[(660, 1122)]⟩,⟨3154,[(660, 1122)]⟩,⟨3203,[(660, 786)]⟩,⟨3210,[(660, 786)]⟩,⟨3214,[(660, 786)]⟩,⟨3217,[(660, 1122)]⟩,⟨3219,[(660, 786)]⟩,⟨3221,[(660, 1122)]⟩,⟨3235,[(660, 786)]⟩,⟨3239,[(660, 786)]⟩,⟨3249,[(660, 1122)]⟩,⟨3410,[(660, 1122)]⟩,⟨3466,[(660, 786)]⟩,⟨3473,[(660, 1122)]⟩,⟨3507,[(660, 786)]⟩,⟨3554,[(660, 786)]⟩,⟨3558,[(660, 786)]⟩,⟨3750,[(660, 786)]⟩,⟨3890,[(660, 1122)]⟩,⟨3978,[(660, 786)]⟩,⟨4002,[(660, 786)]⟩]⟩,
⟨0x1001088088000001000003045029080402000c000020000009049300,[⟨410,[(674, 786)]⟩,⟨662,[(674, 786)]⟩,⟨690,[(674, 786)]⟩,⟨914,[(674, 786)]⟩,⟨1110,[(674, 1108)]⟩,⟨1138,[(674, 1108)]⟩,⟨1166,[(674, 1108)]⟩,⟨1172,[(674, 786)]⟩,⟨1180,[(674, 786)]⟩,⟨1186,[(674, 1108)]⟩,⟨1187,[(674, 1108)]⟩,⟨1201,[(674, 786)]⟩,⟨1236,[(674, 786)]⟩,⟨1250,[(674, 1108)]⟩,⟨1274,[(674, 786)]⟩,⟨1298,[(674, 1108)]⟩,⟨1299,[(674, 1108)]⟩,⟨1306,[(674, 1108)]⟩,⟨1425,[(674, 786)]⟩,⟨1684,[(674, 786)]⟩,⟨1686,[(674, 786)]⟩,⟨1698,[(674, 1108)]⟩,⟨1758,[(674, 786)]⟩,⟨1810,[(674, 1108)]⟩,⟨2194,[(674, 786)]⟩,⟨2195,[(674, 786)]⟩,⟨2202,[(674, 786)]⟩,⟨2231,[(674, 786)]⟩,⟨2238,[(674, 786)]⟩,⟨2258,[(674, 786)]⟩,⟨2455,[(674, 786)]⟩,⟨2714,[(674, 786)]⟩,⟨3098,[(674, 1108)]⟩,⟨3154,[(674, 1108)]⟩,⟨3203,[(674, 1108)]⟩,⟨3210,[(674, 1108)]⟩,⟨3214,[(674, 1108)]⟩,⟨3217,[(674, 786)]⟩,⟨3219,[(674, 786)]⟩,⟨3221,[(674, 786)]⟩,⟨3235,[(674, 1108)]⟩,⟨3239,[(674, 1108)]⟩,⟨3249,[(674, 786)]⟩,⟨3410,[(674, 1108)]⟩,⟨3466,[(674, 1108)]⟩,⟨3473,[(674, 786)]⟩,⟨3507,[(674, 786)]⟩,⟨3554,[(674, 1108)]⟩,⟨3558,[(674, 1108)]⟩,⟨3750,[(674, 1108)]⟩,⟨3890,[(674, 1108)]⟩,⟨3978,[(674, 1108)]⟩,⟨4002,[(674, 1108)]⟩]⟩,
⟨0xc04ca009cc00000000034f84cf6,[⟨4,[(84, 1108)]⟩,⟨68,[(84, 1108)]⟩,⟨86,[(84, 1122)]⟩,⟨114,[(84, 1122)]⟩,⟨142,[(98, 1164)]⟩,⟨156,[(84, 1164)]⟩,⟨163,[(98, 1164)]⟩,⟨177,[(84, 1164)]⟩,⟨180,[(84, 1164)]⟩,⟨226,[(98, 1164)]⟩,⟨306,[(84, 1122)]⟩,⟨401,[(84, 1164)]⟩,⟨418,[(98, 1164)]⟩,⟨1110,[(84, 98)]⟩,⟨1138,[(84, 98)]⟩,⟨1166,[(98, 140)]⟩,⟨1172,[(84, 140)]⟩,⟨1180,[(84, 140)]⟩,⟨1186,[(98, 140)]⟩,⟨1187,[(98, 140)]⟩,⟨1201,[(84, 140)]⟩,⟨1236,[(84, 140)]⟩,⟨1250,[(98, 140)]⟩,⟨1298,[(84, 98)]⟩,⟨1299,[(84, 98)]⟩,⟨1306,[(84, 98)]⟩,⟨1425,[(84, 140)]⟩,⟨1649,[(84, 1108)]⟩,⟨1684,[(84, 140)]⟩,⟨1686,[(84, 1108)]⟩,⟨1697,[(84, 1108)]⟩,⟨1698,[(84, 1108)]⟩,⟨1705,[(84, 1108)]⟩,⟨1758,[(84, 1108)]⟩,⟨1802,[(84, 1108)]⟩,⟨1810,[(84, 98)]⟩,⟨3092,[(84, 1108)]⟩,⟨3098,[(84, 98)]⟩,⟨3154,[(84, 98)]⟩,⟨3161,[(84, 1108)]⟩,⟨3203,[(84, 1108)]⟩,⟨3210,[(84, 1108)]⟩,⟨3214,[(84, 1108)]⟩,⟨3217,[(84, 140)]⟩,⟨3219,[(84, 1108)]⟩,⟨3221,[(84, 140)]⟩,⟨3232,[(84, 1108)]⟩,⟨3235,[(84, 1108)]⟩,⟨3239,[(84, 1108)]⟩,⟨3249,[(84, 140)]⟩,⟨3300,[(84, 1108)]⟩,⟨3356,[(84, 1108)]⟩,⟨3363,[(84, 1108)]⟩,⟨3410,[(84, 98)]⟩,⟨3466,[(84, 1108)]⟩,⟨3473,[(84, 140)]⟩,⟨3507,[(84, 1108)]⟩,⟨3554,[(84, 1108)]⟩,⟨3558,[(84, 1108)]⟩,⟨3673,[(84, 1108)]⟩,⟨3750,[(84, 1108)]⟩,⟨3890,[(84, 98)]⟩,⟨3978,[(84, 1108)]⟩,⟨4002,[(84, 1108)]⟩]⟩,
⟨0x52000009001120000000080080090010000b0280c1001000024400,[⟨80,[(672, 676)]⟩,⟨270,[(672, 676)]⟩,⟨277,[(672, 676)]⟩,⟨421,[(672, 676)]⟩,⟨428,[(672, 784)]⟩,⟨528,[(672, 676)]⟩,⟨622,[(672, 676)]⟩,⟨640,[(672, 676)]⟩,⟨804,[(672, 784)]⟩,⟨806,[(672, 676)]⟩,⟨820,[(672, 784)]⟩,⟨1126,[(672, 676)]⟩,⟨1285,[(672, 676)]⟩,⟨1286,[(672, 676)]⟩,⟨1316,[(672, 784)]⟩,⟨1317,[(672, 676)]⟩,⟨1324,[(672, 784)]⟩,⟨1380,[(672, 784)]⟩,⟨1892,[(672, 784)]⟩,⟨2069,[(672, 676)]⟩,⟨2070,[(672, 676)]⟩,⟨2118,[(672, 676)]⟩,⟨2150,[(672, 676)]⟩,⟨2158,[(672, 676)]⟩,⟨2164,[(672, 2128)]⟩,⟨2190,[(672, 676)]⟩,⟨2212,[(672, 2128)]⟩,⟨2213,[(672, 676)]⟩,⟨2220,[(672, 2128)]⟩,⟨2231,[(672, 676)]⟩,⟨2238,[(672, 676)]⟩,⟨2284,[(672, 2128)]⟩,⟨2316,[(784, 2128)]⟩,⟨2318,[(672, 676)]⟩,⟨2324,[(784, 2128)]⟩,⟨2325,[(672, 676)]⟩,⟨2333,[(672, 676)]⟩,⟨2432,[(784, 2132)]⟩,⟨2444,[(784, 2128)]⟩,⟨2448,[(784, 2132)]⟩,⟨2455,[(672, 676)]⟩,⟨2724,[(672, 2128)]⟩,⟨2725,[(672, 676)]⟩,⟨2788,[(672, 2128)]⟩,⟨2822,[(672, 676)]⟩,⟨2836,[(784, 2128)]⟩,⟨2837,[(672, 676)]⟩,⟨2844,[(784, 2128)]⟩,⟨2926,[(672, 676)]⟩,⟨3116,[(672, 2128)]⟩,⟨3172,[(672, 2128)]⟩,⟨3214,[(672, 676)]⟩,⟨3221,[(672, 676)]⟩,⟨3232,[(672, 2132)]⟩,⟨3239,[(672, 676)]⟩,⟨3300,[(672, 2128)]⟩,⟨3333,[(672, 676)]⟩,⟨3336,[(784, 2132)]⟩,⟨3340,[(784, 2128)]⟩,⟨3356,[(784, 2128)]⟩,⟨3558,[(672, 676)]⟩,⟨3750,[(672, 676)]⟩]⟩,
⟨0x800218200040a000000010080000080100091140040100088200819,[⟨116,[(644, 676)]⟩,⟨180,[(644, 676)]⟩,⟨298,[(644, 676)]⟩,⟨305,[(644, 676)]⟩,⟨306,[(644, 676)]⟩,⟨421,[(644, 770)]⟩,⟨428,[(644, 676)]⟩,⟨514,[(644, 676)]⟩,⟨622,[(644, 676)]⟩,⟨640,[(644, 676)]⟩,⟨772,[(644, 802)]⟩,⟨804,[(644, 770)]⟩,⟨806,[(644, 770)]⟩,⟨810,[(644, 676)]⟩,⟨820,[(644, 676)]⟩,⟨1068,[(644, 676)]⟩,⟨1076,[(644, 676)]⟩,⟨1285,[(644, 802)]⟩,⟨1286,[(644, 802)]⟩,⟨1316,[(644, 770)]⟩,⟨1317,[(644, 770)]⟩,⟨1324,[(644, 676)]⟩,⟨1380,[(644, 770)]⟩,⟨1892,[(644, 770)]⟩,⟨2118,[(644, 2146)]⟩,⟨2150,[(644, 2114)]⟩,⟨2158,[(644, 676)]⟩,⟨2164,[(644, 676)]⟩,⟨2212,[(644, 2114)]⟩,⟨2213,[(644, 2114)]⟩,⟨2220,[(644, 676)]⟩,⟨2231,[(644, 676)]⟩,⟨2238,[(644, 676)]⟩,⟨2284,[(644, 676)]⟩,⟨2337,[(770, 2114)]⟩,⟨2338,[(770, 2114)]⟩,⟨2346,[(644, 676)]⟩,⟨2353,[(644, 676)]⟩,⟨2403,[(770, 2114)]⟩,⟨2432,[(770, 2146)]⟩,⟨2434,[(770, 2146)]⟩,⟨2465,[(770, 2114)]⟩,⟨2673,[(644, 676)]⟩,⟨2724,[(644, 2114)]⟩,⟨2725,[(644, 2114)]⟩,⟨2788,[(644, 2114)]⟩,⟨2850,[(770, 2114)]⟩,⟨2851,[(770, 2114)]⟩,⟨2868,[(644, 676)]⟩,⟨2923,[(644, 676)]⟩,⟨2926,[(644, 676)]⟩,⟨3116,[(644, 676)]⟩,⟨3172,[(644, 2114)]⟩,⟨3239,[(644, 2114)]⟩,⟨3249,[(644, 676)]⟩,⟨3300,[(644, 2114)]⟩,⟨3329,[(770, 2146)]⟩,⟨3360,[(770, 2114)]⟩,⟨3361,[(770, 2114)]⟩,⟨3363,[(770, 2114)]⟩,⟨3368,[(644, 676)]⟩,⟨3424,[(770, 2114)]⟩,⟨3507,[(644, 676)]⟩,⟨3554,[(770, 2114)]⟩,⟨3750,[(644, 2114)]⟩,⟨3890,[(644, 676)]⟩,⟨4002,[(770, 2114)]⟩]⟩]
def gs114 : List Group := [
⟨[3, 12, 13, 16],[1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[11, 13, 14, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[11, 12, 15, 16],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 20, 21, 22]⟩,
⟨[4, 14, 15, 16],[1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22]⟩,
⟨[1, 17, 18, 20],[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22]⟩,
⟨[2, 17, 19, 21],[1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page114 : pairedWide dictionary gs114 rs114=true := by decide +kernel
def rs120 : List WideRow := [
⟨0x5c80800072000000201e0000800600000061080000009f80000,[⟨421,[(788, 802)]⟩,⟨428,[(788, 802)]⟩,⟨804,[(788, 802)]⟩,⟨806,[(788, 802)]⟩,⟨820,[(788, 802)]⟩,⟨1316,[(788, 802)]⟩,⟨1317,[(788, 802)]⟩,⟨1324,[(788, 802)]⟩,⟨1380,[(788, 802)]⟩,⟨1892,[(788, 802)]⟩,⟨2150,[(788, 802)]⟩,⟨2158,[(788, 802)]⟩,⟨2164,[(788, 802)]⟩,⟨2212,[(788, 802)]⟩,⟨2213,[(788, 802)]⟩,⟨2220,[(788, 802)]⟩,⟨2231,[(788, 802)]⟩,⟨2238,[(788, 802)]⟩,⟨2284,[(788, 802)]⟩,⟨2316,[(788, 2132)]⟩,⟨2318,[(788, 2132)]⟩,⟨2324,[(788, 2132)]⟩,⟨2325,[(788, 2132)]⟩,⟨2333,[(788, 2132)]⟩,⟨2337,[(788, 2132)]⟩,⟨2338,[(788, 2132)]⟩,⟨2346,[(788, 2132)]⟩,⟨2353,[(788, 2132)]⟩,⟨2403,[(788, 2132)]⟩,⟨2444,[(788, 2132)]⟩,⟨2455,[(788, 2132)]⟩,⟨2465,[(788, 2132)]⟩,⟨2724,[(788, 802)]⟩,⟨2725,[(788, 802)]⟩,⟨2788,[(788, 802)]⟩,⟨2822,[(788, 2132)]⟩,⟨2836,[(788, 2132)]⟩,⟨2837,[(788, 2132)]⟩,⟨2844,[(788, 2132)]⟩,⟨2850,[(788, 2132)]⟩,⟨2851,[(788, 2132)]⟩,⟨2868,[(788, 802)]⟩,⟨2923,[(788, 2132)]⟩,⟨2926,[(788, 802)]⟩,⟨3116,[(788, 802)]⟩,⟨3172,[(788, 802)]⟩,⟨3239,[(788, 802)]⟩,⟨3300,[(788, 802)]⟩,⟨3333,[(788, 2132)]⟩,⟨3340,[(788, 2132)]⟩,⟨3356,[(788, 2132)]⟩,⟨3360,[(788, 2132)]⟩,⟨3361,[(788, 2132)]⟩,⟨3363,[(788, 2132)]⟩,⟨3368,[(788, 2132)]⟩,⟨3424,[(788, 2132)]⟩,⟨3507,[(788, 2132)]⟩,⟨3554,[(788, 2132)]⟩,⟨3558,[(788, 802)]⟩,⟨3750,[(788, 802)]⟩,⟨3890,[(788, 2132)]⟩,⟨4002,[(788, 2132)]⟩]⟩,
⟨0x5000310000000000000010000000600004f01080001e81f80007,[⟨418,[(532, 788)]⟩,⟨421,[(532, 546)]⟩,⟨428,[(532, 546)]⟩,⟨514,[(532, 788)]⟩,⟨528,[(532, 788)]⟩,⟨804,[(532, 546)]⟩,⟨806,[(532, 546)]⟩,⟨820,[(532, 546)]⟩,⟨852,[(532, 788)]⟩,⟨867,[(532, 788)]⟩,⟨1060,[(532, 802)]⟩,⟨1068,[(532, 802)]⟩,⟨1076,[(532, 802)]⟩,⟨1316,[(532, 546)]⟩,⟨1317,[(532, 546)]⟩,⟨1324,[(532, 546)]⟩,⟨1364,[(532, 788)]⟩,⟨1380,[(532, 546)]⟩,⟨1892,[(532, 546)]⟩,⟨2069,[(532, 2314)]⟩,⟨2070,[(532, 2314)]⟩,⟨2081,[(546, 2314)]⟩,⟨2316,[(532, 2058)]⟩,⟨2318,[(532, 2058)]⟩,⟨2324,[(532, 2058)]⟩,⟨2325,[(532, 2058)]⟩,⟨2333,[(532, 2058)]⟩,⟨2337,[(546, 2058)]⟩,⟨2338,[(546, 2058)]⟩,⟨2346,[(546, 2058)]⟩,⟨2353,[(546, 2058)]⟩,⟨2403,[(532, 788)]⟩,⟨2432,[(532, 788)]⟩,⟨2434,[(532, 788)]⟩,⟨2444,[(532, 788)]⟩,⟨2448,[(532, 788)]⟩,⟨2455,[(532, 788)]⟩,⟨2465,[(532, 788)]⟩,⟨2580,[(532, 2314)]⟩,⟨2822,[(532, 2058)]⟩,⟨2836,[(532, 2058)]⟩,⟨2837,[(532, 2058)]⟩,⟨2844,[(532, 2058)]⟩,⟨2850,[(546, 2058)]⟩,⟨2851,[(546, 2058)]⟩,⟨2923,[(532, 788)]⟩,⟨2926,[(532, 788)]⟩,⟨3092,[(532, 2314)]⟩,⟨3333,[(532, 2058)]⟩,⟨3340,[(532, 2058)]⟩,⟨3356,[(532, 2058)]⟩,⟨3360,[(546, 2058)]⟩,⟨3361,[(546, 2058)]⟩,⟨3363,[(546, 2058)]⟩,⟨3368,[(546, 2058)]⟩,⟨3410,[(532, 788)]⟩,⟨3424,[(532, 788)]⟩,⟨3466,[(532, 788)]⟩,⟨3473,[(532, 788)]⟩,⟨3507,[(532, 788)]⟩,⟨3554,[(532, 788)]⟩,⟨3558,[(532, 788)]⟩,⟨3890,[(546, 2058)]⟩,⟨3978,[(532, 788)]⟩,⟨4002,[(532, 788)]⟩]⟩,
⟨0x81a0504808000125800002016000000000008b041000040009e20400,[⟨421,[(676, 802)]⟩,⟨428,[(676, 802)]⟩,⟨804,[(676, 802)]⟩,⟨806,[(676, 802)]⟩,⟨820,[(676, 802)]⟩,⟨1316,[(676, 802)]⟩,⟨1317,[(676, 802)]⟩,⟨1324,[(676, 802)]⟩,⟨1380,[(676, 802)]⟩,⟨1892,[(676, 802)]⟩,⟨2150,[(676, 2132)]⟩,⟨2158,[(676, 2132)]⟩,⟨2164,[(676, 2132)]⟩,⟨2212,[(676, 2132)]⟩,⟨2213,[(676, 2132)]⟩,⟨2220,[(676, 2132)]⟩,⟨2231,[(676, 2132)]⟩,⟨2238,[(676, 2132)]⟩,⟨2284,[(676, 2132)]⟩,⟨2316,[(676, 802)]⟩,⟨2318,[(676, 802)]⟩,⟨2324,[(676, 802)]⟩,⟨2325,[(676, 802)]⟩,⟨2333,[(676, 802)]⟩,⟨2337,[(676, 2132)]⟩,⟨2338,[(676, 2132)]⟩,⟨2346,[(676, 2132)]⟩,⟨2353,[(676, 2132)]⟩,⟨2403,[(676, 2132)]⟩,⟨2444,[(676, 802)]⟩,⟨2455,[(676, 802)]⟩,⟨2465,[(676, 2132)]⟩,⟨2724,[(676, 2132)]⟩,⟨2725,[(676, 2132)]⟩,⟨2788,[(676, 2132)]⟩,⟨2822,[(676, 802)]⟩,⟨2836,[(676, 802)]⟩,⟨2837,[(676, 802)]⟩,⟨2844,[(676, 802)]⟩,⟨2850,[(676, 2132)]⟩,⟨2851,[(676, 2132)]⟩,⟨2868,[(676, 802)]⟩,⟨2923,[(676, 2132)]⟩,⟨2926,[(676, 802)]⟩,⟨3116,[(676, 2132)]⟩,⟨3172,[(676, 2132)]⟩,⟨3239,[(676, 2132)]⟩,⟨3300,[(676, 2132)]⟩,⟨3333,[(676, 802)]⟩,⟨3340,[(676, 802)]⟩,⟨3356,[(676, 802)]⟩,⟨3360,[(676, 2132)]⟩,⟨3361,[(676, 2132)]⟩,⟨3363,[(676, 2132)]⟩,⟨3368,[(676, 2132)]⟩,⟨3424,[(676, 2132)]⟩,⟨3507,[(676, 2132)]⟩,⟨3554,[(676, 2132)]⟩,⟨3558,[(676, 802)]⟩,⟨3750,[(676, 2132)]⟩,⟨3890,[(676, 2132)]⟩,⟨4002,[(676, 2132)]⟩]⟩,
⟨0x81a0558000000605800000008000080060008b0200800400001a0400,[⟨421,[(676, 788)]⟩,⟨428,[(676, 788)]⟩,⟨804,[(676, 788)]⟩,⟨806,[(676, 788)]⟩,⟨820,[(676, 788)]⟩,⟨1316,[(676, 788)]⟩,⟨1317,[(676, 788)]⟩,⟨1324,[(676, 788)]⟩,⟨1380,[(676, 788)]⟩,⟨1892,[(676, 788)]⟩,⟨2150,[(676, 2146)]⟩,⟨2158,[(676, 2146)]⟩,⟨2164,[(676, 2146)]⟩,⟨2212,[(676, 2146)]⟩,⟨2213,[(676, 2146)]⟩,⟨2220,[(676, 2146)]⟩,⟨2231,[(676, 2146)]⟩,⟨2238,[(676, 2146)]⟩,⟨2284,[(676, 2146)]⟩,⟨2316,[(676, 2146)]⟩,⟨2318,[(676, 2146)]⟩,⟨2324,[(676, 2146)]⟩,⟨2325,[(676, 2146)]⟩,⟨2333,[(676, 2146)]⟩,⟨2337,[(676, 788)]⟩,⟨2338,[(676, 788)]⟩,⟨2346,[(676, 788)]⟩,⟨2353,[(676, 788)]⟩,⟨2403,[(676, 788)]⟩,⟨2444,[(676, 2146)]⟩,⟨2455,[(676, 2146)]⟩,⟨2465,[(676, 788)]⟩,⟨2724,[(676, 2146)]⟩,⟨2725,[(676, 2146)]⟩,⟨2788,[(676, 2146)]⟩,⟨2822,[(676, 2146)]⟩,⟨2836,[(676, 2146)]⟩,⟨2837,[(676, 2146)]⟩,⟨2844,[(676, 2146)]⟩,⟨2850,[(676, 788)]⟩,⟨2851,[(676, 788)]⟩,⟨2868,[(676, 788)]⟩,⟨2923,[(676, 788)]⟩,⟨2926,[(676, 788)]⟩,⟨3116,[(676, 2146)]⟩,⟨3172,[(676, 2146)]⟩,⟨3239,[(676, 2146)]⟩,⟨3300,[(676, 2146)]⟩,⟨3333,[(676, 2146)]⟩,⟨3340,[(676, 2146)]⟩,⟨3356,[(676, 2146)]⟩,⟨3360,[(676, 788)]⟩,⟨3361,[(676, 788)]⟩,⟨3363,[(676, 788)]⟩,⟨3368,[(676, 788)]⟩,⟨3424,[(676, 788)]⟩,⟨3507,[(676, 788)]⟩,⟨3554,[(676, 788)]⟩,⟨3558,[(676, 788)]⟩,⟨3750,[(676, 2146)]⟩,⟨3890,[(676, 788)]⟩,⟨4002,[(676, 788)]⟩]⟩,
⟨0x580000201e000000000000000000000003605fbdf,[⟨80,[(84, 2132)]⟩,⟨116,[(84, 2146)]⟩,⟨180,[(84, 2146)]⟩,⟨270,[(84, 2314)]⟩,⟨277,[(84, 2314)]⟩,⟨290,[(98, 2314)]⟩,⟨298,[(98, 2314)]⟩,⟨305,[(98, 2314)]⟩,⟨306,[(98, 2314)]⟩,⟨418,[(98, 2314)]⟩,⟨2150,[(84, 98)]⟩,⟨2158,[(84, 98)]⟩,⟨2164,[(84, 98)]⟩,⟨2212,[(84, 98)]⟩,⟨2213,[(84, 98)]⟩,⟨2220,[(84, 98)]⟩,⟨2231,[(84, 98)]⟩,⟨2238,[(84, 98)]⟩,⟨2284,[(84, 98)]⟩,⟨2316,[(84, 266)]⟩,⟨2318,[(84, 266)]⟩,⟨2324,[(84, 266)]⟩,⟨2325,[(84, 266)]⟩,⟨2333,[(84, 266)]⟩,⟨2337,[(98, 266)]⟩,⟨2338,[(98, 266)]⟩,⟨2346,[(98, 266)]⟩,⟨2353,[(98, 266)]⟩,⟨2403,[(98, 266)]⟩,⟨2444,[(84, 266)]⟩,⟨2455,[(84, 266)]⟩,⟨2465,[(98, 266)]⟩,⟨2580,[(84, 2132)]⟩,⟨2652,[(84, 2132)]⟩,⟨2659,[(84, 2132)]⟩,⟨2673,[(84, 2132)]⟩,⟨2724,[(84, 98)]⟩,⟨2725,[(84, 98)]⟩,⟨2788,[(84, 98)]⟩,⟨2822,[(84, 266)]⟩,⟨2836,[(84, 266)]⟩,⟨2837,[(84, 266)]⟩,⟨2844,[(84, 266)]⟩,⟨2850,[(84, 2132)]⟩,⟨2851,[(84, 2132)]⟩,⟨2868,[(84, 2132)]⟩,⟨2923,[(84, 2132)]⟩,⟨2926,[(84, 2132)]⟩,⟨3092,[(84, 2132)]⟩,⟨3116,[(84, 98)]⟩,⟨3172,[(84, 98)]⟩,⟨3214,[(84, 2132)]⟩,⟨3221,[(84, 2132)]⟩,⟨3232,[(84, 2132)]⟩,⟨3235,[(84, 2132)]⟩,⟨3239,[(84, 98)]⟩,⟨3249,[(84, 2132)]⟩,⟨3300,[(84, 98)]⟩,⟨3329,[(84, 2132)]⟩,⟨3333,[(84, 266)]⟩,⟨3336,[(84, 2132)]⟩,⟨3340,[(84, 266)]⟩,⟨3356,[(84, 266)]⟩,⟨3360,[(84, 2132)]⟩,⟨3361,[(84, 2132)]⟩,⟨3363,[(84, 2132)]⟩,⟨3368,[(84, 2132)]⟩,⟨3410,[(84, 2132)]⟩,⟨3424,[(84, 2132)]⟩,⟨3466,[(84, 2132)]⟩,⟨3473,[(84, 2132)]⟩,⟨3507,[(84, 2132)]⟩,⟨3554,[(84, 2132)]⟩,⟨3558,[(84, 2132)]⟩,⟨3750,[(84, 98)]⟩,⟨3890,[(84, 2132)]⟩,⟨3978,[(84, 2132)]⟩,⟨4002,[(84, 2132)]⟩]⟩,
⟨0x504000000008000000000400000080800000000021080100040220,[⟨85,[(672, 673)]⟩,⟨86,[(672, 674)]⟩,⟨142,[(672, 674)]⟩,⟨160,[(672, 673)]⟩,⟨163,[(672, 674)]⟩,⟨306,[(672, 675)]⟩,⟨410,[(672, 784)]⟩,⟨418,[(672, 675)]⟩,⟨533,[(672, 673)]⟩,⟨544,[(672, 674)]⟩,⟨597,[(672, 673)]⟩,⟨611,[(672, 673)]⟩,⟨619,[(672, 673)]⟩,⟨653,[(672, 673)]⟩,⟨662,[(672, 674)]⟩,⟨681,[(672, 1288)]⟩,⟨690,[(672, 784)]⟩,⟨737,[(672, 1120)]⟩,⟨768,[(672, 674)]⟩,⟨779,[(672, 673)]⟩,⟨793,[(672, 1288)]⟩,⟨848,[(672, 1121)]⟩,⟨849,[(672, 1120)]⟩,⟨867,[(672, 673)]⟩,⟨914,[(672, 784)]⟩,⟨1037,[(672, 673)]⟩,⟨1038,[(672, 674)]⟩,⟨1059,[(672, 674)]⟩,⟨1094,[(672, 674)]⟩,⟨1101,[(672, 673)]⟩,⟨1110,[(672, 674)]⟩,⟨1126,[(672, 674)]⟩,⟨1129,[(1120, 1288)]⟩,⟨1138,[(784, 1120)]⟩,⟨1166,[(672, 674)]⟩,⟨1186,[(672, 675)]⟩,⟨1187,[(672, 674)]⟩,⟨1249,[(672, 1123)]⟩,⟨1250,[(672, 1120)]⟩,⟨1274,[(1120, 1291)]⟩,⟨1280,[(672, 673)]⟩,⟨1286,[(672, 674)]⟩,⟨1298,[(672, 675)]⟩,⟨1299,[(672, 674)]⟩,⟨1305,[(784, 1123)]⟩,⟨1306,[(784, 1120)]⟩,⟨1352,[(1120, 1289)]⟩,⟨1353,[(1120, 1288)]⟩,⟨1354,[(1120, 1291)]⟩,⟨1633,[(672, 1120)]⟩,⟨1649,[(672, 1120)]⟩,⟨1686,[(672, 674)]⟩,⟨1697,[(672, 1123)]⟩,⟨1698,[(672, 1120)]⟩,⟨1705,[(672, 1123)]⟩,⟨1758,[(672, 674)]⟩,⟨1800,[(672, 1289)]⟩,⟨1801,[(672, 1288)]⟩,⟨1802,[(672, 1291)]⟩,⟨1810,[(784, 1120)]⟩,⟨2067,[(672, 674)]⟩,⟨2070,[(672, 674)]⟩,⟨2123,[(672, 673)]⟩,⟨2136,[(1120, 1289)]⟩,⟨2137,[(1120, 1288)]⟩,⟨2179,[(672, 674)]⟩,⟨2190,[(672, 674)]⟩,⟨2194,[(672, 675)]⟩,⟨2195,[(672, 674)]⟩,⟨2202,[(672, 784)]⟩,⟨2231,[(672, 674)]⟩,⟨2238,[(672, 674)]⟩,⟨2249,[(1120, 1288)]⟩,⟨2258,[(672, 784)]⟩,⟨2333,[(672, 673)]⟩,⟨2403,[(672, 673)]⟩,⟨2432,[(672, 673)]⟩,⟨2434,[(672, 675)]⟩,⟨2448,[(672, 673)]⟩,⟨2455,[(672, 674)]⟩,⟨2641,[(672, 1120)]⟩,⟨2659,[(672, 673)]⟩,⟨2673,[(672, 1120)]⟩,⟨2696,[(672, 1289)]⟩,⟨2697,[(672, 1288)]⟩,⟨2714,[(672, 784)]⟩,⟨2725,[(672, 673)]⟩,⟨2837,[(672, 673)]⟩,⟨2851,[(672, 673)]⟩,⟨2923,[(672, 673)]⟩,⟨3098,[(784, 1120)]⟩,⟨3154,[(784, 1120)]⟩,⟨3161,[(784, 1123)]⟩,⟨3203,[(672, 674)]⟩,⟨3210,[(672, 1120)]⟩,⟨3214,[(672, 674)]⟩,⟨3219,[(672, 674)]⟩,⟨3232,[(672, 673)]⟩,⟨3235,[(672, 674)]⟩,⟨3239,[(672, 674)]⟩,⟨3360,[(672, 673)]⟩,⟨3363,[(672, 674)]⟩,⟨3410,[(784, 1120)]⟩,⟨3466,[(672, 1120)]⟩,⟨3507,[(672, 674)]⟩,⟨3554,[(672, 1120)]⟩,⟨3558,[(672, 674)]⟩,⟨3673,[(784, 1123)]⟩,⟨3750,[(672, 674)]⟩,⟨3890,[(784, 1120)]⟩,⟨3978,[(672, 1120)]⟩,⟨4002,[(672, 1120)]⟩]⟩]
def gs120 : List Group := [
⟨[18, 19, 20, 21],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22]⟩,
⟨[3, 18, 19, 22],[1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21]⟩,
⟨[17, 19, 20, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21]⟩,
⟨[17, 18, 21, 22],[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20]⟩,
⟨[4, 20, 21, 22],[1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
⟨[1, 5, 6, 8, 11, 12, 14],[2, 3, 4, 7, 9, 10, 13, 15, 16, 17, 18, 19, 20, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page120 : pairedWide dictionary gs120 rs120=true := by decide +kernel
def rs126 : List WideRow := [
⟨0x900030220004100000000001108409042000002000009800c2000110,[⟨4,[(644, 652)]⟩,⟨68,[(644, 660)]⟩,⟨114,[(644, 660)]⟩,⟨132,[(644, 652)]⟩,⟨156,[(644, 660)]⟩,⟨177,[(644, 660)]⟩,⟨180,[(644, 660)]⟩,⟨306,[(644, 660)]⟩,⟨410,[(644, 660)]⟩,⟨540,[(644, 652)]⟩,⟨604,[(644, 652)]⟩,⟨618,[(644, 652)]⟩,⟨619,[(644, 652)]⟩,⟨622,[(644, 652)]⟩,⟨653,[(644, 1281)]⟩,⟨662,[(644, 770)]⟩,⟨681,[(644, 652)]⟩,⟨690,[(644, 660)]⟩,⟨716,[(644, 1092)]⟩,⟨746,[(644, 652)]⟩,⟨768,[(644, 660)]⟩,⟨772,[(644, 660)]⟩,⟨779,[(644, 1281)]⟩,⟨793,[(644, 652)]⟩,⟨810,[(644, 652)]⟩,⟨842,[(644, 1092)]⟩,⟨914,[(644, 770)]⟩,⟨1028,[(644, 652)]⟩,⟨1073,[(644, 660)]⟩,⟨1076,[(644, 660)]⟩,⟨1094,[(770, 1108)]⟩,⟨1101,[(1092, 1281)]⟩,⟨1110,[(770, 1092)]⟩,⟨1129,[(644, 652)]⟩,⟨1138,[(644, 660)]⟩,⟨1172,[(644, 668)]⟩,⟨1180,[(644, 660)]⟩,⟨1201,[(644, 660)]⟩,⟨1236,[(644, 1092)]⟩,⟨1274,[(644, 668)]⟩,⟨1280,[(644, 652)]⟩,⟨1286,[(644, 652)]⟩,⟨1291,[(770, 1116)]⟩,⟨1298,[(644, 668)]⟩,⟨1299,[(770, 1092)]⟩,⟨1306,[(644, 660)]⟩,⟨1345,[(1092, 1289)]⟩,⟨1353,[(1092, 1281)]⟩,⟨1354,[(770, 1116)]⟩,⟨1425,[(644, 1092)]⟩,⟨1612,[(644, 1092)]⟩,⟨1649,[(644, 660)]⟩,⟨1684,[(644, 1092)]⟩,⟨1705,[(644, 652)]⟩,⟨1758,[(644, 1108)]⟩,⟨1801,[(644, 1281)]⟩,⟨1802,[(770, 1116)]⟩,⟨1810,[(770, 1092)]⟩,⟨2070,[(644, 668)]⟩,⟨2123,[(1092, 1281)]⟩,⟨2131,[(1092, 1305)]⟩,⟨2136,[(644, 652)]⟩,⟨2137,[(644, 652)]⟩,⟨2158,[(644, 652)]⟩,⟨2179,[(644, 786)]⟩,⟨2194,[(644, 668)]⟩,⟨2195,[(644, 770)]⟩,⟨2202,[(644, 660)]⟩,⟨2231,[(644, 660)]⟩,⟨2238,[(644, 660)]⟩,⟨2249,[(1092, 1281)]⟩,⟨2258,[(644, 770)]⟩,⟨2284,[(644, 652)]⟩,⟨2333,[(644, 652)]⟩,⟨2432,[(644, 652)]⟩,⟨2434,[(644, 652)]⟩,⟨2448,[(644, 668)]⟩,⟨2455,[(644, 770)]⟩,⟨2634,[(644, 1092)]⟩,⟨2652,[(644, 652)]⟩,⟨2689,[(644, 1289)]⟩,⟨2697,[(644, 1281)]⟩,⟨2714,[(644, 778)]⟩,⟨2844,[(644, 652)]⟩,⟨2923,[(644, 652)]⟩,⟨2926,[(644, 652)]⟩,⟨3092,[(644, 668)]⟩,⟨3098,[(644, 660)]⟩,⟨3154,[(770, 1092)]⟩,⟨3161,[(1092, 1297)]⟩,⟨3217,[(644, 1092)]⟩,⟨3221,[(644, 1092)]⟩,⟨3249,[(644, 660)]⟩,⟨3356,[(644, 660)]⟩,⟨3410,[(770, 1092)]⟩,⟨3473,[(644, 1092)]⟩,⟨3507,[(644, 660)]⟩,⟨3890,[(644, 660)]⟩]⟩,
⟨0x203000002000000348202400000a00020000000203c001b082,[⟨4,[(532, 596)]⟩,⟨20,[(532, 596)]⟩,⟨180,[(532, 724)]⟩,⟨226,[(532, 660)]⟩,⟨401,[(532, 660)]⟩,⟨410,[(532, 546)]⟩,⟨418,[(532, 660)]⟩,⟨533,[(532, 1121)]⟩,⟨540,[(532, 1100)]⟩,⟨544,[(532, 660)]⟩,⟨597,[(532, 1057)]⟩,⟨604,[(532, 1036)]⟩,⟨611,[(532, 1057)]⟩,⟨618,[(532, 1036)]⟩,⟨622,[(532, 1036)]⟩,⟨662,[(532, 546)]⟩,⟨668,[(532, 1228)]⟩,⟨690,[(532, 546)]⟩,⟨716,[(532, 596)]⟩,⟨737,[(532, 596)]⟩,⟨746,[(532, 1164)]⟩,⟨842,[(532, 596)]⟩,⟨848,[(532, 596)]⟩,⟨849,[(532, 596)]⟩,⟨852,[(532, 596)]⟩,⟨867,[(532, 596)]⟩,⟨914,[(532, 546)]⟩,⟨1028,[(532, 596)]⟩,⟨1037,[(1036, 1121)]⟩,⟨1038,[(546, 1164)]⟩,⟨1059,[(546, 1164)]⟩,⟨1060,[(532, 596)]⟩,⟨1073,[(532, 1164)]⟩,⟨1076,[(532, 596)]⟩,⟨1101,[(1036, 1057)]⟩,⟨1129,[(1036, 1057)]⟩,⟨1166,[(546, 1036)]⟩,⟨1172,[(532, 724)]⟩,⟨1180,[(532, 1036)]⟩,⟨1186,[(532, 724)]⟩,⟨1187,[(546, 1036)]⟩,⟨1201,[(532, 1036)]⟩,⟨1236,[(532, 660)]⟩,⟨1250,[(532, 660)]⟩,⟨1345,[(532, 596)]⟩,⟨1352,[(532, 596)]⟩,⟨1353,[(532, 596)]⟩,⟨1354,[(532, 596)]⟩,⟨1425,[(532, 660)]⟩,⟨1612,[(532, 1036)]⟩,⟨1633,[(532, 1057)]⟩,⟨1649,[(532, 1057)]⟩,⟨1684,[(532, 1036)]⟩,⟨1697,[(532, 1249)]⟩,⟨1698,[(546, 1036)]⟩,⟨1758,[(532, 1164)]⟩,⟨1892,[(532, 596)]⟩,⟨2067,[(532, 674)]⟩,⟨2070,[(532, 596)]⟩,⟨2081,[(532, 660)]⟩,⟨2123,[(1036, 1057)]⟩,⟨2131,[(532, 738)]⟩,⟨2137,[(1036, 1057)]⟩,⟨2194,[(532, 546)]⟩,⟨2195,[(532, 546)]⟩,⟨2202,[(532, 546)]⟩,⟨2231,[(532, 546)]⟩,⟨2238,[(532, 546)]⟩,⟨2249,[(532, 596)]⟩,⟨2258,[(532, 546)]⟩,⟨2284,[(532, 596)]⟩,⟨2403,[(532, 596)]⟩,⟨2434,[(532, 660)]⟩,⟨2448,[(532, 660)]⟩,⟨2455,[(532, 546)]⟩,⟨2634,[(532, 1036)]⟩,⟨2641,[(532, 1057)]⟩,⟨2652,[(532, 1036)]⟩,⟨2659,[(532, 1057)]⟩,⟨2673,[(532, 1057)]⟩,⟨2714,[(532, 546)]⟩,⟨2788,[(532, 596)]⟩,⟨2923,[(532, 596)]⟩,⟨2926,[(532, 596)]⟩,⟨3092,[(532, 596)]⟩,⟨3161,[(532, 1228)]⟩,⟨3203,[(546, 1036)]⟩,⟨3210,[(546, 1036)]⟩,⟨3214,[(546, 1036)]⟩,⟨3217,[(532, 1036)]⟩,⟨3221,[(532, 1036)]⟩,⟨3232,[(532, 724)]⟩,⟨3235,[(546, 1036)]⟩,⟨3239,[(546, 1036)]⟩,⟨3249,[(532, 1036)]⟩,⟨3300,[(532, 660)]⟩,⟨3466,[(532, 660)]⟩,⟨3473,[(532, 660)]⟩,⟨3507,[(532, 660)]⟩,⟨3554,[(532, 660)]⟩,⟨3558,[(532, 660)]⟩,⟨3673,[(532, 1228)]⟩,⟨3750,[(546, 1036)]⟩,⟨3978,[(532, 660)]⟩,⟨4002,[(532, 660)]⟩]⟩,
⟨0x2080800000094c29000020c34d80472,[⟨4,[(84, 596)]⟩,⟨20,[(84, 596)]⟩,⟨68,[(84, 1108)]⟩,⟨85,[(84, 673)]⟩,⟨86,[(84, 1122)]⟩,⟨114,[(84, 1122)]⟩,⟨132,[(84, 596)]⟩,⟨142,[(98, 1164)]⟩,⟨156,[(84, 1164)]⟩,⟨160,[(84, 596)]⟩,⟨163,[(98, 1164)]⟩,⟨177,[(84, 1164)]⟩,⟨180,[(84, 596)]⟩,⟨226,[(98, 1164)]⟩,⟨290,[(84, 596)]⟩,⟨306,[(84, 596)]⟩,⟨401,[(84, 1164)]⟩,⟨418,[(84, 596)]⟩,⟨597,[(84, 161)]⟩,⟨604,[(84, 140)]⟩,⟨611,[(84, 161)]⟩,⟨618,[(84, 140)]⟩,⟨622,[(84, 140)]⟩,⟨653,[(140, 161)]⟩,⟨668,[(84, 1676)]⟩,⟨681,[(140, 161)]⟩,⟨716,[(84, 140)]⟩,⟨737,[(84, 161)]⟩,⟨746,[(84, 140)]⟩,⟨779,[(140, 161)]⟩,⟨793,[(140, 161)]⟩,⟨842,[(84, 140)]⟩,⟨849,[(84, 161)]⟩,⟨867,[(84, 161)]⟩,⟨1076,[(84, 1620)]⟩,⟨1110,[(84, 98)]⟩,⟨1138,[(84, 98)]⟩,⟨1166,[(98, 140)]⟩,⟨1172,[(84, 140)]⟩,⟨1180,[(84, 140)]⟩,⟨1186,[(84, 1620)]⟩,⟨1187,[(98, 140)]⟩,⟨1201,[(84, 140)]⟩,⟨1236,[(84, 140)]⟩,⟨1249,[(84, 1697)]⟩,⟨1250,[(98, 140)]⟩,⟨1274,[(84, 1676)]⟩,⟨1286,[(84, 1620)]⟩,⟨1291,[(140, 1697)]⟩,⟨1298,[(84, 98)]⟩,⟨1299,[(84, 98)]⟩,⟨1305,[(140, 1697)]⟩,⟨1306,[(84, 98)]⟩,⟨1354,[(84, 1676)]⟩,⟨1425,[(84, 140)]⟩,⟨1612,[(84, 596)]⟩,⟨1633,[(84, 273)]⟩,⟨1649,[(84, 1185)]⟩,⟨1684,[(84, 652)]⟩,⟨1686,[(84, 1108)]⟩,⟨1698,[(84, 1108)]⟩,⟨1705,[(140, 1185)]⟩,⟨1758,[(84, 1164)]⟩,⟨1800,[(84, 596)]⟩,⟨1801,[(84, 596)]⟩,⟨1810,[(84, 98)]⟩,⟨1892,[(84, 596)]⟩,⟨2634,[(84, 140)]⟩,⟨2641,[(84, 161)]⟩,⟨2652,[(84, 140)]⟩,⟨2659,[(84, 161)]⟩,⟨2673,[(84, 161)]⟩,⟨2689,[(84, 596)]⟩,⟨2696,[(84, 596)]⟩,⟨2697,[(84, 596)]⟩,⟨2714,[(84, 596)]⟩,⟨2725,[(84, 596)]⟩,⟨2788,[(84, 596)]⟩,⟨2837,[(84, 596)]⟩,⟨2844,[(84, 596)]⟩,⟨2851,[(84, 596)]⟩,⟨2923,[(84, 596)]⟩,⟨2926,[(84, 140)]⟩,⟨3092,[(84, 1108)]⟩,⟨3098,[(84, 98)]⟩,⟨3154,[(84, 98)]⟩,⟨3161,[(84, 1108)]⟩,⟨3203,[(84, 1108)]⟩,⟨3210,[(84, 1108)]⟩,⟨3214,[(84, 1108)]⟩,⟨3217,[(84, 140)]⟩,⟨3219,[(84, 1108)]⟩,⟨3221,[(84, 140)]⟩,⟨3232,[(84, 1108)]⟩,⟨3235,[(84, 1108)]⟩,⟨3239,[(84, 1108)]⟩,⟨3249,[(84, 140)]⟩,⟨3300,[(84, 1108)]⟩,⟨3356,[(84, 1108)]⟩,⟨3363,[(84, 1108)]⟩,⟨3410,[(84, 98)]⟩,⟨3466,[(84, 1108)]⟩,⟨3473,[(84, 140)]⟩,⟨3507,[(84, 1108)]⟩,⟨3554,[(84, 1108)]⟩,⟨3558,[(84, 1108)]⟩,⟨3673,[(84, 1620)]⟩,⟨3750,[(84, 1108)]⟩,⟨3890,[(84, 98)]⟩,⟨3978,[(84, 1620)]⟩,⟨4002,[(84, 1108)]⟩]⟩,
⟨0x105000000100092000000000000808840200020000c1001000000400,[⟨80,[(672, 676)]⟩,⟨85,[(672, 673)]⟩,⟨160,[(672, 673)]⟩,⟨180,[(672, 677)]⟩,⟨270,[(672, 676)]⟩,⟨277,[(672, 676)]⟩,⟨421,[(672, 676)]⟩,⟨428,[(672, 784)]⟩,⟨528,[(672, 676)]⟩,⟨533,[(672, 673)]⟩,⟨597,[(672, 673)]⟩,⟨611,[(672, 673)]⟩,⟨619,[(672, 673)]⟩,⟨622,[(672, 676)]⟩,⟨640,[(672, 676)]⟩,⟨653,[(672, 673)]⟩,⟨681,[(672, 1288)]⟩,⟨737,[(672, 1120)]⟩,⟨779,[(672, 673)]⟩,⟨793,[(672, 1288)]⟩,⟨804,[(672, 784)]⟩,⟨806,[(672, 676)]⟩,⟨820,[(672, 784)]⟩,⟨848,[(672, 1121)]⟩,⟨849,[(672, 1120)]⟩,⟨852,[(672, 1125)]⟩,⟨867,[(672, 673)]⟩,⟨1037,[(672, 673)]⟩,⟨1060,[(672, 677)]⟩,⟨1076,[(672, 677)]⟩,⟨1101,[(672, 673)]⟩,⟨1126,[(672, 676)]⟩,⟨1129,[(1120, 1288)]⟩,⟨1280,[(672, 673)]⟩,⟨1285,[(672, 676)]⟩,⟨1286,[(672, 676)]⟩,⟨1291,[(672, 673)]⟩,⟨1316,[(672, 677)]⟩,⟨1317,[(672, 676)]⟩,⟨1324,[(672, 784)]⟩,⟨1352,[(1120, 1289)]⟩,⟨1353,[(1120, 1288)]⟩,⟨1380,[(672, 784)]⟩,⟨1633,[(672, 1120)]⟩,⟨1649,[(672, 1120)]⟩,⟨1705,[(672, 1288)]⟩,⟨1800,[(672, 1289)]⟩,⟨1801,[(672, 1288)]⟩,⟨1892,[(672, 784)]⟩,⟨2069,[(672, 676)]⟩,⟨2070,[(672, 676)]⟩,⟨2118,[(672, 676)]⟩,⟨2123,[(672, 673)]⟩,⟨2131,[(672, 673)]⟩,⟨2136,[(1120, 1289)]⟩,⟨2137,[(1120, 1288)]⟩,⟨2150,[(672, 676)]⟩,⟨2158,[(672, 676)]⟩,⟨2164,[(672, 2128)]⟩,⟨2190,[(672, 676)]⟩,⟨2212,[(672, 677)]⟩,⟨2213,[(672, 676)]⟩,⟨2220,[(672, 2128)]⟩,⟨2231,[(672, 676)]⟩,⟨2238,[(672, 676)]⟩,⟨2249,[(1120, 1288)]⟩,⟨2284,[(672, 2128)]⟩,⟨2316,[(784, 2128)]⟩,⟨2318,[(672, 676)]⟩,⟨2324,[(672, 677)]⟩,⟨2325,[(672, 676)]⟩,⟨2333,[(784, 2129)]⟩,⟨2403,[(672, 673)]⟩,⟨2432,[(672, 673)]⟩,⟨2444,[(784, 2128)]⟩,⟨2448,[(672, 673)]⟩,⟨2455,[(672, 676)]⟩,⟨2641,[(672, 1120)]⟩,⟨2659,[(672, 673)]⟩,⟨2673,[(672, 1120)]⟩,⟨2696,[(672, 1289)]⟩,⟨2697,[(672, 1288)]⟩,⟨2724,[(672, 2128)]⟩,⟨2725,[(672, 2129)]⟩,⟨2788,[(672, 1125)]⟩,⟨2822,[(672, 676)]⟩,⟨2836,[(784, 2128)]⟩,⟨2837,[(784, 2129)]⟩,⟨2844,[(672, 1293)]⟩,⟨2851,[(672, 673)]⟩,⟨2923,[(672, 673)]⟩,⟨2926,[(672, 676)]⟩,⟨3092,[(672, 677)]⟩,⟨3116,[(672, 2128)]⟩,⟨3161,[(1120, 1288)]⟩,⟨3172,[(672, 2128)]⟩,⟨3214,[(672, 676)]⟩,⟨3221,[(672, 676)]⟩,⟨3232,[(672, 673)]⟩,⟨3239,[(672, 676)]⟩,⟨3300,[(672, 2128)]⟩,⟨3333,[(672, 676)]⟩,⟨3336,[(784, 2132)]⟩,⟨3340,[(784, 2128)]⟩,⟨3356,[(784, 2128)]⟩,⟨3360,[(672, 673)]⟩,⟨3558,[(672, 676)]⟩,⟨3750,[(672, 676)]⟩]⟩,
⟨0x520000010011200000020842800500580083028021000000044600,[⟨80,[(672, 676)]⟩,⟨86,[(672, 674)]⟩,⟨142,[(672, 674)]⟩,⟨163,[(672, 674)]⟩,⟨180,[(672, 790)]⟩,⟨270,[(672, 676)]⟩,⟨277,[(672, 676)]⟩,⟨306,[(672, 790)]⟩,⟨410,[(672, 784)]⟩,⟨418,[(672, 790)]⟩,⟨421,[(672, 676)]⟩,⟨428,[(672, 784)]⟩,⟨528,[(672, 676)]⟩,⟨544,[(672, 674)]⟩,⟨622,[(672, 676)]⟩,⟨640,[(672, 676)]⟩,⟨662,[(672, 674)]⟩,⟨690,[(672, 784)]⟩,⟨768,[(672, 674)]⟩,⟨772,[(672, 678)]⟩,⟨804,[(672, 678)]⟩,⟨806,[(672, 676)]⟩,⟨820,[(672, 784)]⟩,⟨914,[(672, 784)]⟩,⟨1038,[(672, 674)]⟩,⟨1059,[(672, 674)]⟩,⟨1076,[(784, 1126)]⟩,⟨1094,[(672, 674)]⟩,⟨1110,[(672, 674)]⟩,⟨1138,[(784, 1120)]⟩,⟨1166,[(672, 674)]⟩,⟨1186,[(672, 1120)]⟩,⟨1187,[(672, 674)]⟩,⟨1250,[(672, 1120)]⟩,⟨1285,[(672, 676)]⟩,⟨1291,[(672, 674)]⟩,⟨1298,[(784, 1120)]⟩,⟨1299,[(672, 674)]⟩,⟨1306,[(784, 1120)]⟩,⟨1316,[(672, 784)]⟩,⟨1317,[(672, 676)]⟩,⟨1324,[(672, 784)]⟩,⟨1364,[(784, 1126)]⟩,⟨1380,[(672, 784)]⟩,⟨1686,[(672, 674)]⟩,⟨1698,[(672, 1120)]⟩,⟨1758,[(672, 674)]⟩,⟨1810,[(784, 1120)]⟩,⟨1892,[(672, 784)]⟩,⟨2067,[(672, 674)]⟩,⟨2069,[(672, 676)]⟩,⟨2118,[(672, 676)]⟩,⟨2131,[(672, 674)]⟩,⟨2150,[(672, 676)]⟩,⟨2158,[(672, 676)]⟩,⟨2164,[(672, 2128)]⟩,⟨2179,[(672, 674)]⟩,⟨2194,[(672, 784)]⟩,⟨2195,[(672, 674)]⟩,⟨2202,[(672, 784)]⟩,⟨2212,[(672, 2128)]⟩,⟨2213,[(672, 676)]⟩,⟨2220,[(672, 2128)]⟩,⟨2231,[(672, 678)]⟩,⟨2238,[(672, 788)]⟩,⟨2258,[(672, 784)]⟩,⟨2284,[(672, 2128)]⟩,⟨2316,[(672, 678)]⟩,⟨2318,[(672, 676)]⟩,⟨2324,[(784, 2128)]⟩,⟨2325,[(672, 676)]⟩,⟨2333,[(672, 676)]⟩,⟨2432,[(784, 2132)]⟩,⟨2434,[(784, 2134)]⟩,⟨2444,[(784, 2128)]⟩,⟨2448,[(672, 786)]⟩,⟨2455,[(672, 678)]⟩,⟨2714,[(672, 784)]⟩,⟨2724,[(672, 2128)]⟩,⟨2725,[(672, 676)]⟩,⟨2788,[(672, 2128)]⟩,⟨2822,[(672, 676)]⟩,⟨2836,[(784, 2128)]⟩,⟨2837,[(672, 676)]⟩,⟨2844,[(784, 2128)]⟩,⟨2926,[(672, 676)]⟩,⟨3092,[(784, 1126)]⟩,⟨3098,[(784, 1120)]⟩,⟨3116,[(672, 2128)]⟩,⟨3154,[(784, 1120)]⟩,⟨3172,[(672, 2128)]⟩,⟨3203,[(672, 674)]⟩,⟨3210,[(672, 1120)]⟩,⟨3214,[(672, 1124)]⟩,⟨3219,[(672, 674)]⟩,⟨3221,[(672, 676)]⟩,⟨3232,[(672, 1122)]⟩,⟨3235,[(672, 674)]⟩,⟨3239,[(672, 678)]⟩,⟨3300,[(672, 1126)]⟩,⟨3333,[(672, 676)]⟩,⟨3336,[(784, 2132)]⟩,⟨3340,[(784, 2128)]⟩,⟨3356,[(784, 1126)]⟩,⟨3363,[(672, 674)]⟩,⟨3410,[(784, 1120)]⟩,⟨3466,[(672, 1120)]⟩,⟨3507,[(672, 674)]⟩,⟨3554,[(672, 1120)]⟩,⟨3558,[(672, 1124)]⟩,⟨3750,[(672, 1124)]⟩,⟨3890,[(784, 1120)]⟩,⟨3978,[(672, 1120)]⟩,⟨4002,[(672, 1120)]⟩]⟩,
⟨0x8002102000412000000010082800500800090241040100080000018,[⟨4,[(644, 652)]⟩,⟨116,[(644, 676)]⟩,⟨132,[(644, 652)]⟩,⟨180,[(644, 676)]⟩,⟨290,[(644, 684)]⟩,⟨298,[(644, 676)]⟩,⟨305,[(644, 676)]⟩,⟨306,[(644, 676)]⟩,⟨418,[(644, 684)]⟩,⟨421,[(644, 770)]⟩,⟨428,[(644, 676)]⟩,⟨514,[(644, 676)]⟩,⟨540,[(644, 652)]⟩,⟨604,[(644, 652)]⟩,⟨618,[(644, 652)]⟩,⟨619,[(644, 652)]⟩,⟨622,[(644, 1124)]⟩,⟨640,[(644, 676)]⟩,⟨653,[(644, 1281)]⟩,⟨668,[(644, 652)]⟩,⟨681,[(644, 652)]⟩,⟨716,[(644, 1092)]⟩,⟨746,[(644, 652)]⟩,⟨772,[(644, 802)]⟩,⟨779,[(644, 1281)]⟩,⟨793,[(644, 652)]⟩,⟨804,[(644, 770)]⟩,⟨806,[(644, 770)]⟩,⟨820,[(644, 676)]⟩,⟨842,[(644, 1092)]⟩,⟨1028,[(644, 652)]⟩,⟨1060,[(644, 684)]⟩,⟨1068,[(644, 676)]⟩,⟨1076,[(644, 676)]⟩,⟨1101,[(1092, 1281)]⟩,⟨1129,[(644, 652)]⟩,⟨1274,[(644, 652)]⟩,⟨1280,[(644, 652)]⟩,⟨1285,[(644, 802)]⟩,⟨1286,[(644, 652)]⟩,⟨1305,[(644, 652)]⟩,⟨1316,[(644, 684)]⟩,⟨1317,[(644, 770)]⟩,⟨1324,[(644, 676)]⟩,⟨1345,[(1092, 1289)]⟩,⟨1353,[(1092, 1281)]⟩,⟨1380,[(644, 770)]⟩,⟨1612,[(644, 1092)]⟩,⟨1705,[(644, 652)]⟩,⟨1758,[(644, 652)]⟩,⟨1801,[(644, 1281)]⟩,⟨1892,[(644, 770)]⟩,⟨2118,[(644, 2146)]⟩,⟨2123,[(1092, 1281)]⟩,⟨2136,[(644, 652)]⟩,⟨2137,[(644, 652)]⟩,⟨2150,[(644, 2114)]⟩,⟨2158,[(644, 2122)]⟩,⟨2164,[(644, 676)]⟩,⟨2212,[(644, 684)]⟩,⟨2213,[(644, 2114)]⟩,⟨2220,[(644, 676)]⟩,⟨2231,[(644, 676)]⟩,⟨2238,[(644, 676)]⟩,⟨2249,[(1092, 1281)]⟩,⟨2284,[(644, 2122)]⟩,⟨2333,[(644, 652)]⟩,⟨2337,[(770, 2114)]⟩,⟨2338,[(644, 684)]⟩,⟨2346,[(644, 676)]⟩,⟨2353,[(644, 676)]⟩,⟨2403,[(770, 2114)]⟩,⟨2432,[(644, 652)]⟩,⟨2434,[(644, 652)]⟩,⟨2465,[(770, 2114)]⟩,⟨2634,[(644, 1092)]⟩,⟨2652,[(644, 652)]⟩,⟨2673,[(644, 676)]⟩,⟨2689,[(644, 1289)]⟩,⟨2697,[(644, 1281)]⟩,⟨2714,[(644, 652)]⟩,⟨2724,[(644, 2114)]⟩,⟨2725,[(644, 1321)]⟩,⟨2788,[(644, 1132)]⟩,⟨2844,[(644, 652)]⟩,⟨2850,[(770, 2114)]⟩,⟨2851,[(644, 1321)]⟩,⟨2868,[(644, 676)]⟩,⟨2923,[(770, 2122)]⟩,⟨2926,[(644, 1124)]⟩,⟨3116,[(644, 676)]⟩,⟨3161,[(644, 652)]⟩,⟨3172,[(644, 2114)]⟩,⟨3232,[(644, 684)]⟩,⟨3239,[(644, 2114)]⟩,⟨3249,[(644, 676)]⟩,⟨3300,[(644, 2114)]⟩,⟨3329,[(770, 2146)]⟩,⟨3360,[(644, 684)]⟩,⟨3361,[(770, 2114)]⟩,⟨3363,[(770, 2114)]⟩,⟨3368,[(644, 676)]⟩,⟨3424,[(770, 2114)]⟩,⟨3507,[(644, 676)]⟩,⟨3554,[(770, 2114)]⟩,⟨3673,[(644, 652)]⟩,⟨3750,[(644, 2114)]⟩,⟨3890,[(644, 676)]⟩,⟨3978,[(770, 2154)]⟩,⟨4002,[(770, 2114)]⟩]⟩]
def gs126 : List Group := [
⟨[2, 5, 7, 9, 11, 13, 15],[1, 3, 4, 6, 8, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22]⟩,
⟨[3, 6, 7, 10, 12, 13, 16],[1, 2, 4, 5, 8, 9, 11, 14, 15, 17, 18, 19, 20, 21, 22]⟩,
⟨[4, 8, 9, 10, 14, 15, 16],[1, 2, 3, 5, 6, 7, 11, 12, 13, 17, 18, 19, 20, 21, 22]⟩,
⟨[1, 5, 6, 8, 17, 18, 20],[2, 3, 4, 7, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22]⟩,
⟨[1, 11, 12, 14, 17, 18, 20],[2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 19, 21, 22]⟩,
⟨[2, 5, 7, 9, 17, 19, 21],[1, 3, 4, 6, 8, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page126 : pairedWide dictionary gs126 rs126=true := by decide +kernel
def rs132 : List WideRow := [
⟨0x800212200040a000000000410040080100009140000100083220910,[⟨4,[(644, 660)]⟩,⟨68,[(644, 660)]⟩,⟨114,[(644, 660)]⟩,⟨116,[(644, 676)]⟩,⟨156,[(644, 660)]⟩,⟨177,[(644, 660)]⟩,⟨298,[(644, 676)]⟩,⟨305,[(644, 676)]⟩,⟨410,[(644, 660)]⟩,⟨418,[(644, 818)]⟩,⟨421,[(644, 770)]⟩,⟨428,[(644, 676)]⟩,⟨514,[(644, 676)]⟩,⟨622,[(644, 676)]⟩,⟨640,[(644, 676)]⟩,⟨662,[(644, 770)]⟩,⟨668,[(644, 660)]⟩,⟨690,[(644, 660)]⟩,⟨768,[(644, 660)]⟩,⟨772,[(644, 660)]⟩,⟨804,[(644, 692)]⟩,⟨806,[(644, 770)]⟩,⟨810,[(644, 676)]⟩,⟨820,[(644, 676)]⟩,⟨914,[(644, 770)]⟩,⟨1068,[(644, 676)]⟩,⟨1073,[(644, 660)]⟩,⟨1094,[(770, 1108)]⟩,⟨1110,[(770, 1092)]⟩,⟨1126,[(770, 1140)]⟩,⟨1138,[(644, 660)]⟩,⟨1172,[(644, 1092)]⟩,⟨1180,[(644, 660)]⟩,⟨1201,[(644, 660)]⟩,⟨1236,[(644, 1092)]⟩,⟨1274,[(644, 660)]⟩,⟨1285,[(644, 802)]⟩,⟨1286,[(644, 802)]⟩,⟨1298,[(770, 1092)]⟩,⟨1299,[(770, 1092)]⟩,⟨1305,[(644, 660)]⟩,⟨1306,[(644, 660)]⟩,⟨1316,[(644, 770)]⟩,⟨1317,[(644, 770)]⟩,⟨1324,[(644, 676)]⟩,⟨1364,[(644, 818)]⟩,⟨1380,[(644, 770)]⟩,⟨1425,[(644, 1092)]⟩,⟨1649,[(644, 660)]⟩,⟨1684,[(644, 1092)]⟩,⟨1758,[(644, 660)]⟩,⟨1810,[(770, 1092)]⟩,⟨1892,[(644, 770)]⟩,⟨2070,[(644, 2162)]⟩,⟨2081,[(644, 692)]⟩,⟨2118,[(644, 2146)]⟩,⟨2150,[(644, 2114)]⟩,⟨2158,[(644, 676)]⟩,⟨2164,[(644, 676)]⟩,⟨2179,[(644, 786)]⟩,⟨2194,[(644, 770)]⟩,⟨2195,[(644, 770)]⟩,⟨2202,[(644, 660)]⟩,⟨2212,[(644, 2114)]⟩,⟨2213,[(644, 2114)]⟩,⟨2220,[(644, 676)]⟩,⟨2231,[(644, 802)]⟩,⟨2238,[(644, 692)]⟩,⟨2258,[(644, 770)]⟩,⟨2284,[(644, 676)]⟩,⟨2337,[(644, 692)]⟩,⟨2338,[(770, 2114)]⟩,⟨2346,[(644, 676)]⟩,⟨2353,[(644, 676)]⟩,⟨2403,[(770, 2114)]⟩,⟨2432,[(770, 2146)]⟩,⟨2434,[(644, 786)]⟩,⟨2448,[(770, 2162)]⟩,⟨2455,[(644, 770)]⟩,⟨2465,[(770, 2114)]⟩,⟨2673,[(644, 676)]⟩,⟨2714,[(644, 660)]⟩,⟨2724,[(644, 2114)]⟩,⟨2725,[(644, 2114)]⟩,⟨2788,[(644, 2114)]⟩,⟨2850,[(770, 2114)]⟩,⟨2851,[(770, 2114)]⟩,⟨2868,[(644, 676)]⟩,⟨2923,[(644, 676)]⟩,⟨2926,[(644, 676)]⟩,⟨3092,[(644, 2162)]⟩,⟨3098,[(644, 660)]⟩,⟨3116,[(644, 676)]⟩,⟨3154,[(770, 1092)]⟩,⟨3161,[(644, 660)]⟩,⟨3172,[(644, 2114)]⟩,⟨3217,[(644, 1092)]⟩,⟨3221,[(644, 1092)]⟩,⟨3232,[(644, 1140)]⟩,⟨3239,[(644, 2114)]⟩,⟨3249,[(644, 1124)]⟩,⟨3300,[(644, 1140)]⟩,⟨3329,[(770, 2146)]⟩,⟨3356,[(644, 660)]⟩,⟨3360,[(770, 2114)]⟩,⟨3361,[(770, 2114)]⟩,⟨3363,[(770, 1140)]⟩,⟨3368,[(644, 676)]⟩,⟨3410,[(770, 1092)]⟩,⟨3424,[(770, 2114)]⟩,⟨3473,[(644, 1092)]⟩,⟨3507,[(770, 2130)]⟩,⟨3554,[(770, 2114)]⟩,⟨3673,[(644, 660)]⟩,⟨3750,[(644, 2114)]⟩,⟨3890,[(770, 1124)]⟩,⟨4002,[(770, 2114)]⟩]⟩,
⟨0x10005000310000000000004c10000000200004c20080021280d80082,[⟨4,[(532, 596)]⟩,⟨20,[(532, 596)]⟩,⟨290,[(532, 852)]⟩,⟨306,[(532, 852)]⟩,⟨418,[(532, 788)]⟩,⟨421,[(532, 546)]⟩,⟨428,[(532, 546)]⟩,⟨514,[(532, 788)]⟩,⟨528,[(532, 788)]⟩,⟨533,[(532, 1121)]⟩,⟨540,[(532, 1100)]⟩,⟨597,[(532, 1057)]⟩,⟨604,[(532, 1036)]⟩,⟨611,[(532, 1057)]⟩,⟨618,[(532, 1036)]⟩,⟨622,[(532, 866)]⟩,⟨716,[(532, 596)]⟩,⟨737,[(532, 596)]⟩,⟨746,[(532, 596)]⟩,⟨804,[(532, 546)]⟩,⟨806,[(532, 546)]⟩,⟨810,[(532, 1356)]⟩,⟨820,[(532, 546)]⟩,⟨842,[(532, 596)]⟩,⟨848,[(532, 596)]⟩,⟨849,[(532, 596)]⟩,⟨867,[(532, 1313)]⟩,⟨1028,[(532, 596)]⟩,⟨1037,[(1036, 1121)]⟩,⟨1060,[(532, 596)]⟩,⟨1068,[(532, 802)]⟩,⟨1076,[(532, 596)]⟩,⟨1101,[(1036, 1057)]⟩,⟨1129,[(1036, 1057)]⟩,⟨1249,[(532, 596)]⟩,⟨1274,[(532, 596)]⟩,⟨1286,[(532, 852)]⟩,⟨1316,[(532, 546)]⟩,⟨1317,[(532, 546)]⟩,⟨1324,[(532, 546)]⟩,⟨1345,[(532, 596)]⟩,⟨1352,[(532, 596)]⟩,⟨1353,[(532, 596)]⟩,⟨1354,[(532, 596)]⟩,⟨1364,[(532, 788)]⟩,⟨1380,[(532, 546)]⟩,⟨1612,[(532, 1036)]⟩,⟨1633,[(532, 1057)]⟩,⟨1649,[(532, 1057)]⟩,⟨1758,[(532, 596)]⟩,⟨1892,[(532, 610)]⟩,⟨2069,[(532, 2314)]⟩,⟨2070,[(532, 596)]⟩,⟨2081,[(546, 2314)]⟩,⟨2123,[(1036, 1057)]⟩,⟨2137,[(1036, 1057)]⟩,⟨2249,[(532, 596)]⟩,⟨2284,[(532, 596)]⟩,⟨2316,[(532, 2058)]⟩,⟨2318,[(532, 2058)]⟩,⟨2324,[(532, 852)]⟩,⟨2325,[(532, 2058)]⟩,⟨2333,[(532, 2058)]⟩,⟨2337,[(546, 2058)]⟩,⟨2338,[(532, 852)]⟩,⟨2346,[(546, 2058)]⟩,⟨2353,[(546, 2058)]⟩,⟨2403,[(546, 2122)]⟩,⟨2432,[(532, 788)]⟩,⟨2434,[(532, 788)]⟩,⟨2444,[(532, 788)]⟩,⟨2448,[(532, 788)]⟩,⟨2455,[(532, 788)]⟩,⟨2465,[(532, 788)]⟩,⟨2580,[(532, 2314)]⟩,⟨2634,[(532, 1036)]⟩,⟨2641,[(532, 1057)]⟩,⟨2652,[(532, 1036)]⟩,⟨2659,[(532, 1057)]⟩,⟨2673,[(532, 1057)]⟩,⟨2788,[(532, 596)]⟩,⟨2822,[(532, 2058)]⟩,⟨2836,[(532, 2058)]⟩,⟨2837,[(532, 1377)]⟩,⟨2844,[(532, 1356)]⟩,⟨2850,[(546, 2058)]⟩,⟨2851,[(532, 1377)]⟩,⟨2923,[(546, 2122)]⟩,⟨2926,[(532, 1292)]⟩,⟨3092,[(532, 596)]⟩,⟨3161,[(1036, 1057)]⟩,⟨3333,[(532, 2058)]⟩,⟨3340,[(532, 2058)]⟩,⟨3356,[(532, 2058)]⟩,⟨3360,[(532, 852)]⟩,⟨3361,[(546, 2058)]⟩,⟨3363,[(546, 2058)]⟩,⟨3368,[(546, 2058)]⟩,⟨3410,[(532, 788)]⟩,⟨3424,[(532, 788)]⟩,⟨3466,[(532, 788)]⟩,⟨3473,[(532, 788)]⟩,⟨3507,[(532, 788)]⟩,⟨3554,[(532, 788)]⟩,⟨3558,[(532, 788)]⟩,⟨3890,[(546, 2058)]⟩,⟨3978,[(532, 788)]⟩,⟨4002,[(532, 788)]⟩]⟩,
⟨0x50203100000500000100002c0000200000301000800e88f9b006,[⟨4,[(532, 660)]⟩,⟨180,[(532, 930)]⟩,⟨226,[(532, 660)]⟩,⟨306,[(532, 930)]⟩,⟨401,[(532, 660)]⟩,⟨410,[(532, 660)]⟩,⟨421,[(532, 674)]⟩,⟨428,[(532, 674)]⟩,⟨514,[(532, 788)]⟩,⟨528,[(532, 788)]⟩,⟨544,[(532, 660)]⟩,⟨662,[(532, 546)]⟩,⟨690,[(532, 546)]⟩,⟨746,[(532, 660)]⟩,⟨772,[(532, 916)]⟩,⟨804,[(532, 546)]⟩,⟨806,[(532, 546)]⟩,⟨820,[(532, 546)]⟩,⟨852,[(532, 788)]⟩,⟨867,[(532, 788)]⟩,⟨914,[(532, 660)]⟩,⟨1038,[(546, 1164)]⟩,⟨1059,[(546, 1164)]⟩,⟨1060,[(532, 802)]⟩,⟨1068,[(532, 802)]⟩,⟨1073,[(532, 1164)]⟩,⟨1076,[(532, 802)]⟩,⟨1166,[(546, 1036)]⟩,⟨1172,[(532, 1036)]⟩,⟨1180,[(532, 1036)]⟩,⟨1186,[(546, 1036)]⟩,⟨1187,[(546, 1036)]⟩,⟨1201,[(532, 1036)]⟩,⟨1236,[(532, 660)]⟩,⟨1249,[(532, 660)]⟩,⟨1250,[(532, 660)]⟩,⟨1274,[(532, 660)]⟩,⟨1286,[(546, 1420)]⟩,⟨1316,[(532, 546)]⟩,⟨1317,[(532, 546)]⟩,⟨1324,[(532, 546)]⟩,⟨1364,[(532, 788)]⟩,⟨1380,[(532, 546)]⟩,⟨1425,[(532, 660)]⟩,⟨1684,[(532, 1036)]⟩,⟨1698,[(546, 1036)]⟩,⟨1758,[(532, 660)]⟩,⟨1892,[(532, 546)]⟩,⟨2067,[(532, 674)]⟩,⟨2069,[(532, 2314)]⟩,⟨2070,[(532, 674)]⟩,⟨2081,[(532, 660)]⟩,⟨2190,[(532, 2442)]⟩,⟨2194,[(532, 546)]⟩,⟨2195,[(532, 546)]⟩,⟨2202,[(532, 546)]⟩,⟨2231,[(532, 546)]⟩,⟨2238,[(532, 546)]⟩,⟨2258,[(532, 546)]⟩,⟨2316,[(532, 916)]⟩,⟨2318,[(532, 2058)]⟩,⟨2324,[(532, 2058)]⟩,⟨2325,[(532, 2058)]⟩,⟨2333,[(532, 2058)]⟩,⟨2337,[(532, 916)]⟩,⟨2338,[(546, 2058)]⟩,⟨2346,[(546, 2058)]⟩,⟨2353,[(546, 2058)]⟩,⟨2403,[(532, 788)]⟩,⟨2432,[(532, 788)]⟩,⟨2444,[(532, 788)]⟩,⟨2455,[(532, 802)]⟩,⟨2465,[(532, 788)]⟩,⟨2580,[(532, 2314)]⟩,⟨2714,[(532, 546)]⟩,⟨2822,[(532, 2058)]⟩,⟨2836,[(532, 2058)]⟩,⟨2837,[(532, 2058)]⟩,⟨2844,[(532, 2058)]⟩,⟨2850,[(546, 2058)]⟩,⟨2851,[(546, 2058)]⟩,⟨2923,[(532, 788)]⟩,⟨2926,[(532, 788)]⟩,⟨3092,[(532, 1164)]⟩,⟨3203,[(546, 1036)]⟩,⟨3210,[(546, 1036)]⟩,⟨3214,[(532, 2442)]⟩,⟨3217,[(532, 1036)]⟩,⟨3221,[(532, 1036)]⟩,⟨3232,[(546, 2442)]⟩,⟨3235,[(546, 1036)]⟩,⟨3239,[(546, 1036)]⟩,⟨3249,[(532, 1036)]⟩,⟨3300,[(532, 660)]⟩,⟨3333,[(532, 2058)]⟩,⟨3340,[(532, 2058)]⟩,⟨3356,[(532, 1420)]⟩,⟨3360,[(546, 2058)]⟩,⟨3361,[(546, 2058)]⟩,⟨3363,[(546, 1420)]⟩,⟨3368,[(546, 2058)]⟩,⟨3410,[(532, 788)]⟩,⟨3424,[(532, 788)]⟩,⟨3466,[(546, 1292)]⟩,⟨3473,[(532, 1292)]⟩,⟨3507,[(546, 2186)]⟩,⟨3554,[(532, 916)]⟩,⟨3558,[(532, 916)]⟩,⟨3750,[(546, 1036)]⟩,⟨3890,[(546, 2058)]⟩,⟨3978,[(546, 1292)]⟩,⟨4002,[(546, 1292)]⟩]⟩,
⟨0x201a0000000000000008000820c3605b35a,[⟨4,[(84, 596)]⟩,⟨20,[(84, 596)]⟩,⟨80,[(84, 2132)]⟩,⟨85,[(84, 673)]⟩,⟨116,[(84, 2146)]⟩,⟨132,[(84, 596)]⟩,⟨160,[(84, 596)]⟩,⟨180,[(84, 596)]⟩,⟨270,[(84, 2314)]⟩,⟨277,[(84, 2314)]⟩,⟨290,[(84, 596)]⟩,⟨298,[(98, 2314)]⟩,⟨305,[(98, 2314)]⟩,⟨306,[(84, 596)]⟩,⟨418,[(84, 596)]⟩,⟨597,[(84, 161)]⟩,⟨604,[(84, 140)]⟩,⟨611,[(84, 161)]⟩,⟨618,[(84, 140)]⟩,⟨622,[(84, 140)]⟩,⟨653,[(140, 161)]⟩,⟨681,[(140, 161)]⟩,⟨716,[(84, 140)]⟩,⟨737,[(84, 161)]⟩,⟨746,[(84, 140)]⟩,⟨779,[(140, 161)]⟩,⟨793,[(140, 161)]⟩,⟨810,[(98, 2826)]⟩,⟨842,[(84, 140)]⟩,⟨849,[(84, 161)]⟩,⟨852,[(84, 2826)]⟩,⟨867,[(84, 161)]⟩,⟨1612,[(84, 140)]⟩,⟨1633,[(84, 161)]⟩,⟨1649,[(84, 161)]⟩,⟨1697,[(84, 596)]⟩,⟨1705,[(84, 596)]⟩,⟨1758,[(84, 140)]⟩,⟨1800,[(84, 596)]⟩,⟨1801,[(84, 596)]⟩,⟨1802,[(84, 596)]⟩,⟨1892,[(84, 596)]⟩,⟨2070,[(84, 2644)]⟩,⟨2150,[(84, 98)]⟩,⟨2158,[(84, 98)]⟩,⟨2164,[(84, 98)]⟩,⟨2212,[(84, 98)]⟩,⟨2213,[(84, 98)]⟩,⟨2220,[(84, 98)]⟩,⟨2231,[(84, 98)]⟩,⟨2238,[(84, 98)]⟩,⟨2284,[(84, 98)]⟩,⟨2316,[(84, 266)]⟩,⟨2318,[(84, 266)]⟩,⟨2324,[(84, 266)]⟩,⟨2325,[(84, 266)]⟩,⟨2333,[(84, 266)]⟩,⟨2337,[(98, 266)]⟩,⟨2338,[(84, 2644)]⟩,⟨2346,[(98, 266)]⟩,⟨2353,[(98, 266)]⟩,⟨2403,[(84, 2721)]⟩,⟨2432,[(84, 2644)]⟩,⟨2434,[(84, 2644)]⟩,⟨2444,[(84, 266)]⟩,⟨2448,[(84, 2644)]⟩,⟨2455,[(84, 266)]⟩,⟨2465,[(98, 266)]⟩,⟨2580,[(84, 2132)]⟩,⟨2634,[(84, 140)]⟩,⟨2641,[(84, 596)]⟩,⟨2652,[(84, 2188)]⟩,⟨2659,[(84, 2209)]⟩,⟨2673,[(84, 2209)]⟩,⟨2689,[(84, 596)]⟩,⟨2696,[(84, 596)]⟩,⟨2697,[(84, 596)]⟩,⟨2714,[(84, 596)]⟩,⟨2724,[(84, 98)]⟩,⟨2725,[(84, 610)]⟩,⟨2788,[(84, 610)]⟩,⟨2822,[(84, 778)]⟩,⟨2836,[(84, 778)]⟩,⟨2837,[(84, 778)]⟩,⟨2844,[(84, 778)]⟩,⟨2850,[(84, 2132)]⟩,⟨2851,[(98, 778)]⟩,⟨2868,[(84, 2132)]⟩,⟨2923,[(98, 778)]⟩,⟨2926,[(84, 2188)]⟩,⟨3092,[(84, 2132)]⟩,⟨3116,[(84, 98)]⟩,⟨3172,[(84, 98)]⟩,⟨3214,[(84, 2132)]⟩,⟨3221,[(84, 2132)]⟩,⟨3232,[(84, 2132)]⟩,⟨3235,[(84, 2132)]⟩,⟨3239,[(84, 98)]⟩,⟨3249,[(84, 2132)]⟩,⟨3300,[(84, 98)]⟩,⟨3329,[(84, 2132)]⟩,⟨3333,[(84, 266)]⟩,⟨3336,[(84, 2132)]⟩,⟨3340,[(84, 266)]⟩,⟨3356,[(84, 266)]⟩,⟨3360,[(84, 2132)]⟩,⟨3361,[(84, 2132)]⟩,⟨3363,[(84, 2132)]⟩,⟨3368,[(84, 2132)]⟩,⟨3410,[(84, 2132)]⟩,⟨3424,[(84, 2132)]⟩,⟨3466,[(84, 2132)]⟩,⟨3473,[(84, 2132)]⟩,⟨3507,[(84, 2132)]⟩,⟨3554,[(84, 2132)]⟩,⟨3558,[(84, 2132)]⟩,⟨3673,[(84, 596)]⟩,⟨3750,[(84, 98)]⟩,⟨3890,[(84, 2132)]⟩,⟨3978,[(84, 2644)]⟩,⟨4002,[(84, 2132)]⟩]⟩,
⟨0x800800000080000001200004048a0014c000000000340048d6,[⟨4,[(84, 1108)]⟩,⟨68,[(84, 1108)]⟩,⟨80,[(84, 2132)]⟩,⟨86,[(84, 1122)]⟩,⟨114,[(84, 1122)]⟩,⟨116,[(84, 2146)]⟩,⟨142,[(98, 1164)]⟩,⟨156,[(84, 1164)]⟩,⟨163,[(98, 1164)]⟩,⟨177,[(84, 1164)]⟩,⟨180,[(84, 1164)]⟩,⟨226,[(98, 1164)]⟩,⟨270,[(84, 2314)]⟩,⟨277,[(84, 2314)]⟩,⟨290,[(98, 2314)]⟩,⟨298,[(98, 2314)]⟩,⟨305,[(98, 2314)]⟩,⟨306,[(84, 1122)]⟩,⟨401,[(84, 1164)]⟩,⟨418,[(98, 1164)]⟩,⟨1076,[(84, 3170)]⟩,⟨1110,[(84, 98)]⟩,⟨1126,[(84, 3170)]⟩,⟨1138,[(84, 98)]⟩,⟨1166,[(98, 140)]⟩,⟨1172,[(84, 140)]⟩,⟨1180,[(84, 140)]⟩,⟨1186,[(98, 140)]⟩,⟨1187,[(98, 140)]⟩,⟨1201,[(84, 140)]⟩,⟨1236,[(84, 140)]⟩,⟨1250,[(98, 140)]⟩,⟨1286,[(84, 3338)]⟩,⟨1298,[(84, 98)]⟩,⟨1299,[(84, 98)]⟩,⟨1306,[(84, 98)]⟩,⟨1364,[(84, 3338)]⟩,⟨1425,[(84, 140)]⟩,⟨1649,[(84, 1108)]⟩,⟨1684,[(84, 140)]⟩,⟨1686,[(84, 1108)]⟩,⟨1697,[(84, 1108)]⟩,⟨1698,[(84, 1108)]⟩,⟨1705,[(84, 1108)]⟩,⟨1758,[(84, 1108)]⟩,⟨1802,[(84, 1108)]⟩,⟨1810,[(84, 98)]⟩,⟨2070,[(84, 3170)]⟩,⟨2081,[(84, 3156)]⟩,⟨2150,[(84, 98)]⟩,⟨2158,[(84, 98)]⟩,⟨2164,[(84, 98)]⟩,⟨2190,[(98, 3212)]⟩,⟨2212,[(84, 98)]⟩,⟨2213,[(84, 98)]⟩,⟨2220,[(84, 98)]⟩,⟨2231,[(84, 98)]⟩,⟨2238,[(84, 98)]⟩,⟨2284,[(84, 98)]⟩,⟨2316,[(84, 266)]⟩,⟨2318,[(84, 266)]⟩,⟨2324,[(84, 266)]⟩,⟨2325,[(84, 266)]⟩,⟨2333,[(84, 266)]⟩,⟨2337,[(84, 3156)]⟩,⟨2338,[(98, 266)]⟩,⟨2346,[(98, 266)]⟩,⟨2353,[(98, 266)]⟩,⟨2403,[(98, 266)]⟩,⟨2434,[(98, 3212)]⟩,⟨2444,[(84, 266)]⟩,⟨2448,[(84, 3212)]⟩,⟨2455,[(84, 266)]⟩,⟨2465,[(98, 266)]⟩,⟨2580,[(84, 2132)]⟩,⟨2652,[(84, 2132)]⟩,⟨2659,[(84, 2132)]⟩,⟨2673,[(84, 2132)]⟩,⟨2724,[(84, 98)]⟩,⟨2725,[(84, 98)]⟩,⟨2788,[(84, 98)]⟩,⟨2822,[(84, 266)]⟩,⟨2836,[(84, 266)]⟩,⟨2837,[(84, 266)]⟩,⟨2844,[(84, 266)]⟩,⟨2850,[(84, 2132)]⟩,⟨2851,[(84, 2132)]⟩,⟨2868,[(84, 2132)]⟩,⟨2923,[(84, 2132)]⟩,⟨2926,[(84, 2132)]⟩,⟨3098,[(84, 1108)]⟩,⟨3116,[(84, 1122)]⟩,⟨3154,[(84, 1108)]⟩,⟨3161,[(84, 1108)]⟩,⟨3172,[(84, 1122)]⟩,⟨3203,[(84, 1108)]⟩,⟨3210,[(84, 1108)]⟩,⟨3214,[(98, 2188)]⟩,⟨3217,[(84, 140)]⟩,⟨3219,[(84, 1108)]⟩,⟨3221,[(84, 2188)]⟩,⟨3235,[(98, 2188)]⟩,⟨3239,[(84, 1122)]⟩,⟨3249,[(84, 2188)]⟩,⟨3300,[(84, 1122)]⟩,⟨3329,[(84, 2132)]⟩,⟨3333,[(84, 273)]⟩,⟨3336,[(84, 2132)]⟩,⟨3340,[(84, 273)]⟩,⟨3356,[(84, 1290)]⟩,⟨3360,[(84, 2132)]⟩,⟨3361,[(84, 2132)]⟩,⟨3363,[(98, 1290)]⟩,⟨3368,[(84, 2132)]⟩,⟨3410,[(84, 2146)]⟩,⟨3424,[(84, 2132)]⟩,⟨3466,[(98, 2188)]⟩,⟨3473,[(84, 2188)]⟩,⟨3507,[(98, 1290)]⟩,⟨3554,[(98, 1290)]⟩,⟨3558,[(98, 2188)]⟩,⟨3673,[(84, 1108)]⟩,⟨3750,[(84, 1122)]⟩,⟨3890,[(84, 2146)]⟩,⟨3978,[(84, 3156)]⟩,⟨4002,[(84, 3156)]⟩]⟩,
⟨0x500000010009200000020400000080800082000021000000040600,[⟨80,[(672, 676)]⟩,⟨85,[(672, 673)]⟩,⟨86,[(672, 674)]⟩,⟨142,[(672, 674)]⟩,⟨160,[(672, 673)]⟩,⟨163,[(672, 674)]⟩,⟨180,[(672, 677)]⟩,⟨270,[(672, 676)]⟩,⟨277,[(672, 676)]⟩,⟨306,[(672, 675)]⟩,⟨410,[(672, 784)]⟩,⟨418,[(672, 675)]⟩,⟨421,[(672, 676)]⟩,⟨428,[(672, 784)]⟩,⟨528,[(672, 676)]⟩,⟨533,[(672, 673)]⟩,⟨544,[(672, 674)]⟩,⟨597,[(672, 673)]⟩,⟨611,[(672, 673)]⟩,⟨619,[(672, 673)]⟩,⟨622,[(672, 676)]⟩,⟨640,[(672, 676)]⟩,⟨653,[(672, 673)]⟩,⟨662,[(672, 674)]⟩,⟨681,[(672, 1288)]⟩,⟨690,[(672, 784)]⟩,⟨737,[(672, 1120)]⟩,⟨768,[(672, 674)]⟩,⟨772,[(672, 678)]⟩,⟨779,[(672, 673)]⟩,⟨793,[(672, 1288)]⟩,⟨804,[(672, 678)]⟩,⟨806,[(672, 676)]⟩,⟨820,[(672, 784)]⟩,⟨848,[(672, 1121)]⟩,⟨849,[(672, 1120)]⟩,⟨852,[(672, 1125)]⟩,⟨867,[(672, 673)]⟩,⟨914,[(672, 784)]⟩,⟨1037,[(672, 673)]⟩,⟨1038,[(672, 674)]⟩,⟨1059,[(672, 674)]⟩,⟨1060,[(672, 677)]⟩,⟨1076,[(672, 677)]⟩,⟨1094,[(672, 674)]⟩,⟨1101,[(672, 673)]⟩,⟨1110,[(672, 674)]⟩,⟨1129,[(1120, 1288)]⟩,⟨1138,[(784, 1120)]⟩,⟨1166,[(672, 674)]⟩,⟨1186,[(672, 675)]⟩,⟨1187,[(672, 674)]⟩,⟨1249,[(672, 1123)]⟩,⟨1250,[(672, 1120)]⟩,⟨1274,[(1120, 1291)]⟩,⟨1280,[(672, 673)]⟩,⟨1285,[(672, 676)]⟩,⟨1286,[(672, 679)]⟩,⟨1298,[(672, 675)]⟩,⟨1299,[(672, 674)]⟩,⟨1305,[(784, 1123)]⟩,⟨1306,[(784, 1120)]⟩,⟨1316,[(672, 677)]⟩,⟨1317,[(672, 676)]⟩,⟨1324,[(672, 784)]⟩,⟨1352,[(1120, 1289)]⟩,⟨1353,[(1120, 1288)]⟩,⟨1354,[(1120, 1291)]⟩,⟨1364,[(784, 1126)]⟩,⟨1380,[(672, 784)]⟩,⟨1633,[(672, 1120)]⟩,⟨1649,[(672, 1120)]⟩,⟨1686,[(672, 674)]⟩,⟨1697,[(672, 1123)]⟩,⟨1698,[(672, 1120)]⟩,⟨1705,[(672, 1123)]⟩,⟨1758,[(672, 674)]⟩,⟨1800,[(672, 1289)]⟩,⟨1801,[(672, 1288)]⟩,⟨1802,[(672, 1291)]⟩,⟨1810,[(784, 1120)]⟩,⟨1892,[(672, 784)]⟩,⟨2067,[(672, 674)]⟩,⟨2069,[(672, 676)]⟩,⟨2070,[(672, 679)]⟩,⟨2118,[(672, 676)]⟩,⟨2123,[(672, 673)]⟩,⟨2136,[(1120, 1289)]⟩,⟨2137,[(1120, 1288)]⟩,⟨2150,[(672, 676)]⟩,⟨2158,[(672, 676)]⟩,⟨2164,[(672, 2128)]⟩,⟨2179,[(672, 674)]⟩,⟨2194,[(672, 675)]⟩,⟨2195,[(672, 674)]⟩,⟨2202,[(672, 784)]⟩,⟨2212,[(672, 677)]⟩,⟨2213,[(672, 676)]⟩,⟨2220,[(672, 2128)]⟩,⟨2231,[(672, 678)]⟩,⟨2238,[(672, 788)]⟩,⟨2249,[(1120, 1288)]⟩,⟨2258,[(672, 784)]⟩,⟨2284,[(672, 2128)]⟩,⟨2316,[(672, 678)]⟩,⟨2318,[(672, 676)]⟩,⟨2324,[(672, 677)]⟩,⟨2325,[(672, 676)]⟩,⟨2333,[(784, 2129)]⟩,⟨2403,[(672, 673)]⟩,⟨2432,[(672, 673)]⟩,⟨2434,[(672, 675)]⟩,⟨2444,[(784, 2128)]⟩,⟨2448,[(672, 673)]⟩,⟨2455,[(672, 678)]⟩,⟨2641,[(672, 1120)]⟩,⟨2659,[(672, 673)]⟩,⟨2673,[(672, 1120)]⟩,⟨2696,[(672, 1289)]⟩,⟨2697,[(672, 1288)]⟩,⟨2714,[(672, 784)]⟩,⟨2724,[(672, 2128)]⟩,⟨2725,[(672, 2129)]⟩,⟨2788,[(672, 1125)]⟩,⟨2822,[(672, 676)]⟩,⟨2836,[(784, 2128)]⟩,⟨2837,[(784, 2129)]⟩,⟨2844,[(672, 1293)]⟩,⟨2851,[(672, 673)]⟩,⟨2923,[(672, 673)]⟩,⟨2926,[(672, 676)]⟩,⟨3092,[(672, 677)]⟩,⟨3098,[(784, 1120)]⟩,⟨3116,[(672, 2128)]⟩,⟨3154,[(784, 1120)]⟩,⟨3161,[(784, 1123)]⟩,⟨3172,[(672, 2128)]⟩,⟨3203,[(672, 674)]⟩,⟨3210,[(672, 1120)]⟩,⟨3214,[(672, 1124)]⟩,⟨3219,[(672, 674)]⟩,⟨3221,[(672, 676)]⟩,⟨3232,[(672, 673)]⟩,⟨3235,[(672, 674)]⟩,⟨3239,[(672, 678)]⟩,⟨3300,[(672, 1126)]⟩,⟨3333,[(672, 676)]⟩,⟨3336,[(784, 2132)]⟩,⟨3340,[(784, 2128)]⟩,⟨3356,[(784, 1126)]⟩,⟨3360,[(672, 673)]⟩,⟨3363,[(672, 674)]⟩,⟨3410,[(784, 1120)]⟩,⟨3466,[(672, 1120)]⟩,⟨3507,[(672, 674)]⟩,⟨3554,[(672, 1120)]⟩,⟨3558,[(672, 1124)]⟩,⟨3673,[(784, 1123)]⟩,⟨3750,[(672, 1124)]⟩,⟨3890,[(784, 1120)]⟩,⟨3978,[(672, 1120)]⟩,⟨4002,[(672, 1120)]⟩]⟩]
def gs132 : List Group := [
⟨[2, 11, 13, 15, 17, 19, 21],[1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 22]⟩,
⟨[3, 6, 7, 10, 18, 19, 22],[1, 2, 4, 5, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21]⟩,
⟨[3, 12, 13, 16, 18, 19, 22],[1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 20, 21]⟩,
⟨[4, 8, 9, 10, 20, 21, 22],[1, 2, 3, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
⟨[4, 14, 15, 16, 20, 21, 22],[1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19]⟩,
⟨[1, 5, 6, 8, 11, 12, 14, 17, 18, 20],[2, 3, 4, 7, 9, 10, 13, 15, 16, 19, 21, 22]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page132 : pairedWide dictionary gs132 rs132=true := by decide +kernel
def rs138 : List WideRow := [
⟨0x18002122000412000000000010840104000000241000900082000110,[⟨4,[(644, 652)]⟩,⟨68,[(644, 660)]⟩,⟨114,[(644, 660)]⟩,⟨116,[(644, 676)]⟩,⟨132,[(644, 652)]⟩,⟨156,[(644, 660)]⟩,⟨177,[(644, 660)]⟩,⟨180,[(644, 700)]⟩,⟨290,[(644, 684)]⟩,⟨298,[(644, 676)]⟩,⟨305,[(644, 676)]⟩,⟨306,[(644, 700)]⟩,⟨410,[(644, 660)]⟩,⟨418,[(644, 684)]⟩,⟨421,[(644, 770)]⟩,⟨428,[(644, 676)]⟩,⟨514,[(644, 676)]⟩,⟨540,[(644, 652)]⟩,⟨604,[(644, 652)]⟩,⟨618,[(644, 652)]⟩,⟨619,[(644, 652)]⟩,⟨622,[(644, 1124)]⟩,⟨640,[(644, 676)]⟩,⟨653,[(644, 1281)]⟩,⟨662,[(644, 770)]⟩,⟨681,[(644, 652)]⟩,⟨690,[(644, 660)]⟩,⟨716,[(644, 1092)]⟩,⟨746,[(644, 652)]⟩,⟨768,[(644, 660)]⟩,⟨772,[(644, 660)]⟩,⟨779,[(644, 1281)]⟩,⟨793,[(644, 652)]⟩,⟨804,[(644, 692)]⟩,⟨806,[(644, 770)]⟩,⟨820,[(644, 676)]⟩,⟨842,[(644, 1092)]⟩,⟨914,[(644, 770)]⟩,⟨1028,[(644, 652)]⟩,⟨1060,[(644, 684)]⟩,⟨1068,[(644, 676)]⟩,⟨1073,[(644, 660)]⟩,⟨1076,[(644, 700)]⟩,⟨1094,[(770, 1108)]⟩,⟨1101,[(1092, 1281)]⟩,⟨1110,[(770, 1092)]⟩,⟨1126,[(770, 1140)]⟩,⟨1129,[(644, 652)]⟩,⟨1138,[(644, 660)]⟩,⟨1172,[(644, 668)]⟩,⟨1180,[(644, 660)]⟩,⟨1201,[(644, 660)]⟩,⟨1236,[(644, 1092)]⟩,⟨1274,[(644, 668)]⟩,⟨1280,[(644, 652)]⟩,⟨1285,[(644, 802)]⟩,⟨1286,[(644, 652)]⟩,⟨1291,[(770, 1116)]⟩,⟨1298,[(644, 668)]⟩,⟨1299,[(770, 1092)]⟩,⟨1306,[(644, 660)]⟩,⟨1316,[(644, 684)]⟩,⟨1317,[(644, 770)]⟩,⟨1324,[(644, 676)]⟩,⟨1345,[(1092, 1289)]⟩,⟨1353,[(1092, 1281)]⟩,⟨1354,[(770, 1116)]⟩,⟨1364,[(644, 818)]⟩,⟨1380,[(644, 770)]⟩,⟨1425,[(644, 1092)]⟩,⟨1612,[(644, 1092)]⟩,⟨1649,[(644, 660)]⟩,⟨1684,[(644, 1092)]⟩,⟨1705,[(644, 652)]⟩,⟨1758,[(644, 1108)]⟩,⟨1801,[(644, 1281)]⟩,⟨1802,[(770, 1116)]⟩,⟨1810,[(770, 1092)]⟩,⟨1892,[(644, 770)]⟩,⟨2070,[(644, 668)]⟩,⟨2081,[(644, 692)]⟩,⟨2118,[(644, 2146)]⟩,⟨2123,[(1092, 1281)]⟩,⟨2131,[(1092, 1305)]⟩,⟨2136,[(644, 652)]⟩,⟨2137,[(644, 652)]⟩,⟨2150,[(644, 2114)]⟩,⟨2158,[(644, 2122)]⟩,⟨2164,[(644, 676)]⟩,⟨2179,[(644, 786)]⟩,⟨2194,[(644, 668)]⟩,⟨2195,[(644, 770)]⟩,⟨2202,[(644, 660)]⟩,⟨2212,[(644, 684)]⟩,⟨2213,[(644, 2114)]⟩,⟨2220,[(644, 676)]⟩,⟨2231,[(644, 802)]⟩,⟨2238,[(644, 692)]⟩,⟨2249,[(1092, 1281)]⟩,⟨2258,[(644, 770)]⟩,⟨2284,[(644, 2122)]⟩,⟨2333,[(644, 652)]⟩,⟨2337,[(644, 692)]⟩,⟨2338,[(644, 684)]⟩,⟨2346,[(644, 676)]⟩,⟨2353,[(644, 676)]⟩,⟨2403,[(770, 2114)]⟩,⟨2432,[(644, 652)]⟩,⟨2434,[(644, 652)]⟩,⟨2448,[(644, 668)]⟩,⟨2455,[(644, 770)]⟩,⟨2465,[(770, 2114)]⟩,⟨2634,[(644, 1092)]⟩,⟨2652,[(644, 652)]⟩,⟨2673,[(644, 676)]⟩,⟨2689,[(644, 1289)]⟩,⟨2697,[(644, 1281)]⟩,⟨2714,[(644, 778)]⟩,⟨2724,[(644, 2114)]⟩,⟨2725,[(644, 1321)]⟩,⟨2788,[(644, 1132)]⟩,⟨2844,[(644, 652)]⟩,⟨2850,[(770, 2114)]⟩,⟨2851,[(644, 1321)]⟩,⟨2868,[(644, 676)]⟩,⟨2923,[(770, 2122)]⟩,⟨2926,[(644, 1124)]⟩,⟨3092,[(644, 668)]⟩,⟨3098,[(644, 660)]⟩,⟨3116,[(644, 676)]⟩,⟨3154,[(770, 1092)]⟩,⟨3161,[(1092, 1297)]⟩,⟨3172,[(644, 2114)]⟩,⟨3217,[(644, 1092)]⟩,⟨3221,[(644, 1092)]⟩,⟨3232,[(644, 684)]⟩,⟨3239,[(644, 2114)]⟩,⟨3249,[(644, 1124)]⟩,⟨3300,[(644, 1140)]⟩,⟨3329,[(770, 2146)]⟩,⟨3356,[(644, 660)]⟩,⟨3360,[(644, 684)]⟩,⟨3361,[(770, 2114)]⟩,⟨3363,[(770, 1140)]⟩,⟨3368,[(644, 676)]⟩,⟨3410,[(770, 1092)]⟩,⟨3424,[(770, 2114)]⟩,⟨3473,[(644, 1092)]⟩,⟨3507,[(770, 2130)]⟩,⟨3554,[(770, 2114)]⟩,⟨3750,[(644, 2114)]⟩,⟨3890,[(770, 1124)]⟩,⟨3978,[(770, 2154)]⟩,⟨4002,[(770, 2114)]⟩]⟩,
⟨0x50203100000000000148002400002a0000020000020280d9b082,[⟨4,[(532, 596)]⟩,⟨20,[(532, 596)]⟩,⟨180,[(532, 724)]⟩,⟨226,[(532, 660)]⟩,⟨290,[(532, 852)]⟩,⟨306,[(532, 852)]⟩,⟨401,[(532, 660)]⟩,⟨410,[(532, 660)]⟩,⟨418,[(532, 980)]⟩,⟨421,[(532, 674)]⟩,⟨428,[(532, 674)]⟩,⟨514,[(532, 788)]⟩,⟨528,[(532, 788)]⟩,⟨533,[(532, 1121)]⟩,⟨540,[(532, 1100)]⟩,⟨544,[(532, 660)]⟩,⟨597,[(532, 1057)]⟩,⟨604,[(532, 1036)]⟩,⟨611,[(532, 1057)]⟩,⟨618,[(532, 1036)]⟩,⟨622,[(532, 866)]⟩,⟨662,[(532, 546)]⟩,⟨668,[(532, 1228)]⟩,⟨690,[(532, 546)]⟩,⟨716,[(532, 596)]⟩,⟨737,[(532, 596)]⟩,⟨746,[(532, 1164)]⟩,⟨772,[(532, 916)]⟩,⟨804,[(532, 546)]⟩,⟨806,[(532, 546)]⟩,⟨810,[(532, 1356)]⟩,⟨820,[(532, 546)]⟩,⟨842,[(532, 596)]⟩,⟨848,[(532, 596)]⟩,⟨849,[(532, 596)]⟩,⟨867,[(532, 1313)]⟩,⟨914,[(532, 660)]⟩,⟨1028,[(532, 596)]⟩,⟨1037,[(1036, 1121)]⟩,⟨1038,[(546, 1164)]⟩,⟨1059,[(546, 1164)]⟩,⟨1060,[(532, 596)]⟩,⟨1068,[(532, 802)]⟩,⟨1073,[(532, 1164)]⟩,⟨1076,[(532, 596)]⟩,⟨1101,[(1036, 1057)]⟩,⟨1129,[(1036, 1057)]⟩,⟨1166,[(546, 1036)]⟩,⟨1172,[(532, 724)]⟩,⟨1180,[(532, 1036)]⟩,⟨1186,[(532, 724)]⟩,⟨1187,[(546, 1036)]⟩,⟨1201,[(532, 1036)]⟩,⟨1236,[(532, 660)]⟩,⟨1250,[(532, 660)]⟩,⟨1286,[(532, 852)]⟩,⟨1316,[(532, 546)]⟩,⟨1317,[(532, 546)]⟩,⟨1324,[(532, 546)]⟩,⟨1345,[(532, 596)]⟩,⟨1352,[(532, 596)]⟩,⟨1353,[(532, 596)]⟩,⟨1354,[(532, 596)]⟩,⟨1364,[(532, 788)]⟩,⟨1380,[(532, 546)]⟩,⟨1425,[(532, 660)]⟩,⟨1612,[(532, 1036)]⟩,⟨1633,[(532, 1057)]⟩,⟨1649,[(532, 1057)]⟩,⟨1684,[(532, 1036)]⟩,⟨1697,[(532, 1249)]⟩,⟨1698,[(546, 1036)]⟩,⟨1758,[(532, 1164)]⟩,⟨1892,[(532, 610)]⟩,⟨2067,[(532, 674)]⟩,⟨2069,[(532, 2314)]⟩,⟨2070,[(532, 596)]⟩,⟨2081,[(532, 660)]⟩,⟨2123,[(1036, 1057)]⟩,⟨2131,[(532, 738)]⟩,⟨2137,[(1036, 1057)]⟩,⟨2190,[(532, 2442)]⟩,⟨2194,[(532, 546)]⟩,⟨2195,[(532, 546)]⟩,⟨2202,[(532, 546)]⟩,⟨2231,[(532, 546)]⟩,⟨2238,[(532, 546)]⟩,⟨2249,[(532, 596)]⟩,⟨2258,[(532, 546)]⟩,⟨2284,[(532, 596)]⟩,⟨2316,[(532, 916)]⟩,⟨2318,[(532, 2058)]⟩,⟨2324,[(532, 852)]⟩,⟨2325,[(532, 2058)]⟩,⟨2333,[(532, 2058)]⟩,⟨2337,[(532, 916)]⟩,⟨2338,[(532, 852)]⟩,⟨2346,[(546, 2058)]⟩,⟨2353,[(546, 2058)]⟩,⟨2403,[(546, 2122)]⟩,⟨2432,[(532, 788)]⟩,⟨2434,[(532, 980)]⟩,⟨2444,[(532, 788)]⟩,⟨2448,[(532, 980)]⟩,⟨2455,[(532, 802)]⟩,⟨2465,[(532, 788)]⟩,⟨2580,[(532, 2314)]⟩,⟨2634,[(532, 1036)]⟩,⟨2641,[(532, 1057)]⟩,⟨2652,[(532, 1036)]⟩,⟨2659,[(532, 1057)]⟩,⟨2673,[(532, 1057)]⟩,⟨2714,[(532, 546)]⟩,⟨2788,[(532, 596)]⟩,⟨2822,[(532, 2058)]⟩,⟨2836,[(532, 2058)]⟩,⟨2837,[(532, 1377)]⟩,⟨2844,[(532, 1356)]⟩,⟨2850,[(546, 2058)]⟩,⟨2851,[(532, 1377)]⟩,⟨2923,[(546, 2122)]⟩,⟨2926,[(532, 1292)]⟩,⟨3092,[(532, 596)]⟩,⟨3161,[(532, 1228)]⟩,⟨3203,[(546, 1036)]⟩,⟨3210,[(546, 1036)]⟩,⟨3214,[(532, 2442)]⟩,⟨3217,[(532, 1036)]⟩,⟨3221,[(532, 1036)]⟩,⟨3232,[(532, 724)]⟩,⟨3235,[(546, 1036)]⟩,⟨3239,[(546, 1036)]⟩,⟨3249,[(532, 1036)]⟩,⟨3300,[(532, 660)]⟩,⟨3333,[(532, 2058)]⟩,⟨3340,[(532, 2058)]⟩,⟨3356,[(532, 1420)]⟩,⟨3360,[(532, 852)]⟩,⟨3361,[(546, 2058)]⟩,⟨3363,[(546, 1420)]⟩,⟨3368,[(546, 2058)]⟩,⟨3410,[(532, 788)]⟩,⟨3424,[(532, 788)]⟩,⟨3466,[(546, 1292)]⟩,⟨3473,[(532, 1292)]⟩,⟨3507,[(546, 2186)]⟩,⟨3554,[(532, 916)]⟩,⟨3558,[(532, 916)]⟩,⟨3673,[(532, 1228)]⟩,⟨3750,[(546, 1036)]⟩,⟨3890,[(546, 2058)]⟩,⟨3978,[(532, 1484)]⟩,⟨4002,[(546, 1292)]⟩]⟩,
⟨0x122080000000014c08000020c34000052,[⟨4,[(84, 596)]⟩,⟨20,[(84, 596)]⟩,⟨68,[(84, 1108)]⟩,⟨80,[(84, 2132)]⟩,⟨85,[(84, 673)]⟩,⟨86,[(84, 1122)]⟩,⟨114,[(84, 1122)]⟩,⟨116,[(84, 2146)]⟩,⟨132,[(84, 596)]⟩,⟨142,[(98, 1164)]⟩,⟨156,[(84, 1164)]⟩,⟨160,[(84, 596)]⟩,⟨163,[(98, 1164)]⟩,⟨177,[(84, 1164)]⟩,⟨180,[(84, 596)]⟩,⟨226,[(98, 1164)]⟩,⟨270,[(84, 2314)]⟩,⟨277,[(84, 2314)]⟩,⟨290,[(84, 596)]⟩,⟨298,[(98, 2314)]⟩,⟨305,[(98, 2314)]⟩,⟨306,[(84, 596)]⟩,⟨401,[(84, 1164)]⟩,⟨418,[(84, 596)]⟩,⟨597,[(84, 161)]⟩,⟨604,[(84, 140)]⟩,⟨611,[(84, 161)]⟩,⟨618,[(84, 140)]⟩,⟨622,[(84, 140)]⟩,⟨653,[(140, 161)]⟩,⟨668,[(84, 1676)]⟩,⟨681,[(140, 161)]⟩,⟨716,[(84, 140)]⟩,⟨737,[(84, 161)]⟩,⟨746,[(84, 140)]⟩,⟨779,[(140, 161)]⟩,⟨793,[(140, 161)]⟩,⟨810,[(98, 2826)]⟩,⟨842,[(84, 140)]⟩,⟨849,[(84, 161)]⟩,⟨852,[(84, 2826)]⟩,⟨867,[(84, 161)]⟩,⟨1076,[(84, 1620)]⟩,⟨1110,[(84, 98)]⟩,⟨1126,[(84, 3170)]⟩,⟨1138,[(84, 98)]⟩,⟨1166,[(98, 140)]⟩,⟨1172,[(84, 140)]⟩,⟨1180,[(84, 140)]⟩,⟨1186,[(84, 1620)]⟩,⟨1187,[(98, 140)]⟩,⟨1201,[(84, 140)]⟩,⟨1236,[(84, 140)]⟩,⟨1249,[(84, 1697)]⟩,⟨1250,[(98, 140)]⟩,⟨1274,[(84, 1676)]⟩,⟨1286,[(84, 1620)]⟩,⟨1291,[(140, 1697)]⟩,⟨1298,[(84, 98)]⟩,⟨1299,[(84, 98)]⟩,⟨1305,[(140, 1697)]⟩,⟨1306,[(84, 98)]⟩,⟨1354,[(84, 1676)]⟩,⟨1364,[(84, 3338)]⟩,⟨1425,[(84, 140)]⟩,⟨1612,[(84, 596)]⟩,⟨1633,[(84, 273)]⟩,⟨1649,[(84, 1185)]⟩,⟨1684,[(84, 652)]⟩,⟨1686,[(84, 1108)]⟩,⟨1698,[(84, 1108)]⟩,⟨1705,[(140, 1185)]⟩,⟨1758,[(84, 1164)]⟩,⟨1800,[(84, 596)]⟩,⟨1801,[(84, 596)]⟩,⟨1810,[(84, 98)]⟩,⟨1892,[(84, 596)]⟩,⟨2070,[(84, 2644)]⟩,⟨2081,[(84, 3156)]⟩,⟨2150,[(84, 98)]⟩,⟨2158,[(84, 98)]⟩,⟨2164,[(84, 98)]⟩,⟨2190,[(98, 3212)]⟩,⟨2212,[(84, 98)]⟩,⟨2213,[(84, 98)]⟩,⟨2220,[(84, 98)]⟩,⟨2231,[(84, 98)]⟩,⟨2238,[(84, 98)]⟩,⟨2284,[(84, 98)]⟩,⟨2316,[(84, 266)]⟩,⟨2318,[(84, 266)]⟩,⟨2324,[(84, 266)]⟩,⟨2325,[(84, 266)]⟩,⟨2333,[(84, 266)]⟩,⟨2337,[(84, 3156)]⟩,⟨2338,[(84, 2644)]⟩,⟨2346,[(98, 266)]⟩,⟨2353,[(98, 266)]⟩,⟨2403,[(84, 2721)]⟩,⟨2432,[(84, 2644)]⟩,⟨2434,[(84, 2644)]⟩,⟨2444,[(84, 266)]⟩,⟨2448,[(84, 2644)]⟩,⟨2455,[(84, 266)]⟩,⟨2465,[(98, 266)]⟩,⟨2580,[(84, 2132)]⟩,⟨2634,[(84, 140)]⟩,⟨2641,[(84, 596)]⟩,⟨2652,[(84, 2188)]⟩,⟨2659,[(84, 2209)]⟩,⟨2673,[(84, 2209)]⟩,⟨2689,[(84, 596)]⟩,⟨2696,[(84, 596)]⟩,⟨2697,[(84, 596)]⟩,⟨2714,[(84, 596)]⟩,⟨2724,[(84, 98)]⟩,⟨2725,[(84, 610)]⟩,⟨2788,[(84, 610)]⟩,⟨2822,[(84, 778)]⟩,⟨2836,[(84, 778)]⟩,⟨2837,[(84, 778)]⟩,⟨2844,[(84, 778)]⟩,⟨2850,[(84, 2132)]⟩,⟨2851,[(98, 778)]⟩,⟨2868,[(84, 2132)]⟩,⟨2923,[(98, 778)]⟩,⟨2926,[(84, 2188)]⟩,⟨3092,[(84, 3668)]⟩,⟨3098,[(84, 1108)]⟩,⟨3116,[(84, 1122)]⟩,⟨3154,[(84, 1108)]⟩,⟨3161,[(84, 1108)]⟩,⟨3172,[(84, 1122)]⟩,⟨3203,[(84, 1108)]⟩,⟨3210,[(84, 1108)]⟩,⟨3214,[(98, 2188)]⟩,⟨3217,[(84, 140)]⟩,⟨3219,[(84, 1108)]⟩,⟨3221,[(84, 2188)]⟩,⟨3232,[(84, 3668)]⟩,⟨3235,[(98, 2188)]⟩,⟨3239,[(84, 1122)]⟩,⟨3249,[(84, 2188)]⟩,⟨3300,[(84, 1122)]⟩,⟨3329,[(84, 2132)]⟩,⟨3333,[(84, 273)]⟩,⟨3336,[(84, 2132)]⟩,⟨3340,[(84, 273)]⟩,⟨3356,[(84, 1290)]⟩,⟨3360,[(84, 2132)]⟩,⟨3361,[(84, 2132)]⟩,⟨3363,[(98, 1290)]⟩,⟨3368,[(84, 2132)]⟩,⟨3410,[(84, 2146)]⟩,⟨3424,[(84, 2132)]⟩,⟨3466,[(98, 2188)]⟩,⟨3473,[(84, 2188)]⟩,⟨3507,[(98, 1290)]⟩,⟨3554,[(98, 1290)]⟩,⟨3558,[(98, 2188)]⟩,⟨3673,[(84, 1620)]⟩,⟨3750,[(84, 1122)]⟩,⟨3890,[(84, 2146)]⟩,⟨3978,[(98, 2700)]⟩,⟨4002,[(84, 3156)]⟩]⟩]
def gs138 : List Group := [
⟨[2, 5, 7, 9, 11, 13, 15, 17, 19, 21],[1, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22]⟩,
⟨[3, 6, 7, 10, 12, 13, 16, 18, 19, 22],[1, 2, 4, 5, 8, 9, 11, 14, 15, 17, 20, 21]⟩,
⟨[4, 8, 9, 10, 14, 15, 16, 20, 21, 22],[1, 2, 3, 5, 6, 7, 11, 12, 13, 17, 18, 19]⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem page138 : pairedWide dictionary gs138 rs138=true := by decide +kernel
def wideRows : List WideRow := rs0 ++ rs6 ++ rs12 ++ rs18 ++ rs24 ++ rs30 ++ rs36 ++ rs42 ++ rs48 ++ rs54 ++ rs60 ++ rs66 ++ rs72 ++ rs78 ++ rs84 ++ rs90 ++ rs96 ++ rs102 ++ rs108 ++ rs114 ++ rs120 ++ rs126 ++ rs132 ++ rs138
def trials : List Trial := [
⟨1,4,[6,6,33,33,33,44,44,44,86,87,87,97,97,101,101,152,210,210,144,163,201]⟩,
⟨3,2,[6,33,33,44,44,39,56,86,97,129,139]⟩,
⟨7,11,[39,39,39,45,45,45,45,46,46,46,59,59,59,77,77,78,82,82,82,97,97,101,129,129,133,133,133,150,152,152,152,1,1,1,4,4,4,31,31,7,15,15,69,76,76,93,124,124,128,118,185,186,217,66,134,169]⟩,
⟨9,2,[33,44,44,48,48,99,102,113,179,145,218]⟩,
⟨10,1,[195,110,48,44,33,6]⟩,
⟨11,1,[183,194,48,44,33,6]⟩,
⟨14,1,[180,46,48,44,33,6]⟩,
⟨15,1,[178,139,37,48,33,6]⟩,
⟨27,1,[202,132,48,44,33,6]⟩,
⟨29,1,[208,166,48,44,33,6]⟩,
⟨31,1,[193,150,77,48,33,6]⟩,
⟨63,5,[43,54,54,92,49,50,56,61,77,82,84,99,142,150,157,7,8,16,19,34,35,74,197,53,66,168]⟩,
⟨73,4,[2,2,2,44,44,44,48,48,48,77,80,108,113,113,122,175,179,179,221,222,224]⟩,
⟨74,1,[211,105,48,44,33,6]⟩,
⟨75,1,[183,67,48,44,33,6]⟩,
⟨78,1,[28,105,86,48,44,33]⟩,
⟨79,1,[153,78,48,44,33,6]⟩,
⟨83,1,[211,167,48,44,33,6]⟩,
⟨84,1,[208,105,48,44,33,6]⟩,
⟨85,1,[177,50,48,44,33,6]⟩,
⟨87,1,[211,167,48,44,33,6]⟩,
⟨91,1,[112,175,48,44,33,6]⟩,
⟨93,1,[208,166,48,44,33,6]⟩,
⟨94,1,[211,167,48,44,33,6]⟩,
⟨95,1,[208,45,48,44,33,6]⟩,
⟨118,1,[29,105,86,48,44,33]⟩,
⟨119,1,[183,81,48,44,33,6]⟩,
⟨127,1,[189,86,45,48,44,6]⟩,
⟨219,5,[44,44,44,44,48,39,39,51,57,57,62,67,77,77,84,88,90,90,97,140,58,58,9,165,204,206]⟩,
⟨221,1,[198,146,48,44,33,6]⟩,
⟨223,1,[198,146,48,44,33,6]⟩,
⟨238,1,[203,167,48,44,33,6]⟩,
⟨239,1,[203,167,48,44,33,6]⟩,
⟨255,1,[188,135,80,48,44,6]⟩,
⟨511,6,[43,68,68,92,46,52,52,62,81,101,108,109,132,140,150,150,157,157,7,9,12,13,18,176,117,200,60,65,98,106,223]⟩,
⟨585,11,[2,2,2,2,2,2,2,92,92,92,92,92,92,92,38,38,40,45,49,111,111,129,129,83,83,85,85,85,96,96,96,100,100,138,138,138,141,141,141,151,155,155,17,24,27,75,94,94,94,126,160,162,187,199,199,199]⟩,
⟨586,3,[33,33,33,44,44,38,86,97,97,111,113,120,139,146,146,128]⟩,
⟨587,2,[6,33,33,44,44,37,45,59,77,133,150]⟩,
⟨590,6,[0,2,2,11,11,68,46,51,62,82,97,101,101,111,132,133,133,142,150,152,173,63,63,71,104,119,124,131,136,41,114]⟩,
⟨591,2,[6,6,33,33,44,44,46,78,82,133,150]⟩,
⟨594,1,[202,146,48,44,33,6]⟩,
⟨595,1,[208,173,48,44,33,6]⟩,
⟨596,1,[208,173,48,44,33,6]⟩,
⟨597,1,[42,140,48,44,33,6]⟩,
⟨598,1,[193,173,150,48,33,6]⟩,
⟨599,1,[208,166,48,44,33,6]⟩,
⟨603,1,[210,173,48,44,33,6]⟩,
⟨605,1,[216,146,48,44,33,6]⟩,
⟨606,1,[205,146,82,48,33,6]⟩,
⟨607,1,[208,166,48,44,33,6]⟩,
⟨630,5,[61,81,84,86,111,120,139,140,142,146,150,156,166,12,16,20,23,70,73,74,103,104,125,171,172,219]⟩,
⟨631,1,[212,166,99,44,33,6]⟩,
⟨639,1,[174,157,48,44,33,6]⟩,
⟨667,1,[203,80,48,44,33,6]⟩,
⟨668,1,[203,80,48,44,33,6]⟩,
⟨669,1,[123,109,48,44,33,6]⟩,
⟨671,1,[208,173,48,44,33,6]⟩,
⟨679,1,[203,166,48,44,33,6]⟩,
⟨685,1,[26,61,49,48,44,33]⟩,
⟨686,1,[198,132,48,44,33,6]⟩,
⟨687,1,[170,147,48,44,33,6]⟩,
⟨703,1,[211,173,48,44,33,6]⟩,
⟨731,3,[2,33,33,44,44,44,48,48,129,140,147,166,173,192,207,210]⟩,
⟨733,1,[183,67,48,44,33,6]⟩,
⟨734,1,[211,173,48,44,33,6]⟩,
⟨735,1,[158,67,48,44,33,6]⟩,
⟨750,1,[181,78,48,44,33,6]⟩,
⟨751,1,[203,167,48,44,33,6]⟩,
⟨758,1,[189,110,81,48,44,6]⟩,
⟨759,1,[208,173,48,44,33,6]⟩,
⟨767,1,[203,80,48,44,33,6]⟩,
⟨950,6,[32,32,43,54,61,67,81,88,97,101,110,110,120,120,143,150,156,167,167,9,10,22,23,25,172,215,184,197,79,137,107]⟩,
⟨951,1,[214,166,99,44,33,6]⟩,
⟨959,1,[174,164,48,44,33,6]⟩,
⟨1023,1,[164,105,90,48,44,33]⟩,
⟨1755,4,[2,3,36,49,62,67,78,105,159,149,154,21,55,72,127,47,95,115,130,91,220]⟩,
⟨1757,1,[166,150,147,92,33,6]⟩,
⟨1759,1,[209,173,116,44,33,6]⟩,
⟨1773,1,[148,196,48,44,33,6]⟩,
⟨1774,1,[211,167,48,44,33,6]⟩,
⟨1775,1,[211,167,48,44,33,6]⟩,
⟨1791,1,[190,132,48,44,33,6]⟩,
⟨1911,1,[213,111,48,44,33,6]⟩,
⟨1919,1,[191,143,48,44,33,6]⟩,
⟨2047,1,[122,64,61,48,44,33]⟩,
⟨4095,3,[5,14,30,54,68,37,51,87,108,129,142,161,182,194,89,121]⟩
]
theorem pair_append {dict a b x y} (h : pairedWide dict a x=true)
    (k : pairedWide dict b y=true) : pairedWide dict (a++b) (x++y)=true := by
  induction a generalizing x with
  | nil =>
    cases x with
    | nil => simpa using k
    | cons _ _ => simp [pairedWide] at h
  | cons g gs ih =>
    cases x with
    | nil => simp [pairedWide] at h
    | cons r rs =>
      simp only [pairedWide,Bool.and_eq_true] at h
      simpa only [List.cons_append,pairedWide,Bool.and_eq_true] using And.intro h.1 (ih h.2)
set_option maxRecDepth 65536 in
theorem bank_verified : pairedWide dictionary groups wideRows=true := by
  change pairedWide dictionary (gs0 ++ gs6 ++ gs12 ++ gs18 ++ gs24 ++ gs30 ++ gs36 ++ gs42 ++ gs48 ++ gs54 ++ gs60 ++ gs66 ++ gs72 ++ gs78 ++ gs84 ++ gs90 ++ gs96 ++ gs102 ++ gs108 ++ gs114 ++ gs120 ++ gs126 ++ gs132 ++ gs138) (rs0 ++ rs6 ++ rs12 ++ rs18 ++ rs24 ++ rs30 ++ rs36 ++ rs42 ++ rs48 ++ rs54 ++ rs60 ++ rs66 ++ rs72 ++ rs78 ++ rs84 ++ rs90 ++ rs96 ++ rs102 ++ rs108 ++ rs114 ++ rs120 ++ rs126 ++ rs132 ++ rs138)=true
  exact (pair_append page0 (pair_append page6 (pair_append page12 (pair_append page18 (pair_append page24 (pair_append page30 (pair_append page36 (pair_append page42 (pair_append page48 (pair_append page54 (pair_append page60 (pair_append page66 (pair_append page72 (pair_append page78 (pair_append page84 (pair_append page90 (pair_append page96 (pair_append page102 (pair_append page108 (pair_append page114 (pair_append page120 (pair_append page126 (pair_append page132 page138)))))))))))))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem priced : trials.all (legal dictionary wideRows)=true := by decide +kernel
theorem flat_prices (t : Trial) (ht : t∈trials) (c : Fin 5 → Nat → Bool)
    (region : Fin 5 → Nat → Prop) (h : ∀ i, FlatOwner (c i) (region i)) :
    ∃ k∈t.indices, ∀ i, ¬region i (dictionary.getD k 0) :=
  trial_five bank_verified (List.all_eq_true.mp priced t ht) c region h
end PEqualNP.Outside.L_pcx_120.Oldest
