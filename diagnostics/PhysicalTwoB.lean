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
namespace PEqualNP.Outside.L_meta_10008.OneCut
open PEqualNP.Library.LRAT
def rows : List Nat := [1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736]
def vertices : List (Nat × Nat) := [(2, 4), (2, 20), (2, 26), (2, 30), (5, 27), (6, 4), (6, 6), (6, 20), (6, 30), (11, 8), (11, 21), (12, 4), (12, 6), (12, 26), (12, 30), (14, 7), (19, 7), (21, 7), (22, 7), (23, 7), (24, 21), (25, 4), (25, 10), (25, 11), (25, 12), (25, 13), (25, 16), (25, 18), (25, 25), (25, 28), (26, 6), (26, 20), (26, 26), (27, 5), (28, 20), (28, 26), (28, 30), (29, 7)]
def incidence (i j : Nat) := (rows.getD i 0).testBit j
def incompatible (v w : Nat × Nat) := incidence v.1 w.2 || incidence w.1 v.2
def vertex (d : Nat) := vertices.getD d (0,0)
def var (v h : Nat) := 1+8*v+h
def request (v : Nat) := (List.range 5).map (fun h => 2*var v h)
def deny (t : Nat × Nat × Nat) :=
  [2*var t.1 t.2.2+1,2*var t.2.1 t.2.2+1]
def valid (t : Nat × Nat × Nat) := incompatible (vertex t.1) (vertex t.2.1) && decide (t.2.2 < 5)
def coloringBit (f : (Nat × Nat) → Fin 5) (z : Nat) :=
  decide ((f (vertex ((z-1)/8))).val = (z-1)%8)
theorem encoded (f : (Nat × Nat) → Fin 5) (i h : Nat) (bound : h < 5) :
    coloringBit f (var i h) = decide ((f (vertex i)).val = h) := by
  unfold coloringBit var
  have q : (1+8*i+h-1)/8=i := by omega
  have r : (1+8*i+h-1)%8=h := by omega
  rw [q,r]

theorem request_ok (f : (Nat × Nat) → Fin 5) (i : Nat) : ClauseSat (coloringBit f) (request i) := by
  let h := (f (vertex i)).val
  have bound : h < 5 := (f (vertex i)).isLt
  refine ⟨2*var i h, List.mem_map.mpr ⟨h,List.mem_range.mpr bound,rfl⟩,?_⟩
  unfold litVal
  rw [show 2*var i h/2=var i h by omega, show 2*var i h%2=0 by omega, encoded _ _ _ bound]
  simp [h]

theorem deny_ok (f : (Nat × Nat) → Fin 5) (t : Nat × Nat × Nat) (cert : valid t = true)
    (proper : incompatible (vertex t.1) (vertex t.2.1) = true → f (vertex t.1) ≠ f (vertex t.2.1)) :
    ClauseSat (coloringBit f) (deny t) := by
  obtain ⟨u,v,h⟩ := t
  obtain ⟨edge,small⟩ := Bool.and_eq_true_iff.mp cert
  have bound : h < 5 := of_decide_eq_true small
  have bad (i : Nat) (miss : (f (vertex i)).val ≠ h) :
      litVal (coloringBit f) (2*var i h+1) = true := by
    unfold litVal
    rw [show (2*var i h+1)/2=var i h by omega, show (2*var i h+1)%2=1 by omega,encoded _ _ _ bound]
    simp [miss]
  by_cases hu : (f (vertex u)).val = h
  · have hv : (f (vertex v)).val ≠ h := fun he => proper edge (Fin.ext (hu.trans he.symm))
    exact ⟨_,by simp [deny],bad v hv⟩
  · exact ⟨_,by simp [deny],bad u hu⟩
def pin (z : Nat × Nat) := [2*var z.1 z.2]
set_option maxRecDepth 12000 in
def pins : List (Nat × Nat) := [
(1, 0),(6, 1),(9, 2),(22, 3)
]
set_option maxRecDepth 12000 in
def demand : List Nat := [
0,2,3,4,5,7,8,10,11,12,13,14,
15,16,17,18,19,20,21,23,24,25,26,27,
28,29,30,31,32,33,34,35,36,37
]
set_option maxRecDepth 12000 in
def arcs : List (Nat × Nat × Nat) := [
(0,4,0),(0,4,3),(0,4,4),(0,6,1),(0,9,2),(0,12,3),(0,12,4),(0,29,3),(0,29,4),(0,30,3),(0,30,4),(0,34,0),
(0,34,4),(0,35,0),(0,35,3),(0,35,4),(0,36,0),(0,36,3),(0,36,4),(0,37,0),(0,37,3),(0,37,4),(1,12,0),(1,15,0),
(1,17,0),(1,21,0),(1,23,0),(1,24,0),(1,25,0),(1,26,0),(1,27,0),(1,28,0),(1,29,0),(1,30,0),(2,5,0),(2,5,4),
(2,6,1),(2,7,0),(2,7,4),(2,8,0),(2,8,4),(2,9,2),(2,12,3),(2,12,4),(2,16,0),(2,16,3),(2,16,4),(2,18,0),
(2,18,3),(2,18,4),(2,29,3),(2,29,4),(2,30,3),(2,30,4),(2,33,0),(2,33,3),(2,33,4),(3,6,1),(3,9,2),(3,12,3),
(3,12,4),(3,19,0),(3,19,3),(3,19,4),(3,20,0),(3,20,3),(3,20,4),(3,29,3),(3,29,4),(3,30,3),(3,30,4),(3,31,0),
(3,31,4),(3,32,0),(3,32,3),(3,32,4),(4,5,0),(4,5,1),(4,5,2),(4,5,4),(4,11,0),(4,11,1),(4,11,2),(4,11,3),
(4,11,4),(4,17,1),(4,17,2),(4,17,4),(4,19,0),(4,19,1),(4,19,2),(4,19,3),(4,19,4),(4,21,1),(4,21,2),(4,21,3),
(4,21,4),(4,23,1),(4,23,3),(4,23,4),(4,24,2),(4,24,3),(4,24,4),(4,28,1),(4,28,2),(4,28,3),(4,28,4),(4,34,0),
(4,34,1),(4,34,2),(4,34,4),(4,35,0),(4,35,2),(4,35,3),(4,35,4),(4,36,0),(4,36,1),(4,36,2),(4,36,3),(4,36,4),
(5,13,0),(5,13,2),(5,13,4),(5,22,3),(5,24,2),(5,24,4),(5,25,2),(5,25,4),(5,32,0),(5,32,2),(5,32,4),(5,33,0),
(5,33,2),(5,33,4),(5,34,0),(5,34,1),(5,34,2),(5,34,4),(5,35,0),(5,35,2),(5,35,4),(5,36,0),(5,36,1),(5,36,2),
(5,36,4),(5,37,0),(5,37,1),(5,37,2),(5,37,4),(6,10,1),(6,13,1),(6,24,1),(6,25,1),(6,32,1),(6,33,1),(6,35,1),
(7,13,0),(7,13,2),(7,13,4),(7,15,1),(7,15,2),(7,15,4),(7,17,1),(7,17,2),(7,17,4),(7,21,1),(7,22,3),(7,23,1),
(7,23,4),(7,24,2),(7,24,4),(7,25,2),(7,25,4),(7,26,1),(7,26,2),(7,26,4),(7,27,1),(7,27,4),(7,28,1),(7,28,2),
(7,28,4),(7,29,1),(7,29,2),(7,29,4),(7,32,0),(7,32,2),(7,32,4),(7,33,0),(7,33,2),(7,33,4),(7,35,0),(7,35,2),
(7,35,4),(8,13,0),(8,13,2),(8,13,4),(8,19,0),(8,19,1),(8,19,2),(8,19,4),(8,20,0),(8,20,1),(8,20,2),(8,20,4),
(8,22,3),(8,24,2),(8,24,4),(8,25,2),(8,25,4),(8,30,1),(8,30,4),(8,31,0),(8,31,1),(8,31,2),(8,31,4),(8,32,0),
(8,32,2),(8,32,4),(8,33,0),(8,33,2),(8,33,4),(8,35,0),(8,35,2),(8,35,4),(9,12,2),(9,16,2),(9,27,2),(9,30,2),
(10,12,4),(10,15,2),(10,15,4),(10,18,0),(10,18,2),(10,18,4),(10,22,3),(10,27,4),(10,30,4),(10,31,0),(10,31,2),(10,31,4),
(10,32,0),(10,32,2),(10,32,4),(11,15,1),(11,15,2),(11,15,3),(11,15,4),(11,16,0),(11,16,1),(11,16,3),(11,16,4),(11,17,1),
(11,17,2),(11,17,4),(11,18,0),(11,18,1),(11,18,3),(11,18,4),(11,19,0),(11,19,1),(11,19,2),(11,19,3),(11,19,4),(11,23,1),
(11,23,2),(11,23,3),(11,26,1),(11,26,2),(11,26,3),(11,26,4),(11,27,1),(11,27,3),(11,27,4),(11,34,0),(11,34,1),(11,34,2),
(11,34,4),(11,35,0),(11,35,2),(11,35,3),(11,35,4),(11,36,0),(11,36,1),(11,36,2),(11,36,3),(11,36,4),(11,37,0),(11,37,1),
(11,37,2),(11,37,3),(11,37,4),(12,15,1),(12,15,3),(12,15,4),(12,16,1),(12,16,3),(12,16,4),(12,17,1),(12,17,4),(12,18,1),
(12,18,3),(12,18,4),(12,19,1),(12,19,3),(12,19,4),(12,23,1),(12,23,3),(12,23,4),(12,26,1),(12,26,3),(12,26,4),(12,27,1),
(12,27,3),(12,27,4),(12,37,1),(12,37,3),(12,37,4),(13,15,2),(13,15,3),(13,15,4),(13,16,0),(13,16,3),(13,16,4),(13,17,2),
(13,17,4),(13,18,0),(13,18,2),(13,18,3),(13,18,4),(13,19,0),(13,19,2),(13,19,3),(13,19,4),(13,23,2),(13,23,3),(13,26,2),
(13,26,3),(13,26,4),(13,27,3),(13,27,4),(13,33,0),(13,33,2),(13,33,3),(13,33,4),(13,37,0),(13,37,2),(13,37,3),(13,37,4),
(14,15,1),(14,15,2),(14,15,4),(14,16,0),(14,16,1),(14,16,3),(14,16,4),(14,17,1),(14,17,2),(14,17,4),(14,18,0),(14,18,2),
(14,18,3),(14,19,0),(14,19,2),(14,19,3),(14,20,0),(14,20,1),(14,20,2),(14,20,3),(14,20,4),(14,23,2),(14,26,1),(14,26,2),
(14,26,3),(14,26,4),(14,27,1),(14,27,3),(14,27,4),(14,30,1),(14,30,3),(14,30,4),(14,31,0),(14,31,1),(14,31,2),(14,31,4),
(14,32,0),(14,32,2),(14,32,3),(14,32,4),(14,37,0),(14,37,1),(14,37,2),(14,37,4),(15,20,1),(15,20,2),(15,20,3),(15,20,4),
(15,25,2),(15,25,3),(15,25,4),(15,27,1),(15,27,3),(15,27,4),(15,31,1),(15,31,2),(15,31,4),(15,34,1),(15,34,2),(15,34,4),
(16,27,1),(16,27,3),(16,27,4),(16,28,1),(16,28,3),(16,28,4),(16,32,0),(16,32,3),(16,32,4),(16,35,0),(16,35,3),(16,35,4),
(17,22,3),(17,26,1),(17,26,2),(17,26,4),(17,28,1),(17,28,2),(17,28,4),(17,29,1),(17,29,2),(17,29,4),(17,31,1),(17,31,2),
(17,31,4),(17,34,1),(17,34,2),(17,34,4),(18,20,0),(18,20,1),(18,20,2),(18,20,3),(18,20,4),(18,23,1),(18,23,2),(18,23,4),
(18,29,1),(18,29,2),(18,29,3),(18,29,4),(18,32,0),(18,32,2),(18,32,4),(18,35,2),(18,35,3),(18,35,4),(19,24,2),(19,24,3),
(19,24,4),(19,27,1),(19,27,3),(19,27,4),(19,36,0),(19,36,1),(19,36,2),(19,36,3),(19,36,4),(20,25,2),(20,25,3),(20,25,4),
(20,29,1),(20,29,2),(20,29,3),(20,29,4),(20,30,1),(20,30,3),(20,30,4),(20,31,0),(20,31,1),(20,31,2),(20,31,4),(20,32,0),
(20,32,2),(20,32,3),(20,32,4),(20,36,0),(20,36,1),(20,36,2),(20,36,3),(20,36,4),(21,31,4),(21,34,1),(21,34,2),(21,34,4),
(21,35,2),(21,35,3),(21,35,4),(21,36,2),(21,36,3),(21,36,4),(21,37,1),(21,37,2),(21,37,3),(21,37,4),(22,31,3),(22,34,3),
(23,31,1),(23,34,2),(23,34,4),(24,31,2),(24,31,4),(24,34,2),(24,34,4),(25,31,2),(25,31,4),(25,34,2),(25,34,4),(26,31,1),
(26,31,2),(26,31,4),(26,33,2),(26,33,3),(26,33,4),(26,34,1),(26,34,2),(26,34,4),(27,31,1),(27,31,4),(27,34,1),(27,34,4),
(27,37,1),(27,37,3),(27,37,4),(28,30,1),(28,30,3),(28,30,4),(28,31,1),(28,31,2),(28,31,4),(28,32,2),(28,32,3),(28,32,4),
(28,34,1),(28,34,2),(28,34,4),(29,31,1),(29,31,2),(29,31,4),(29,34,1),(29,34,2),(29,34,4),(29,37,1),(29,37,2),(29,37,3),
(29,37,4),(30,36,1),(30,36,3),(30,36,4),(31,36,0),(31,36,1),(31,36,2),(31,36,4),(32,33,0),(32,33,2),(32,33,3),(32,33,4),
(32,36,0),(32,36,2),(32,36,3),(32,36,4),(33,35,0),(33,35,2),(33,35,3),(33,35,4),(33,37,0),(33,37,2),(33,37,3),(33,37,4)
]
set_option maxRecDepth 12000 in
def keys : List Nat := [
46,30,185,1,50,19,139,255,34,3,35,26,
104,64,7,200,25,21,440,589,224,292,22,11,
105,86,129,90,51,16,37,39,2,192,396,441,
527,528,113,80,327,884,885,52,72,163,373,293,
130,76,294,186,114,467,495,159,164,339,225,340,
886,887,888,889,890,891,892,893,894,895,896,897,
240,106,898,91,496,468,355,899,47,160,98,256,
356,682,397,753,165,497,374,341,150,273,175,900,
901,166,208,498,754,357,529,590,274,342,559,398,
499,209,469,213,316,419,375,124,226,161,187,193,
275,115,241,99,44,116,560,343,242,243,632,902,
683,376,591,755,500,684,501,176,756,420,328,145,
421,92,201,257,258,167,214,117,470,358,295,359,
210,399,107,344,118,903,685,377,904,400,276,259,
151,244,125,87,277,140,360,177,561,194,317,530,
152,245,227,592,278,93,378,905,906,907,908,909,
910,911,83,318,296,422,593,502,108,134,246,503,
912,913,914,686,633,915,757,442,247,423,228,361,
215,594,531,94,562,532,195,279,533,153,178,141,
229,230,471,231,534,362,563,472,379,634,401,329,
330,473,916,595,635,917,564,73,918,363,331,474,
596,535,188,443,475,364,189,536,476,424,919,920,
921,922,537,179,923,477,924,758,925,232,926,260,
687,688,297,538,927,298,636,280,444,135,365,380,
565,84,142,168,597,689,759,928,425,445,446,539,
426,760,929,761,233,332,79,299,180,109,261,100,
248,202,169,319,381,216,300,566,427,504,217,345,
262,382,567,540,541,218,95,637,126,203,211,45,
127,447,690,428,263,346,429,691,762,692,170,27,
219,65,28,171,181,347,281,505,320,448,74,449,
478,136,264,638,568,763,764,69,383,693,765,569,
930,282,66,506,81,348,146,249,143,220,101,250,
384,385,639,542,694,283,450,766,695,598,182,349,
767,931,932,768,769,933,402,543,451,544,599,934,
770,430,284,479,640,431,452,285,403,570,404,321,
696,641,366,453,333,545,546,697,507,771,600,88,
454,480,350,481,601,154,172,128,508,432,547,548,
137,405,102,286,147,482,406,483,234,301,698,302,
455,367,935,85,119,70,251,204,173,303,120,183,
196,103,221,121,75,162,642,699,700,701,702,602,
703,603,604,643,772,644,773,571,936,645,937,774,
433,386,605,387,265,322,509,407,266,646,647,648,
267,775,484,485,304,510,197,434,649,334,212,435,
606,305,456,335,511,306,607,436,650,486,776,777,
512,572,938,608,573,704,651,705,457,574,939,778,
940,941,942,706,943,779,652,437,513,944,653,549,
707,368,351,514,198,67,352,323,268,458,353,252,
253,408,307,205,409,515,287,550,609,654,551,516,
148,388,517,254,438,308,439,487,610,324,269,410,
288,411,655,389,518,488,155,459,412,575,309,310,
156,131,96,289,519,552,460,122,235,206,174,236,
520,390
]
set_option maxRecDepth 12000 in
def words : List Nat := [
0x1316000d980b6f8048c5800346059bd812316000c99366f4048c58003063b1bc812316000b9a626f0048c58002a6731bb812316000898076ec048c58001e61b5ba812316000618036e82590700000e0c1b98643700000282f,0x130a3b5c48643700006a823710190dc00014a435c316841e0002c8347082590700006e2f9c18643700001a8bd7042590700004e07dc08643700001281e700048c58003c620dbf812316000e98586fc048c58003861b9be812,0x1732259070003ce211cc09641c000db80c72e2590700020e10dcb09641c000638047265a10780011223dc796841e0003c81371c190dc00046a09dc68643700010a810718190dc00040a0d5c5864370000ca937714190dc000,0x14721d0c48af1721c82400030e6c0238f10f204d1a82704a0781381f20e10cc18ec30a3b4000ba0e82d082028210109190b60941109bb0b7585a107800452095d596841e000fc86074c5a107800232021ce16841e0005490e,0x144a3f07c85e44612c0102d0120cc6400218a1006591801654c2c8344520950a8101e61b40383000a0bc6380418600c0025b36a8602a0776180483b8e50e61691b0260440751d96e05658c8503f0f69e08188631437c59021,0x11ee2208a86238a68d2292611223d028353c620cf38843861b8c993632a4dc898072320207986d0003d07c24208a229011ea4902190322761a59c2b03144c090298f34566510900f1f419d0b8b11ee9402d9794366147a899,0x103e41c21807060014178c700830c018004b66d50c0b608a8edd801428e6cca199048c0044108a49689ca28c410a121050323c8201048933d2478a490a3901a0cc1233962b0cda5829677c8d0061f419ce38fd32e8908b84a,0x13ac2ed0e0eb60486cc28751c62d4598e54fe3d44c9050ca8947e02905c3e42f10919488c25a433dc00816809066320010c508032c8c00b2a61dd860550f622447a0506a78c419e71083cc36a2904a854080790260940f027,0x111452cff1451882142420a064790402092987a4c914943e3a00c9470ae39d0e8f60ce3ecca22a04889d86a0726a21cb5a1601e84c4c0720249246c1eb2a82e01082a03a80c748e32342cc430230c24081f90b2dc22cd387b,0x14700982903146e1e42b87c0b65e45da1c16a2cc828650520b8848ca4662e40102d0120cc6400218a1006591801654c8384304a0781381f46a09c2c83400e0c00282f18e0106180300096cda8b60a88e90bbb13205080a082,0x161c7bc3d012054074398980462550900f42eec51dbb00eec302a87b4366143a8e30520b86400218a100659180f204c1281e04e07d0a81018e0106180300096cdaa1816c115d903f206218859631640841501d17235c118ef,0x13de1e80902a03a1cc4c02312a84807a1718a6980a9a50a81dd2811400c3d8339ab39246c508fb3288a81222720045c158790260940f02703e854081a302c44c039190103cc36a2904a0010d0741e8890140f83508890c047,
0x12dc0acb190a07e40c430b20428e43a0b90e42ed0e21b30a2d4599050ca0a4171091948cc5c80205a024198c8004314200cb23002ca9a150208d41382503c09c0f90708601c1800505e31c020c30060012d9b54302d824bb3,0x100e0c00282f00096cdaa1816cb0c108b91ae2cc4323804c4081fa371ca42cb18760240a80e87313008c4aa3504e41c218790260940f02703e0005d074168410141084642d91d07a426ed007a170f284c4aa3604c0880ea3b,0x108aec85da1c16a2cc82865212328218704662e423b0e44612c0102d0120cc059533520687c85e0520b86400218a1006591844a3f07a8990ea38d0d98520e10c1281e04e07d1a8270f204d0a8101e61b51482518e01061803,0x10f485d041944540907d06744e3247ba7b4520947986d0003d1120f84442dd6203f206218859631640841501d17235c1185a4700983901246e1e43b8b142c03d09bb40f67d47d0671ee221130244767551590109400024bb3,0x10907a48f084114720340834647147d132030450031cb3484ed3b91b0e645c251c71fa78c419e7108224479c30dc44c039190100009a13844e228f508626c12d878521a4088390121ae3e03b8b11aa08c3c8130003683a0d8,0x1272564218704867b86c88e430b0c5bac444612c0102d0120cc059531f21786400218a1006591844a3f07a89908e4004488f3c620cf388420e10c6a82304a0781381f18e0106180300e0c00282f00096cdaa270e6ed4401e5,0x11d0065239201ce7110330d48a49822000096c3d248d80921c85c0211c6468598862040fc9b97e10e854f595421658c459621ac0881501d406308698520461685da1c1b660075b0216a2cc72a7f20a1949a9820520b8848ca,0x14520951a8271e61b43c81318e0106180300e0c00282f00096cda8d376c0fc8596e2061251d0261a40891b8e51ae4f48384346a09c6a823000368821084643611c07758a22841a3210a120990183c82009da863d264925001,0x10ea38c5a8b326a6081482e0722949c9590861c1219ee41226c3bac54723a86c88e430b0c5bac444612c7c85e44a3f07a8994662e40102d0120cc059532123286400218a1006591820a1946d98040a0d41a8bd06e2f82c834,0x10080012d9b53380c903920406351230010642e125a86076591248d12740602400026ec2d2289708a1ec259010a80c5150240ae304238d544e2211b0261ec19d1d9d64168507d9f50f4048998440e61482986a0b65e45da1c,0x13ea3e8338f73f0358110d376c1dd62a391d4364472185862dd6223317288c2580205a424650f90bc024198c80048947e1050ca3d44c8c50801d47180b2a632c8c0db3008a4128790263cc368d50460141780706030c018c7,0x13ea3e8338f73f03d46c8c40043240d8cb2303e4559b80146d4ce1bb3300141780706074c2c1533986dc061b301631c020c30063cc36879026854081a302c4640411300e1641a0004b635d13bb776a898120720248acca07b,
0x1144124bb9d80aa560db9d728655cff84720002ca995b61276d4704b0e61143d85406214c798572ae16cbc9553ec7542e8740241cc4c21201e864211a802a6ac2291a00c45c4391505869c8c9a515285c7c21b30a1dc9e87b,0x100e0c1148250f204c2c83442a040d181622601c8c8081e61b46380418600cdb80c36602c0025b1ae73400a4313492cf39f20b27a8401f5294794241f90c078c419e7108000fd2443d0921231f610a8fc3800205a10800009,0x135611425873456650fda220f67d48d0061f419d0b8f834e4648b8871ee7e043a150ee4f42b95701654c2d9793b6a390d9851f22ac7a8d922a0b0d28a91880086481b370028da99c3766606591811223d1a8273a61600282f,0x177069c4508a4740991c87110a8fcfb9b648e5991b8d53ac15423000492278f49243b22882484f0100b42185b00612d1102444eedcea85d48a25d1288b08a1ec3a0120a80c5199cb106768398980a63cd0900f432108d4015,0x12304e4841330889144b85406215c708530d4348110d739a364281b80146d4ce1bb33036cc005b2f29244f2472cc8141a9c30dc224478790261641a1b70186cc058d504631c020c30064640411300e41c218004b6024239d7,0x1176720340861147146b08547e1d0091f736c1dd188730a420c731cb3c482d5c90a07e40c249050fa4248e9e924871ca387b1ea7ec6e11a00c45c1591505822d3ca030be90800a4b50c4e80c1371e24d4830c40043240d8cb,0x1092348110d739a364280db3004143e8c40043240d8cb2304248e9b80146d4ce1bb3307645124913c8141aa150201e4099d30b044c039190101641a1b70186cc058c700830c01907086354118004b602423b1006482449a07,0x106486007a0722c85d040760241d42e9d40aa75ddc2030be90800a4b50c1ec7aa4512e4e80c11a00c15018a472cc4dc7891705615c7085b2f276d4721b30a4e4841150584d4830530d41cc2913308884c48a0b5724281f903,0x13561150c00f2340190b8b134e3d88b8854366148a82c34a2a46200219206c65918426244690221ae7346c850370028da99c3766606d9803460590a81022601c8c80836e030d980b1aa08c6380418600c0025b0eec444da08,0x10e29244f0476208d413859068854081a302c64c9b19526e44c039190103cc368790266dc061b301631c020c300641c218d50460012d8093aaee52e9fa0b25280a1f313450c989f90c0000a21f428c7d8a42434c6054d4842,0x1266514f18750ba16cbca1b30a3e4559392103d46c9150584d4831a515214c350730a44cc222131228ecb710a07e40c248d204435ce68d90a036cc01050fa310010c903632c8c10923a6e0051b53386eccc07762212427a39,0x10948a82a93821291800a4512e90d3193603092cc713b4ee1280004314c1143da3204c15018a370f215c3e21601e864211492146a00a99824669c3b1f735e65cae9470ae458030f60ce6acd319b5e846c7a8fb3ea1e8091f5,
0x10a036cc01050fa310010c903632c8c10923a6e0051b53386eccc1a302c8d413a150201641a11300e464041d30b06dc061b301631c020c300641c218d50460012d8094c816d110240840011288b08a1ed1482500012023226,0x104c86007a3718285c3e0560621549c22b1426ac2284b0e64680322728645c3b9d60aa755dc8476208e4389d91441242785b2f22ed0e1db51c86cc28b90d8454161a515214c352131228ecb710a07e40c248d204435ce68d9,0x119206c65918212474dc00a36a670dd9980861c1198b90040b404a6401654d1a8270b20d00383000a0bcdb80c36602c6380418600c838431aa08c0025b09411912bba0422d4600b7296110001a602a2cc9f04314c6a421232,0x136a670dd9981b6600a99cc0b20d11482536e030d980b1aa08c3c81300e0c00282f00096c8d8467760991b8c14721d02b0310900002a88b08a3202d9790a61a91d96e2140fc818491a40886b9cd1b21406d98020a1f462002,0x10186cc058d50460012d91b7780002497708a1ecac1b70a80c4ab9ff0ae59d1302444aee82d9792b6c242986a0861c11184b0040b404a6401654c25873456284aa9f60e80483d8f50eec44398521a40886b9cd1b2140dc00a,0x12320208980700e0c00282f20e10c6a82300096c2abbd1168901205406289c800571c2119dda2b14216cbc8530d4348110d739a364281b80146d4ce1bb33036cc0223096008168094c802ca9a2904a1641a007060014179b7,0x11a40886b9cd1b21406d98020a1f48491d0861c11184b4662e40102d0129900595308e0acd387644e1288b006236ef08a82c1880086481b370028da99c3766606591842a0411a8273460591482518e0106180336e030d980b,0x10b65e40595346a09d0a8100b20d00282f00e0c0838431aa08c6180318e010d980b36e0300025b18c1e50b00f46c0990c8424721d0d4015090000d59c90964051502444a22c2287b436614d28a94262451d96e2140fc81849,0x118e0100022b0922d8159a56243a91c02643003d1b8c142e1f02b0310aaef5198b90040b404a644765b88503f426244818490a61a8690221ae7348287d1880088491d1b21406481b370028da99c436614dd9981b660065918,0x122601c8c8083460581281e04e07c0022b0920885b21958c784e20682080fce38cb2123288188622c018640021640848a85418a2a45a8e81762a08d8a13966d45c8723922406589f21658ce186e20e10c8980723202061803,0x14a43492a0da3b069d898653680288203f37206c848ca206218640021640846282c16a14c8a00622e1d8d301534ac488596319627c1501d352108149101762a08d8a1356724dd9971721c8d980b36e0308384318600c63804,0x11d02ec5411b14272cda8b90e4724481c30dc41c2191300e464040c300631c020004561245b0c82106956391f3ac1552b0bf3aa4b92c97f2280186c02222e1d86b919236284ed90c3a61612d8c622601c8c8081aa08c0022b,
0x10164948384336602cdb80c18600c638044b6318898072320206a8233460581281e04e07d0a8102a67300383000a0bc0022b0920886921246eef8f09c40d04101f9c719642c6910310c458030ca0042c8109150a8314548b5,0x14b02fc8a0064ae3e48b8871ac0886c841350054d2ac734ec4cec8a42123fc6482e0500746d8db0562b90d00f432b192a9c82a86dd0b8792aeea45b97c1762a08d8a12b68ecd59c937665c5c8722b25dd299520040b40484f,0x10ca4d00c10407e4ccd410310c56d1d9bb32e54ce61f90c096c6308911e6cc059b701841c218004564e0ac248484948431363ec228851f4274958840b36280fc828652163488188636802865002164084dc8cc18a0b05a853,0x13c620cf38840004e12424226c8090303a2747a0a3246284511df94e4100c8a401441689ca59e540a0d40020240c518a11444969015fa46002558dba4b47c554e41fa0b29505f9f32d4964660821146e00524532c214eb9b5,0x10448090908a2144a90d1a622af04f3a4a0027a8402454bc7946214477e79c421e31060012424226c8090303a2747a0a313848c509e024d2900501c0b8296a20199f13d4200990183ca6109a99648800525a4006a2f41b8be,0x100481d01a190843240d1c60d06a00a9f5186754971c51f46942a0c50582d4298bb1505edd71ab39272cda9db2185cd311d30b00940f02703e854080c300631c021c30dc68c0b0004562e09c1582f0721242424a42189b1f6,0x14b02fcdc00a4aa2d0da8404b6318d980b36e030001ba4a49586287a78050d4092218e4952c97449891cfb9777402d8108b362851cf21275047582a9e92ea764521293184247f82803a95c7593b3580ec6782b13e858078ca,0x13a61601281e04e07c6180318e0110a8103861b889807232020c28ed3063b00383000a0bc0022b092089012121144289521a34cf0d891a402a0a80e9a90340a4171ab39268c0b02503c09c0f800456124111a616c325e10cc,0x13881a10cac63ae1dce38cb16e2348b00622af045d8a8236284dd9973966d4ed90c1721c89c8f22b25dcbc9f3392241248d14867b9299520040b40484f01649443a5226e6c0fbb0a30c37cc48af316800d980b36e0312d8c6,0x10001511584962a03d0cac642e3145b94b34cf0d0a810000124112024242288522b254869328cc3700292c0bf36a2cd2a999168084ea055166c50ec8a42123fc1401d2766b01589f19400864bc218a1e92b8eb3ea9810b00f,0x14847a12420648c089012197889950d8cd256c148596e11669d1d02646eef9098f340644c6986a0463bc290310aeab1198b930c37c0102d4721d0c48af01213c059250b62c0c5a0046a09c2c8343063b0c28ed00a0bc03830,0x122e1dc3ba313ac154ea9994a82fd298ad0e62608d8a13b6430898072320203c8133a61612d8c60008acec2584ac1e909bc5308910009e410092d139eb2a88281902a03a8244d82922078c419e71088141a82503c09c0f800,
0x136602cdb80c20e10c001ba214408629e823a6e00510807e6d4201050fa310010cb13e40c7482a03a809e20292206cc059b701841c218c300631c0202503c09c0f800374908641e84908192310a432089e306b2280183a012,0x10b62c08d8a137665ced90c3a6160898072320203c81342a0411a8270b20d00282f00e0c00005445610de392e3a81548a0063ae8c48b885236284ed90c3a6160898072320200022b3b01dd2091d3700288403f36a1008287d,0x13ac1548b0063aa1748a86b0e80483ba410e6168113c643003d09bc54363348596e0f67591d0264ae171238f446e3050b87c40e4092c8e04922791c8713d2490ec8a21920cc2b0310100b521965466298299760061c005925,0x10b46a9220d634c7d9040c84907d10b07362c93d290bf0a40c52b8eb0ae1f12d8c60b20d0000540b49612a217590008628a919627cd2015054074d48420524406180318e010d181604a0781381f0006a8d30c804486504877,0x11568612500119400921a1118a2a4290313480552392014e8642b902352105030321b0089058821b636d0d00f4328250989840630869852046168fc86014a4345490e18600c638040b20d0d181640a0d46a82342a04000054,0x14b63182c83442a0403c8133a6160000540b46a8ed2440ec358d31d63ec82004b180b89585f85606294c320531de348110224123644725b18c1641a0d50460002a05a354358d30c84b09506d21962e40cf90591443f8fda3e,0x118e010e98583460583c81340a0d42c8340001502d1aa3747683b1a63ac821292135921712b0bf0ac0c5298ad0a63cd0900f432c5d0d88c1b649c3d0120e6c590bac84aa664fa9330ea174ea0554b23812489e3b228864833,0x104e68c0b25b18c854080003546e83b1a64649490921a4b015d6509f054074650020522906481a3b0154d40153aa174d29b90e80483da1418a1e9050324ae171039020ac0c5019340e6260298f30462541281e04e07c61803,0x10f4858078c400486504a1502030c018c7008000d51ba34c9490921a044328642cb0b4089048720243240d87b3ac1d4dc9b80148e8131a402a6d4992391d46a42125417e86007a570b88dc60a170f81e4099b30166dc06235,0x140a0d4838431e61b4d980b36e030f18833ce2101281e04e07c2c8340001502d0ba1f46a8dd0b44881d85b1a62107a1042324849490921a3b2f21081420280c85c14b3fc0ecd103517a0dc5f000070520a214641667475a56,0x110e2ed03032416675248d81700845988628e15c8103f1ec19c828651ea264da00a37206c7c85e190b2ca28c410a120f20803d65508596319627c45962054075019130463bc290310aeb292c99a2924bc1c9550522904488f,0x1190824149100463bd0c00f0a40c50b93524e8e853a1910e2ec2b9023f21804488f14a4345490e3c620cf388404a0781381f42a0402c8340001502d1aa34c7d8f4212434490fa207792050a59e52866412500110422923920,
0x10363e42f03914a64c9b19526e8141a8f30da1641a1b30166dc060000a81687d19a3546e83b1a64108c929212434511030c9794164f996a3f6abc4108a1543f842848146770f208024431cf5954256bc045962252ac41501d,0x11982e50da5859042c6921601e32965a1941241c219b30166dc062150200002a05a1746a8dd0b416c698842524248692a0c8044c648514833a66091a0a06465cae9470ae80c898f60ce148188f513215d651b4014964ad1b9,0x10ac0c4298ef044c6464bca40ef252a9993ea4cca29e324a96cea0553b2f2109ac942a0402c8343a6160000540b42e87d19a3546e8ed0b44881d85b1a63ac7d8841e84108c921252434f2c1f9050ca40c431b40142c8109b9,0x11940081c955192068ec0553500546287a3aa174d29b94ae1703a0120ac0c4398c20a644c198d406a2f41b8be18600c638043a6160d18160f204c2c8340001502d1aa3747683b1a63ac9483d20363481d0c00f4b0b290b87c,0x1086f1c24b153b6430e59b537665cd59c9336b08ada3b2362847d9941762a02d8b0096404059252a67312d8c60f204ce98581aa08c1281e04e07c2c83440a0d40282f00e0c0e186e22601c8c8080001182a22b2e033c1d0b8,0x142e4d42b90240c0c901b1a4162086d8db0f6230158ae434f2d299524867b9198b90040b404b1841224cf491e212654e40683ee198eb87738e32cd38761ae21c5b88d0ee2148b00648a498e29a32aae148a86216a30022000,0x1044868078d9082865049a802a35c439a70ec35411a1502068c0b00042c0886921234845c641aa51e6dcaca8a2ae8f5243164ac2fc390124aa664fa9330ea174ea0554b25fcec8a41920b86c0220500746986a0463bc29031,0x10dc44c039190108a41280008c8a9132070a6f300d0c851e6a00a9ab63669c3b0d710e08c778d30d484c799a302c0010b05334845d3308e43003c6c02243657c6d9f91a61a9098f342a0406a823000858298d6356c6c6d8da,0x11026980a80a05a6a40d00906678c419e710868c0b00505e01c1800048c928d20b41746a8f400216490864b1c1207203404800072c5604b0e6468031174cc715021a52844543c0451908901222322810cbb1c740685c9a9c3,0x14348e925116348895e69033e4164510fe3ea728558e7488004dd00a492360dc86c170084fb95e16e52cfc86014a4345490e36602cdb80c0002992324a1686d05d1fa164908d3a900029246c2453082e0109e41002dca59eb,0x117400c380420007a48f049120720341fb1b872c561ab08a32c3f0bb14e468031c54086d47e1150f02d47b84519078c419e7108014178070608d413a1502068c0b0c300631c021c30dc44c03919010000230a638c8592304a,0x10ec298732160543690d11b352f38c22440027904024950a7ac409380300281693b282024389ba0f48e01325315a95d1b2372f84dcdea1201e2d810a190842e4271a802a69d4813520c310010c963890cb2a3314c4cd178b3,
0x11fe358110740240a00ea5315a34c4887313008c4a9050fa848078c4004864210e9236364208c90341ec7a8cb0fc3acae1db16c7ec6e1f90c041c218a521a2a4871d30b0354118790260940f02703e854080c300631c02000,0x138c9182519a494209118ba3947e8d387579e4410c00f050075099da04674d0a81004a0781381f0008581521a10699ca00e40327d02c8e32347cc8190207e2887f10b1242ac739f736c6e83d1d60aa95c7c9d50ba76452109,0x147e6e8051f313450c98a491b06e4360f922e909480b8042914930b5180110001e923c124481c80d07146b1b51c63d4d28430b62cc318b72967dcaf19326c6549b8f30da224479f90c06cc059b701870c3700008c21853146,0x1232020000460ec218530e628c7190b2460541286d19a4349288b1a44461d58e91043003c1401d4262601185a42a0401281e04e07c00216054868398ce2146609194802865cae94b3b03d8339451a6228450fb0fe7d02c885,0x163a10c2da22048895e687319c70c3711300e464040790268a41280008c8a91307610c2987314638c8592302a094368cd21a4749288b1a47a0054d3bcf352f38fd8dc3962b0d584517629c8d00622a1ac41a6734605889807,0x1494310f42443e6f447a91a00c1e8091150a81d4dc9a47a01cc6711300e464040790260002322a44c1d8430a61cc518e321648c0a8250da3348691d24a22cc78481c80d0120001c51f41143111400c72d0911b1ea1e809075,0x148c129250823ac7d8ed0c43e8008211c97a4444a50140742e0a28c4072294f2080190008a4a893d6e7465a18490004550fe486268a194d14640c198d006a2f41b8be3c620cf388418600c6380414a4345490e000298a3246,0x13b2288648330100b4058813d4200919dc3ca120a29481443f84208a156abc45a533f4164f9bd148a498220003d2478248903a61606180318e0100282f00e0c0f18833ce2105290d1524384488f3f21800004610c29893146,0x12de314548b51d072d091db42641c2182503c09c0f8c300631c0200505e01c181c30dc8a41280008c8a91308614c498a31c648c0a82524a1042d8eb1f60f6695e9abc25031ca426324a96c959ab484004ea0551940092489e,0x1122848078d2044864210d9082854080d50460010b0da434358d49210c24081f82203a4246502905c3200110b46832c238ba042028168b90e402427848000414f0845346710341c97a42cc318430b600c25a22048894a11f5,0x11443f8910c715639c95a8324a6f8dd00a3b415462002372140ec8a42526306482e1b00881401d1a62441189514a4345490e36602cdb80c3a61606180318e0106a82304a0781381f0002989302a1b4358eb0ca36875109acc,0x118a9090f1440283900c94329a38cc99f20b27d58f9495783a5d192818e52cfe92b50639ce212747451ce39f90c0001039f61d47e8911243b6f50c89420283880c9451a6394a00e738851ce380040e3a8a50e82907d58f9dc,
0x159a248dd00a2140fcdc9ae212bf47431f3e8164f99031443f8a5abd156bd4950c72924bc94b033b0154edbd424a6f88287d14e86493a3a36602cdb80c20e10cfc86014a4345490e3a6160002073ac7d8751fa36875081122,0x114e86493a3a28e71d2392010699c398ce42e4d51482511223cc993632a4dcfc86020e10c7986d14a4345490e36602cdb80c18600c6380404a0781381f42a0403c8130001191522640e0a8250da334869250b61ac758fb1ab,0x116a5b0cb95d3e640c8203f1ec19c510fe2162487d87f15639cdd00a37206c848ca1f21786400218a90891aa92061841101d0524410c00f426b30ea85d36a38c7a9a50e8048fda011d6778658da1764a83d9a60ee458438bb,0x138e49d1d0e738829d0c8871761dc8b0572048acb807902668c0b0590680002305444c81c770c84480902200044618c218ba1640845c8d8092345240014864c4a10142967604508a292429229ca28a34c4294a33048cfa059,0x117c000eb12628c0c8911423b44a864b200241ede98753726900a9ab59a6a4909f70cc75c3b9a70ec35c438b711a4598f07319c20d33a4b1c48ec9e21b0ac66cc78db0ea12c5002b0d21681885379891c9021726a71d01947,0x10ac82c4b0db0ea1dc428d710e69c3b1d70ee354119a302c30c018c7008294868a921c1e409a0506a0010320835445c930a60e85182dbd525e7602a9480287552d94557452c8892418e0e85c1295620e4529d30b00d45e837,0x1290050ea93328a34ce9858000758a31423b4528faa910f494c322571d6348112162423657d1a802a4a0639a5152494df0c40043259012b5ea32d0c1db4266ecb40aa1fc1e80914326048d820a32501cc610331a88081921b,0x138a39c5a9f70cc6cc059b701830c018c70083cc3699326c6549b9f90c00008b8ca1d47d0a4bd61007948e1eb3e43900c83a17038cc98331a00e5268e943e7a4d89e310679c4203517a0dc5f0001cc3a8a49f35244bcec055,0x10642e0e5a2611694c1d9d40ee214e38cb0f204d0a8103861b90283511223c1a8bd06e2f8001174142101c072104848fdb210366e0050c80046d44c8c51b23d0338f72ba658919bb1f666d460fb4447e82c9f3524664850f9,0x1354088692320b48591b075644194da00a2080fcdc81b2123286400218a7a085ab637670cd980b36e0308384318600c63804000328759022e20483d88c0ea3590d00f3881a10c89b39224d0403242e5ad038bb4063504308a,0x12701501895747a15c2e25617e94c56a55168849478c40048acda84b3483240d1ca0d014d331a802a7146b1a5372554fb04705669c3b1c719689c2523504e54ce605906896c630c300631c021c30dc68c0b00022e3292c1c8,0x13b0154fa8d33ca310ea9e31ca878429480ee214738b53ae1dcfb86619633ceda2e3d67c9059a242a0403c81340a0d44488f04a0781381f3f2180f18833ce210e985800045cfd03b28aa4d1e23a04c568dba390e8564bb848,
0x11d645ca42197ae2610900f0e40490c89b0eac890403246e76d0b96b40e2ec4308a4362b8459620f67bc2d8690540751992d4063a46984904618481171356778750191c664c4196a392478749924b2668148a43e4164f4080,0x137206c7c85e1f6ad4dd9c336602cdb80c1e61b4000eb1ec3259194d284050f905928e71cfa96f40c0c8d201541226cd4842296445059a2356779018e92045c4658cf34e1d8fb86628aa4cfd9d43f2181028353460580003b,0x13ee198a2a933f67503c81342a0410283511223cfc86004a0781381f0000ec110eb22e765ec0ab3700287c06736a1007a8d918800864b231f6ad4dd9c336602cdb80c1e61b46180318e010000ca1d63d9340993680287a067,0x139224d0900f4100c91b9db42e5ad038bb10c2284294a3e8164f994d106640a1014432f5d0d8ae1165883d9ef0b61a41501d4b2668a492f052290a5911416688d59de1a6125018e94664b48117128e15c7b26819633c3b885,0x12d47c82c9f52667502a9d97b0515499f70cc75c3b94b22276d171eb3e47ecea20b34480c749022e251c2b9972ba3d9340cb19e22447a0506a78c419e710864c9b19526e7e4301d30b00001d8221d645dec8120eac8839898,0x12227acf91fb3a882cd11e310679c4208911e8141aa150201e4099a302c0940f02703e7e4300c300631c0211300e4640400007608875a9411421c5d88509022d19a060647904019a246824a71e93626648514802850ca6883,0x10648244da1801e84c4c07202485c62a1b15c22cb107b3de6980a82a03a50ca68832d46a40d02905c7c82c8c80047d4619a50a8314160750d6450031f735e1dd281177b251c2b8f64d080c749022e26acef11b2b832c6794b,0x10ce35c7c1b50803d46ca1601e310012192203241702803a86c5e0db2d20acb10d50466cc059b70183cc36a1502030c018c70080940f02703e000650f81ec95909022116f68d89e81005200a1e5090514a408411421c5da06,0x145c8d41380505e01c181c30dc5cd3125b18c44c0391901074c2c0c300631c020790263cc3699326c6549b80028c0ec8b0322849087c1983b09207b1262ec958e22440e448843bdb044364280d30c86e0052520f46ec3f8fa,0x15e42cc828032a472c5604b0e65d12625217e4680323b60a5ed2d0bb73e954cc91525c4a9901d40aa964ad1795f2024199d746271d288c80041d8090c51b22d49487534a3d0338fb4b01ed7a19a2468dced99772832c679db,0x11f419c7abdc36602cdb80c0f204c7986d0001c87c0f60ec6e04e1683740283d01236a2643a9a536602cdb80c0f204c000720ec6e07abdc04c8e46ba3314c2e0108420002dcfb8472cc91800a4b1461244800a05a72034045,0x1276590f59f2066350398c21068587196d246c10a19304264d12185f1d65c4818e919633d0a8101aa08cd181622601c8c80818600c638043264d8ca93711223cf18833ce2100003b406525670e33680283a0123761fc3d9f5,
0x11880089c9081b21406481b3702703bb9232c48d0d8bc3368cc6d96911422843bdb4ae7e8d39ad2eee94a39c226ec0093ba222e2d47ba1d1cc0652298438a8087291c10a120f2080492a24f49b13b24bccc90a1f271474a1f,0x122a0b09a90634a2a46d9bf1b21409c908370028dd87f36a1010a81011223c6a82334605889807232020db80c36602c0003b4063147d8e77ba03d0b8f84321086b0223500546984435611499018234018d28a926a4188a82c,0x10160009d20318a1e85d0da3748a9231c8490128c51a77bc2f10d00f1142290b8f810e8550c8421ac088d401510a52069844356114a20142640608d00634e6b4a39c226ec008b8b5276590a5911106858a19304264d0a4ace,0x128e9583d136030718342530c84cc221c51ac3481107402489c858d72322dca58771ec14c8987318490c2f93520c72cf110a3d040c748b90d8364281392106e0051b50801641a1831d8614769c30dc354118790266dc061b3,0x1454918e424809434cd3be00c89483d0d204495c758d71f036cdf8d90a06e0051bb0fe6d4200d50466dc061b3016000628fb42ef7c5d0b2042108000b53541149324400292c7105a0621549c04915e6206f8570b861cd8047,0x10904e1228970a80c4aa9f60b65e03a012314f791390b0ee3d8299130e63092185f08e3c49b0182661109c908370028da84026a4182b85c2ae8f52b07a4a6190a99cc0b20d03c81336e030d980b0004e9018c50f42e86d1ba,0x10e63092185f20a1f49a90634a2a46c8502124749c908370028da8400961ccd58450f204ca99cc00a0bc038300b20d0d181636e030d980b0004e9018c50f42e86d1ba454918041c84908588d8d37c26dcadac02b25dd25001,0x148c020e424842c46df10120ea7d83bac52a86dd1c8742b25dc240004662e4218700040b4adac001628d2500148a25c2287b0a80c42d856434484d401534ef80aba3d0ae1706b97e08e3c52b07a26c0612986426611029913,0x10ac02816a1a01e00ca92190849483d1a802a95c7c9a723215cab8d604434df09ab08a14c89a1326890c2f9a5152364281b80146d42005906801417807060854081a302c354119b70186cc0580027480c6287a174368dd22a,0x1456650dd87f1b66fc5d9bb0f67d49d964296444f59f20e63087196d2864c0759712063a4658cf292b388a82c36a100e186e0f204c89807232020f18833ce210d980b36e0300003b4063147dbe312e9100085406292c5185b,0x14264d10d8bc47669d1a82742a0403c8130003686c0744068c84587a7c8358e20680e8048e38cb0ee2148b006236f890bbdf492814e491e012491239b33d0200a30143ca470a2a1e1c806473bdd1d26b8e59e2370028851e8,0x116618c2185b00612c5a92918a364da899066350398c2012278248d11723609ca851aa08cd980b36e0301a8bd06e2f86180318e0100282f00e0c0000f61b43607aa0349288df28ea4700990c00f46e3950ba080ec048398c2,
0x1452094f18833ce2106180318e0100282f00e0c0000da1b03d50180228e925f31642740609984426a5582200026e6f42391216c084690221764106b93d3740283b09c0742e0dc81b1f21781c8a5190008658470965180502d,0x16484f859021464f905d9040f65a04508a3740285b8c910a120dc81b44c090f2080190009159253d6204658470140b511be53d28145c8d80122783a9a516a4a4628d936a26512a23106858439491ee15c4488f36602cdb80c,0x10b20d11a827000148242384741282d0b3450611220013c8201258a33d62040502d3d2648048331d0064640021d670c658aa18a36472a7e1c65b52185f3c620cf388400a0bc0383018600c638040003d5018021cc919241bb,0x12922d4948c51b23953f1b513214c8988342c38cb6a430be8d41391300e4640408911e78c419e71080141780706030c018c70086cc059b70180006d0d81ea80c0114764a1ec2a0310880002b8c108e3551b0264664f8218ba,0x100c8dcbe11711a11c890b60422cd140bb2b016c7104b31c8ecd3a4a00222845245308214241e41008e4389e92481242780805a7ad1c91b0fc02c238ea032328010e935c3240d8b90d86e0051bb648925f324736639ce1087,0x100010c5323204c8ecd3a1b17836cb485322684c9a04909e32419a390e29647004b31c16c7104722445c469a72968dcbe0c300631c0221502044c039190101641a23504e001018094962dc45b2600010c530450c48c813114,0x100e464040d50468540805906879c421e31066549b99326c22447800406025258457ce2e01dace072934198d406a2f41b8be00080ca49861689518b8c4004860079ab08a32c3f2170f835cab91a00c158189150c41543d844,0x11c02ecac0f70ae75cf20db2d286c5e0b764c2cd1423b34e12cc705b1c48e43884909e14c898f93c06609199b4662284508729220d0b08509065d43946028524c3143260514621e41007acf39e924852cf29d30b096c63113,0x10166dc060f30da30c018c7008000710c81c83987b0f8236fa0cc9d40aa9505f9db16c94c3211a00c3481111710a36447076138860079b90d895c2e2170f835cab8b8042158189150c42d4600550f61cc6121326876451259,0x13ce2100020301292d678f634c0543b09c356368dc86c35213865002170084d285418a0b05a8533460586180318e010000721902e87b0b61643e08abe90fe6e8050fa0ce6e4d71b50803d46c8e8032310010eb2b832c3f1b3,0x1114228cba871ee15c739c210e524a301428a3107291c10a120f20803d679ca59e51765602d8e2096638299130e630841a161c65b4a19302926182484f1920ccf49244721c47986d22601c8c8083264d8ca93711223cf1883,0x104e44c0391901041c218f30da78c419e7108001018092346e47b1477d4ad47d0671d40647ab251d26b86c8500061c0dc09c0840003b88508e0ac8b00622afa48dbe808af9c7c9e01668a0cc12316ec991d9a73368cc6d969,
0x12dc2ecdd91600c4281f8fa0ce4552a9053823d53f0e40323ad1c9ea100794c20b53541544b84524c91000a4736639ce105322638cb69031d290c2f84909e7a4922390e29244f24b59e2e4360e935c3e45590923a1641a235,0x100080c0485a0941094a96648c0042300048a25c2287b00090824248494128210553d21ec2a0310880002b96708e4002c8340001482405a0941091394406215c6085b1408d81304a0008cc9f0431742c8108b711a11c15a3b,0x10ee394eb94322e1291b02644c091198a644616cec8a24721c4e98580f204c898072320211a827452094000720128a88a22447410d939264880042200048e3d0238e10ac0c42a9e90a644d2185f09213d2489e496b3c2c834,0x120e10c6180318e010001021902c85a0b62369a40a9a51526a4270c40042e0109ab08a32c3f0bb14e468031a721645c251a302c30c018c700844c03919010000640b21684505b22752c174ea0550e8048ed8b60f63d48d006,0x120a1f47a8d91f245c8497b352138dc86c3f21810283514a4345490e20e10c7986d36602cdb80c346058000e634c7d90320a172315680923740288503f36a1008287d3721b08497b1880085c0211961f85d8a736602cdb80c,0x106a2f41b8be36602cdb80c18600c638040003209a0e634c7d9031364142e5941401c8064fa0591d2530f99034100c8510fe4063a47191a14e2c88103f1ec19c858921f61fc558e73f6804759de374028d501536a100d28a9,0x138e32cfb86636602cdb80c3f2180e186e06a2f41b8be0001148b9362746e81d20952e0c9018e94124ec8103f0702e0828650667c4da00a264060dd8aa2766b0858d207633c6500218ab40dc86c2728688497b40a0d483843,0x119e4d4ab07710a35c43a071dc89c250470561543d8d5046294868a921c0d45e83717c8141a80008a45c9b0da4144e8dd0cb652028da960372420fa059270060fda263e6340999f13941a0190b839224c1c93b26a558e29a3,0x116618d1102444e129128c84565c02382b0aa1ec6a8233460586180318e0102c834452094000c808a45d23b2a1386e4280f927e360110d30884c80c0f71644e5788a61fc0e05c0a32501cc610331a88081920952e2ad0c03b,0x122e2ed0520608a9189b1037d60886c8411a6124d40152047a0d28a918800865b29376410d592a2766a485a341740845cb284162586d8750b40c49b9090ae3d05a8c026a5585b88d1ae21c738b534e1d8fb86640e3b829914,0x13d042d1a1bb2086cc059b701841c218c300631c020001763288119e2807d02c8e40327cc4d0eb5287ecea2420020e94ba4940c3a4a620806480c748e323408c308e716a7dc3313b3526ec8224b2b0914931f90c08141a800,0x144a321158a842a0400282f00e0c11a8270b20d114825232020898070002ec22936206fb40e82b0d20a41705a062321950571e81543d82503c09c0f859068000229170a408923bec0ca6d00510407e6e40d909194320010c5,
0x10140b50c8ea0121c51c02646e3050b87c0ac0c504a974362082d896076689053eb48efb11992d0461849d9a93564a8dd9044764ac3b88534e1d8eb87740e3b82382b0aa1ec0184b0a64511102444e1288b00622a1888d8a7,0x14965609a95638a68d2292638e32d038ee08e0ac2a87b00612d1102444e1288b00622a1888d8a744a321158a820e10ce186e36602cdb80c40a0d40282f00e0c114825232020898070002ec22936656b25298ad3b65d10900f,0x1354150e22440ec358d31c63ac7d82908648c0a804a0b7dc0fc8499520a194e4068368028e5983372421050322700610185f2667f12100148eca92489e1920cd04a970100b41d8cf01611c6519e206fb485a342766a4dd904,0x110679c421b30166dc061c30dc41c21a0506a014178070608a41291901044c038001761148132c47e7ecf30841147698c0834ce82449a170f87203405606286c411cb30622cdd05b12c7a49224913c224479c30dc1641a000,0x133c3ecdd90b4686ac951bb20892cac1c53469149307710a35c439a70ec71c659d70ee7dc332071dc11c158550f600c2585322888812227094458031150c446c53a251908ac540872f491c8493665674c2c0f30da7e4301e3,0x102852cfe9470ae7682a8f60ce754998f53f6514620f91567d02c9e41006e0051fb44c7ad129b50ca7283410407e7244994929c4249620806482df72030be7cc4d14326290800a4913c7a4921d91440201682b13e02c238ca,0x12627ed132420027283424940c7244994929c3a4a60fb3766ec8224b2b0714d1a4524c39c5a9c71967dc3311600c4543111b14e91c8493665638c8d1026583cc369b30166dc061f90c070c3711901044c0380017611504bef,0x144a3208a8620aa1ec8d8a73564a8dd9044562a11d92b42a0400282f00e0c11a8270b20d10283545209489807232020000bb08a61c2b8f60ce5180a0f915652d2b1b80143a80c9b52c0514698f53f6394a01f40b27cc4d143,0x10208d4138001768686505765ab25298ad3b65d10900f0140b50c8ea0121c51c02646e3050b87c0ac0c50d8820b625905032412fbd1992d4063a48132c0a64500184b444091038ee44e128eb87734e1d83b88508e0ac8b006,0x10a685912b2e0366e0050c80046d47e0c50f48901225315a88c2da1201e108002191d41243a23804c95c2e23718289cb3a170f811c7084b1e06ec8222b1508ec9584530e8cc9690233c6cc059b701830c018c70088a412a15,0x140644c219760963c08d8a73564a9158a84965602298744a22d2289706a2f41b8be40a0d46180318e010fc8603861b8d18163063b0c28ed22601c8c808452094000bb0aa14df826622c018d294222a1e0898072320200011a,0x10724ec1d8cf06634104032194008f905941660c6481a40e480fb99b3f6a2ce50683500552300131437cfa8c338a3e8d285418a0b1248d1392240c48af2280182400038e3f4d390b30e6d08b84a08e4011302448684511914,
0x11be00816a491a28e43a18915e02427a3b25692cac00b08e0ec679873681d4359f51864500311709446c5383517a0dc5f20506a7e4300790268d4139831d86147680505e01c1811901044c03800176911050cb44e125f88b8,0x108e0ec6783517a0dc5f20506a7e4300790268d4139d30b00141780706044c039190100005da4441432d13ad12760e05c2080640cc682031847c82c87202481c901f73361dc72a460028d8131fb5161ed3c2433dc8cc5c98a,0x11847c82c87202481c901f73361dc729fb3cc1ed09a460028d8131da0aa9244f2390e27645100805a90cb2a3314c00c38042000125f89f5186754970750d6450031d728645c2504720012c7811b14e8ec95a4b2b0114c380b,0x11969a8fe94a0287682a947364514621d74627d82c9e41001d8091fb44c7ad1287b424728341c9126524a71d30b07e4301e310679c4207902670c370003b07a0e31423e41d0e21d43e81c904b2f2760e05c2080640cc68203,0x13d2490ec8a209213c0402d08616c0184b44409113ad101611c258f023629c9d9a94562a11d92b4965611288b48a25c4488f3f2180e98583063b0c28ed0f204d0283546a09c898072320200282f00e0c1148250002ec2aa0a,0x13ee6d89c9813ac154c40df3b684cc5a780f4048438bb0ee45903032412cbc41a170e6390fa8c33aa4b8e28fa0ea1ad190262280190185f3e6268a19312667f11b8d538e51cc39f426e3c48b82b4847a4231384922791c871,0x11900090c8ea34a1506282c0ea1ad1c0262280191b8d522e0ac8d8a73564a91d92b0461851992d2046790a8100f204cd181604a0781381f18600c6380446a09c89807232020000bb19411d3588a11694c429d73f41649a018,0x13564a9158a849656122897046185018e920467823a6b1969a8fc8603861b90283542a040d181604a0781381f18600c638040002ec2aa0a424455f909842403c3901242e3143b8f64362b83d9ef34c0541501d3520681482e,0x1044809091a63ec4e0c424842c325f98593e6268fda26484004e506848e480e3a0340c0c9248d13922410489b0904e10c00f44e42d0b8c53ee5790d8ae34c0541501d3520681482e190008fa8c338a3e8d285418a0b0258f0,0x13e6268999fc4840052392040c0c90489b43003c9a9823ea5bd0d8ae368028d2015054074dc81b3520681482e2766a4d592a376411259583063b0c28ed3f21810283542a040d980b36e030d181604a0781381f0002ed2220a,0x11e41209c2270947dc331a70ec458031157e412c7811b14e6ac9522b1508ec95a4512e08c308d309280c74a3325a408cf0474d632d350c300631c0223504e44c039190100005d855414849980df316a2cc39b03f41649b018,0x13b494c56a126600d45e83717c7e4301d30b054ce608911e1e409a3504e014178070603cc368d50468a4129b30166dc0611300e464040001761550507618afd0549a451e310010c97e685c3ca3604c92468a390e862457939,
0x109e00c258f60ce36811048270888120f9156364282270947dc331d723e55d1e8d71f26e00511600c9583d1b5080454160f51b212c780fb37646c539bb2088ac5423b256894458d30928cc9690233c11d358cb4d41cc4c083,0x104e07c6180318e010000bb0aa8283b3f52225280a03a17050ca68331a07c82c94925e0e4aa9fb60e7d4a51452907602a95a36e210451d50ba554fb0873b676cba0740248d81300a05a51c2b88b2d21ec93a390e8564bb809,0x134e3d88b8850ecfd465a6a23629cd592a3460586180318e01089807232020000bb0aa829360120ea38c3d9ef3680281501d37206c1482e19000862bf43764101186120467865a6a0e6261093300f204cd980b36e0301281e,0x11ea264f98d02667c4da00a0642e0dc81b2725647c85e072294258f01f66ec9d9a9376411158a80766890526c3063b0c28ed3f21807986d36602cdb80c06a2f41b8be0002ec2a8c9662068d4015190008d285418a0b08a006,0x144a22c29bf00b62590526c4520940282f00e0c0000bb0aa0291cb3319c1c8092170f21dc7287b42886c41079026001058740548dd990df3122bcc5a8b0904e0fd05944e220fb9af30e6c0238f11ec19c9b0183ea5809a982,0x105627c058471940088286518a1003a8e32168d08d8a74764ac3da1439660d0526c192cc4e186e22601c8c80820e10c3c81346a09c6180318e010000bb0aa6d59a02444e5111184b0861c00102d0921d0048710963c1158a8,0x13961cc7204314c00c5c84b1e046c539ab254114c387b42886c4121502068c0b07902644c03919010014178070600005da0b0148cdfb0fa3881a08a006392654e3a5122e2148403f0ec0488192d0e639119026472ccd1bb32,0x137646c53a2b1508ec959cb306829360f91566e0051b56686ec821c30dc44c039190103cc36a3504e6dc061b30160005d855196fdc2121801e6a00aa1716269c7b0760246942a0750d6450031170561180004909e02016a13,0x13c620cf388400a0bc03830452094898072320207986d18600c6380436602cdb80c0002ec2a9ce1207203404827071c65a27110458030f60ce7146b1150d63d4d287466411c6aa3604c8cdfb2396660ac4f80b08e12c780fb,0x100612cfa9403ca470a2a1e0904e1110241c80651388828e15c73a1d22c0187b06722a0b07a8d91c64686200208e9ac8119e196fdc7c8ab1d26b8dc00a36acd064b311d68810526c44a22c258f01f66ec8d8a7376411158a8,0x118600c6380436602cdb80c0002ec6511746efe4188534cc16c3a9a5152368110c4004364280c903635c4385718285c3c859068354118c300631c020000a83286911746e6e5fc0803d2634f58810706740502d292f580484f,0x14664b48119e0b20d06a8233460591482546a09c000bb19445dfd0690b40c41501d0a64501482e4440906400244a3f062840368028dcbf80ae304dd9044562a02a9ce046184698492046791384a0b20d01281e04e07d14825,
0x103e30c018c700844c039190100005d8ca39ecb42b03143636c2d8751b40886c841350054d29424480911185b0a65d8210000921d11c02646efe51384a34e1d86b8870963c0d592a4562a11d92b08a61c2a9ce08e9ac69849,0x104a0940f02703e0005d9150a6b488a0520628881205765a89c85a1b15c16c349a602a0a80e9a90340a4170c80048943c1a50a83141611400c45dfd0230c2408cf11b14e6ac9522b150154e70590688a4129a302c0940f027,0x11d8614769a302c1641a00017645513b35308911689e410082cc19eb44a728341c9120120001c71fa11c801e92ea8981202803a88c8a0432ec08c7784b1e08ac5404530e0ac4f8ca39e7147d2250f078c419e710870c37229,0x114c4cd178030e01080013532c4e4c084915e911689881be86c2b20b12c62cbc0db0ea6a00a85a06269c8598736815cb384720012c7813b3526ac9523b256114c385539c02c238ca39e6942a0535a48d41380505e01c18183,0x139c6942a1ab2548141a9c30dc354118590688a41280706001417a3504e614769831d80005d915352fec2121801e6a00aa171f069c8ca1502068c0b0003546910d2121ae53c3ca162428d8130d72fc8e43893603002016a33,0x11e271ca3a472cc36c3aa0b12c4e4c09881be62cbc1873e835ca7a133968c8132371aa8e438a3b25686c2b05a06215c708460001242780805a00c2580b08e328e78430b68881222766a8943c22b150114c384b1e014d69055,0x13f21806a82342a040d18163063b0c28ed46a09c2c83400a0bc03830452094000bb22a8a42fa0206490800a09126914cb1c80d04d00c1cb4244cc2207a41081c9a8d2044858908d90824ecd4a4b2b01d4359c51f49244f137,0x14640982d03148e5991b8d530e7d09b8f10ae384230004922791c87109213c0402d08616c0184b44409113b350a6b49128783ea30cd28540963c09d9a93564a9158a84764ad2595808a61c2a9ce01611c651cf11223d02835,0x10002eca51fa1f0825fe08a10e2ec45a5340c0c8fd05940617cf989a4840052299610a75c9a0182661106902241226c6c88e43003d0b8c53ee578d3015352fec6b94f272604c40df42672c41a17436159058963165e06d875,0x111223c2c834232020898071aa08c000bb1b03690b9357fa15ca30141ec19ca28d31ea7ecfa0593e6340a1a100642e0a494e0724ec7d9bb07633c651cf3ee1988b00622a8a48d8a71e61b4fc86006a2f41b8be23202089807,0x13764101d8cf156860651cf3ae1dd038ee08e0ad1384a10e5ad2b8eb106399298644162582d0310ae1f02986a1a40886b88722c0188aa2923629c2a9ce1e61b4e985814a4345490e06a2f41b8be40a0d52d8c636602cdb80c,0x145246c53a2904a6cc059b70184640411300e0005d9397fc8203a9a50f684c7a0673b41547b8b23b2554530fe0702e05192806635101032412ff0ea9994a82fd2c8cc1f22acfda53296760dc00a114228da98210a75c7d9bb,
0x11ae21c8b00622a8a48d8a7272ff86c84146a09c0282f00e0c0c18ec30a3b42c8341aa08c8c80822601c000bb3528686d3ff0488947e2230b66d0050420006e4840491e412c781bb2088ac5404530e11c15a2709445803115,0x10b20d00282f00e0c0000bb0b410e000714700980402d46629801870084000248af31037cc39b026c0609abfd3165e02d0312661102986a46e1e42b87c1a40890b1210963c09d9a94764ac229870aa7380584719473c2382b,0x1087000258f04764ac229870aa7380584719473c2382b22c0188aa2923629c2c83446a09c0282f00e0c08c80822601c000bb34816a0082646e3051c8710ac0c40402d466298299760061c11d92b0aa7380584719473d1a827,0x114e12c7800505e01c1822904a44c039190100005d8897fe86c2b0db0ea16a009a802a6ac951a70ec4580311545246c539a302c4640411300e0005d9a48049982903142e1e42b8c146c099198b90040b51c87401213c24000,0x10fc328010c90342e4270b51d0314549150a8894a122904a2ec4491300e464040c300631c02000454694d4b3609e1200000805a10c2d803096888122252846920122709411c1591600c4551480b08e328e784530e8ac5411b,0x148a4982200008616d038ee0aa4e024872170084598634440911294216e2345a8e8096281158b044e1282382b40a0d4fc86020e10cd980b36e0305d8894520940005b34a45c65c030c6888120b204289c250b711a4580311b,0x118e0105d8894520940005b34a45e020191d253075a804100c8fd0591c64690185f3e62688103f4840048286548e424da00a26cca4dd8aa2766b0858d21b61d50589649638872b013ea5bc738b53ee1988497b3721b1248d8,0x119700d038ee38a68cbaaf20aa4e0220003721b0bcaf81f245c248721700845986308616d1102444e128e38cb16e2343b88508e0ac15869096281158b00ea6e45a8e818a2a5129423861b8b9a620f204c1281e04e07c61803,0x12320200005b34a2746c2480022e010a472122dcde936030914931352ac2ec448004942d09c1324842c89d045530f550489324eaf8e40682ec930a385714e2c8e5a12356698bdb911ec2703d0120e61681101d0520b864002,0x11900086587e0f63d48d00622f0108a85418a2a45a8e80ea6e4158690962806d8753165e1058964361591d93c4963885d88906a2f41b8be46a09d028351aa08d0a8103063b0c28ed0f204c1281e04e07c6180318e01089807,0x126e3c45b91208c00022a982765901d0b81664f8218a648617c198d4266111190264040c8690224723a90489b1b2238248af43003cc40df46e3950b8b140e458c3aad1ae4f43b0124262543985a0440749c9590722941482e,0x10b61106484826c4e921c05028514699492147d02c99824652cec1f735e65cae88a1143d84e14738e21c5d87722c7e43019326c6549b88911e000cd0f83701c8411423e4210fd20766e005229964923609a01817008523966,
0x100080c2f9f313450c989333f810cb284b14066cc7a0b12c86c2b0f90bc424651392b26e40d8730b420ce99030c284c4a82203a0a41702b0d21e40991300e4640421502070c3720506a41c219b30166dc0602703e0940f000,0x103c0002d8441922e43b21780c2707b9f80ee4f4000f83701c86ba430d61d00911400c1dc5891b158858079ca0d08644d9c91268201920766e714f090407e7ec7d90b1241ecb41ba0146d4c10853ae71ca39170564d00c046,0x11642d0241360ec9188dc0700c45c159150d61180007402410c5311b08a1ecd323204c6a80aa370f269c6284b1408ec9e1a513a6a40d0730b40880e82905c0ac348490e48e46b91300e464040790268d4139a302c09c0f825,0x14704d83b0478105049d4053740292129036a38cd30150e8048fd8dc3561143d8f5496388d289d352068538b21ec2707c85e37206c3985a0440741482e0561a4d980b36e0305d8893460583c81304e07c1281e00016c220c9,0x113a024199470ae7dcd7949214660919972ba3d84e0f90bc6e40d8730b40880e82905c0ac3499b31e78c419e71082ec449c30dc1e40991300e4640400505e01c1823504e6549b99326c09c0f82503c0002d8441922c85a048,0x142a0401381f04a0780005b088324590b41724d83b409188511319e41009098e1e923c720341cb4246acd307a0247d4619c51f41d43591400c46e039eb102028168031728c8132472cc8dc6a9c728e45c15a3b27892c711a5,0x14040c91202440e3b91185b0aa4e02100008f0210489b43003d0bc0644e220538b21ec270258a04162590d8564562c07c85e37206c3985a4262541101d0520b8158690921c91c8d714a4345490e36602cdb80c40a0d514825,0x14764f1258e20722949c9594262546ba430e61681101d0520b81586937206c7c85e0921c91c8d74923601a8bd06e2f9028351aa08d1a82742a0401381f04a0780005b088324590b41724da050e71543f8dd00a1464a0da8fc,0x104e2ec4482703e0940f0000b6110648b216c2d19c01826a6589d9644880041d0b848e5992185f0663509984408c001010321a4088218a641226c6c88e4640990c00f46e3950b8b140e4583b4090962806d8754162590d856,0x104c90cb2a3314c88c2d84200091c848471e24da052491b08e46b8490e42e01084b14082c4b21b0ac8ac5823b27892c710f90bc6e40d8730b484c4a82203a0a41702b0d2294868a921c6cc059b70188141aa2904a85408235,0x103e0940f0000b6110648b7672248dd00a2140fcda8b320a5b0d980b36e03083843000420dc10216a4e4738aa1fc6e8050a32506d47e20206481c772240488244da2711029c5921801e3d84e05512e85c3c8771ca91000a36,0x142a0400005b4248c83bb3a14c8c8130420008e47504915e860079881be85c5898755a1d84e2372f83dd3d84722412c5018b2f086c2b23b2783e42f1b90361cc2d21312a0880e82905c0ac34a3504e854081831d861476827,
0x127c84c4a8f90bc1cc2d2230c62c99c0b76722d49c9030c20880e82905c0ac349b90364246522b16068c0b11300e464042150208a41282703e0940f0000b611064a398163a91c02643003d1b8e542e2c50d8564764f11a827,0x12788141aa150208d4138a521a2a4871b30166dc0622904a0940f02703e0002d844192620229aa02a468031a718a45c15a1601e118002191d41243a04b14086c2b1a513a6a40d0431744543c22404889c440f61381dd9d233,0x10f211c6aa3604c8e605a032502887f0ab1ce6e8051b51f815445a2404889c440a71643d84e0776748cc9f2230c62c99c0b76722d49ca1312a40c308730b40880e9b9036424650f90bc0a41702b0d282c4b21b0ac8ac5823b,0x13063b0c28ed04e07c1281e00016c2221908c2cd698b21ec19c530fe1f69f055a181e61b45290d152438000f41443e0659ea20c4d00c0c40044eca08cb15430c018c7008000641322704d8dd9611368201921801e81c77217,0x126e6c0c30df392240c48af2723c8240004a6415118632666a0218ba096280c5978416259158b01926210489b2061841101d052440158693a6160898072320201a8bd06e2f8e186e18600c6380436602cdb80c40a0d514825,0x12282dc6e8b63b41548d0063b25548b8cb0702e0e3068076590eb91f3967889d0184ac1e8851e826a418620021967a87c8ab370028dd9611464a0198d44040c9038ee3aa984e2a0436a3f08a8781ea88c2a88b448091139b4,0x116092c711a513a0cc6a0e32da50c982430be524c303517a0dc5f1d30b08a412879026354119a302c0002d8440e48486c1a808c3a0628ea37489122203237030229aa02a468031a729645c469a302c44c03919010000d21a8,0x13948908bc0d2225280a03a17051cd98392aa918009d80aa924689d723e120002560f410c2d94543c7542ea530c8888120e40321d0090d204489c858e735a1dc7b0d729e6980a9db16c6ac2287b1ea12c500db0ea86c2b22b,0x118600c6380442a0401381f04a0780005b0888590904637232a07068392240e28d60900003a01208616c3d9a6444090d501544e128e38cb34e1d83b885096281158b034a274e186e0f204d148253460580005b0881c8d4046,0x120a1f475971188008258a01b61d4cd98f416259158b04764f1258e234a274649880e63386c88e3521090489b2061841101d05244015869166b4d0c00f4361585c86c1d26b88491d40a0d4d181622601c8c80817622483843,0x111268c0b1070868540802703e0940f0000b61110b21208c6e607b1e48e480e3a0328e71c53a1910e2ed1390b1ce6b43b8f640c0c8d3015407030d58452340188bc0d48a6a9128f71680845b8dd396788dd8922140fc8a82c,0x10ec2dca584b1408ac580c93108a41291300e464040bb1120002d844204118590b434f040108b72962d4b61a602a4101f9ab1b442c690ca81c4248e8b90d86944e9a908440c3082203a0a48802b0d22cd69a1801e86c2b0bb,
0x112c86c2b22b16092c711a513a324c41a908440c3082203a0a48802b0d22cd698bb11244c0391901030c018c700868c0b02703e0940f0000b61110c846168cec2da22048108002250f01243911400c46d348b804289c85917,0x122a14c5a33b352108d289d40a0d5148251aa08c898072320200005b088864231bb35704566a065a07dc331d70ee39c5a8d710e89d4b0b8042458030b71ba454160c400446c228cb1b46a80a9a782012c500db0ea66cc7a0b,0x148c0049b1614923449c8f20900012185f08616d010322661111102440eb346902244e128fb8663ae1dc6b88722c0188d8450561a4258a01b61d4cd98f4162590d8564562c1258e21926206c88e41226d128f748a6a85b8dd,0x11a40891390b1ae53cd3015357044dd00a44a3dcda8b3168cecdcc0f0962806d8753165e1158b034a274649881b2238d484243003d0d8563063b0c28ed4520946a823346058d980b36e0310a81000016c2221642411a09109,0x11126cc059b7018354119a302c0002d8c80e48486c1a84109608112216c4589b1381646aa099ac2740606500226a6086284018600c638040003209b1382646d5369b030c37c9b1613122bc9c8f20900002185b26611111024,0x12fa4d4de1150a6414b60b40424248e8b90d86e0051b54da6ecb0a530c84cc220d20447dcaf0771ec35ca79a602a36c3aa0b12c86c2b1a513a0d45e83717c8141a9d30b01e4098c300631c0225b18c44c0391901041c218bb,0x100830c0191901044c038001901c9090d83508212c1022442d88b1360b64e0594141700cc6a0392aa808191d80aa81d211d50ba1d0090c400475c8f83b2c87ec6e1db16c1ec7a8eb56c32c6925617e4e80c11a00c4281fa55,0x122411a0912355240c3082203a96503a091366a4210d911c0a48821801e62cbc23b278324c407319c0ac34a1b0ac8d4139831d86147682503c09c0fa150200002d84447085909415058450030c400446c228cb1b46aa098c7,0x144a1e0ea92e16a14c3a86b452094e98581762243c8130008a8391d80ec2d85c1155a81ac8a0060e80488d8450f6698898072320203c8130001c83b1163569120a0b327c4e4c0a3204c6206fa371aa61cfa1371e245c158b7,0x106e2f80282f00e0c102835452094e186e2e69885d8891e61b52d8c63a61606180318e0103c81322601c8c8083460580005b0881c901252250760f40460ec2d89313627035e0b14344c090eb05544618ceda131640843d012,0x13ac154dd07a4aa2d0929be3aa174e28d62eae407a9a51880083a0123b62d8e58ac1961f83d8f52340188aad4172138d40153569112b8f934e464bba3822e21c7b9f8096281058964562c0d289d192620f18833ce2101a8bd,0x128a310a59113c82001d0b83d62041c93b286a040502d4100c8910c700612d03a032569691102438c1a0bd24c44a3dce48902f27cc5a021090000a49c51666a021a2f0667c47c0670123811394328e790991611f61fd2c0bf,
0x104a0780005b1908590987624c35a0b8bf4ae47d2a8b43acb30620021962a8dd00a3aa174da8e30561a5298ad3721412c97f1b0088698911b61d52d8c618600c6380436602cdb80c1aa08c0005b19084c930d614c1d59e014,0x13765a0d59a62363d43d0120eacf0538b21ec2712c97f3721407c93f1b0088d49211b61d4d289d0e63390d8561a6245298ad3b22901401d046254158693a61612d8c622601c8c80836602cdb80c3460583c8131aa08c1381f,0x11ee890120b404289cda2230b62cc5d1861be108001893022e50d0491e412c5018b2f08ac580471aa2dcbe22904a2ec449831d8614768000b61111b939830154eb91f3aa4b92b0bf2280192a93222e1d8da00a34c054eda13,0x10460006d2174a86e4f5c1626e5f89cc181ad05c93a8416e5f03b8e508e354f49753b22909498c46c0981401d4a62b5199cb4064d011895425054398ce0561a50d8564764f06498846a09c1281e04e07c0005b0888e10b2d5,0x142cb551d93c3460591a82700016c22238173068220d20444c8b08d93806e8051082726e4f5a552fa6d4598d71f0354119b30166dc060001b43210b90226c4e05ac190c89485f8d2044964660d90a035c7c2571d696c630d5,0x142cb551d93c40a0d51a82700016c2223816b06cfa1861be118001893021247904b14062cbc1831d8614768000b61102113967a9108b82b3540542300035213824872096280d289d0ee2c4d38c5086298398e44640991b879,0x11aa08c0282f00e0c0d18161762251a82700016c222384dc345240010900012390908e3c52185f26d065010324124b0841393727ad2a97d48a6a8258a01b61d5058964963886498840e4d48192d272cf4218a64640991b879,0x119611c6c8410140b4d401501213cd5a440900009b9bd22e2342391216c0845ac1b272cf45cc1a1664f8398e4086298018b94640992b8eb46e1e4d38c51ae3e03b8b142cb54258a01b61d51d93c34a2746498818600c63804,0x106a0940f02703e854080c300631c020bb112014178070600002d84416811a0e03f21624881849374028690223727ac6b8f820e10cd980b36e0306a823000368841043689506c21748a1e8dd9614a61909984418800869022,0x1080454161050fa1549c0c400491cfba271927ac408cb08e2d81080a05a90cb28b317400c380420000ac3484b14036c3aa0b12c86c2b22b16092c711a513a324c40090e21243a0b91ae424e32191d48e1371e310679c42205,0x11ae864752384dc35411a1502030c018c700844c039190106cc059b70188a4129831d8614768bb1120002d844168b58c22440027904024940c7a4baa080640a00ea0326808c4aa1201e85d228d90826a06ea071dc9545a1b5,0x1044848078d71f285cf5a560f49545a0c400432c3f0d90a0468031b80144543c1bb2c26d536a240484e4c0a5320a88c319333506206f8b204289c801873e84dc789170562dc8904683836c3a98b2f086c2b22b160324c40b9,
0x10e6339019344a62b4ec8a43d25d41401d0462550900f4323a91c26e4361581586940a0d4e186e3c620cf388400a0bc03830452094e98580f204d2d8c6346058898072320201381f04a0790a81000016c222161af074488d2,0x144e50ceb0551c6468ea85d38a358811390e8048dc8cc1d246ced8b63962b07595c0f63d52c0bf3500548d0063569112b8f934e4648b8870ee4f4258a0416259158b034a274048710921d0849c622a14d128f74aa5f45a2d6,0x144a3dd2a97d168b580282f00e0c0e98584520943c8131e61b52d8c636602cdb80c1aa08c1281e04e07d0a81000016c2221683c711030321cc065048931ca470e40683c8200e39473d6204230000140b42185b00612d11024,0x13aa175110240e8049138880ee9407b0673ae47c7d87f0f65a12b0bf3740292c97f3721407c93f1b00886bc1d3b22901401d4a62b4698910462550900f0e6338158691b61d50d8564562c0048714323a91c26e1ea4a4da8b3,0x127e6e8050d848a6e4f59a718a85a0f2552fa8947b9b5166454299052d83d4948b45ac424e30490e88e13704b14036c3aa2b1606944ea2904a44c039190103cc369a302c6cc059b70180002d8442445d00502d3b41540184b,0x126a8dc3c88911e8141a9f90c041c218a521a2a4871b30166dc0619326c6549b8790268d4138bb1128a41291300e464041a302c0002da171b29bc000430b611c15a220484580322711046c228f60ce6a80a8fb0fe6a4208f9,0x11c88c8132391ae2e0108b30c6888122270947dc330e716a458031fb40246c228eb3bc1ecd31aa02a2dc6e9b90a06a4209093803e49f99b31e82c4b22b1608ec9e1a513a2d4601150c4894640442441dc588872d669c62a07,0x10460002da171646ec7bc1f02850cc894b3b03880c88a1143a4a61451a6214a52080647d02c8e538280c941f32064101f8a21fc42c490ab1ce524851ba014660919b51c665cae9470ae29c590740243d84e10325a20d0b873,0x12144e50d1f3206660918b80422887f1f735e65cae9470ae2dd3d8a716466cc7a4b1c42d46004424421cb58831cc4cc220d2044365378d71f036c3a8ab1ce4eca09fb1f6224479f90c064c9b19526e2ec448a521a2a4870d5,0x115482c4b24b1c42d46024524c1109107716281c9a8730a440c24933088348110d94de35c7c0db0ea8141a90708630c018c70082ec448d50460002da171646e0ddc203b05280a08a11450c989451a6214a52425307d02c949,0x117e1e8092552641d4718b5180454310bb11244c0391901096c63079026000228764ac1c9290b236b0842fa0206490800a092589254290807e4e0b09050fa91cfb93737a310010b60423242f0b922e3e04e0f783e42c490cb,0x11b29bc6b8f81b61d46180318e0105d8891aa08c0005b42e2ca1180a377080dac214a6190398521a40886ca6f1ae3e06d8754ae3ac3b8b1088488d980b36e0306a82300016d0b8b2371088468b6042458030b943646c7aa58,
0x131e8ac581a513a45431225190110910c300631c021a302c64c9b19526e44c039190108a4128d50460002da173a06b09d0181940089b9bd18a2d05b0214a87ac9c90819206c5c86c3710885a8c026a5582212226611069022,0x118c68c0b0c300631c0211300e464040000b66e513c24168950f58c40046e04e0c90343e4f01a802a32c3f1982466ad2211a00c65d121170943dc4422604888c318b28461cc290d2044365379a718a35c7c07716236c3a99b,0x118600c6380442a040898072320205d8894520940005b3729187ca5617e35890a551686a00a8c40046ac228cb0fc94c8291a00c2c94b1a721645c250b719236c3aa1b0ac6944e8b51804543104424485ce80c90369646625b,0x142a0405d88900016c591fa44c6a6128bf4aa2d1298ad1880090900f1961f90c842234018d40dd4ae8d88b88d16c0845986344409113c244b23306481b1721b10d8564562c0d289d16a3008a86244a3202212242e7412d8c6,0x14064d01189548e7dc239121f090c43a1542403c5b0211ac4850c8421721386d87533663d058964963882a87b16a30122926088488398ce10699d0b9d043615815869372918fc86011223cc993632a4dd0283504a0781381f,0x10ac6e5231ab08a8540823504e0940f02703e1e4098bb11268c0b0000b62c83d0c82366a21301428a34ca59d83e81644508a3e6268a193110a8fd210013eeebca3a87492818f497532c48d04032050075038ee332780a49c5,0x10884885d88900016c591fa352b5c07a1367849d4221922029c5923604c0a00e8f61381d00923325a08c30a391ae3e48b8d72321dc7b1024d22e0109a602a2dc6ea3b2786944e8b5180454310442441cc672173a00ac34a1b,0x10ec39c5a8470564580322752c46e1320b12c1543d87b2d02e0108b71ba6a56b9fb1f66e8051b50806e5231150c46944e8b51801109111300e464040bb1126dc061b30160002d8b218a322138c916c085134251721385a8c0,0x13770a40e82905c08c308c884e4081f9092f62e0108b71ba6a56b9fb1f642c491ba0146d4201050fa0ac349a513a2d4601150c4110911b948c0940f02703e41c218bb1126cc059b70180002d8b218b0a1682071dc7dc331a7,0x138e29d0c87722c818192030be91c848872f411c78a425304d80c13b2821ecb404b14036c3a99b31e82c4b24b1c46944e8550f62d4601352ac1109107319c85ce802b0d286c2b0b30c61e409a0506a0002da23270820990e6,0x10002084308a1080dc090790260003a0720f41d8140310b20d0000540a41682b0361700dc5f03517a0001c0320742500e82703e0940f0000540881403a05a01c1800505e000010080140242511663a1d0092261dc71d01947,0x10004508b11a01a0fc83843000420811042140f4338f30da0007c0f41f43d81d8221aa08c000da1ac3606902000431c020c3006000620c8194014108bb112000590b41702d80b8fe1524385290d0002a8510a62a02284488f,
0x1390144051b70186cc058003706d0dd01102a68c0b0003486a0d51a609848cca9373264d80019a32c660d00df30a3b4c18ec000628c3188274930b9a620005e0ba1762f47b0db953398000aa1562b0568cf80623202089807,0x14640e41222904a0011522444c8882300f42a0400021a42c861090290648141a80041082901206038164fc8600007d0fd1f23ec0a8401e710878c418003d47a0f204d0aa74c2c0003ac768ea1d807c1a0e186e000728e21c6,0x11762240024a36869c530b21687e923242856c645d8890001685b1aa3749485a0c82108690905434c950112996162ec448001680a02110416c420250440e84dd1942a17e96c630004a89612b2520700991a8270008e91c236,0x113a454310442441cc672173a00ac34a1b0ac0002d9a80e90b87b1a60981d8141ab08a1ec7a9a513a1cc672173a00ac34a1b0ac0002d9a80e846e168453541308d00d34e42c8b84a34a2748a8620884880005b35089e16290,0x10fe32c551ba0226d4718f534a1d2170d74864e50d0f922e2e00b8b71ba36c3a9a513a2d4601150c41109107319c85ce802b0d286c2b1b948c316140b30c60002da233510bcd31aa0981e8141a70ec1dc4291601a46e169a5,0x14562c10d85633663c6d8750561a40005b01c0348d8dc22e21cfd2d71ac484d442f16618c6d8754361588a8620884890b9d000016d11c300884ca148d20408244d8d911c86014a1312a0881d0e743a0a4170f6076320028fb,0x14b00e113046456284ed8b60f63d52a91544a22c8d00d0a80d92b8f922e21c3b93d0ae55c298f30e62602d80e0004511125242635d9f2431f27806b121330680d442c32e891130464470c0dca460e63390b9d044a32022122,0x10e6260298f3046255090291920687491b432108818864868d5299050b6038001a922888859a164350c40a14951250cc8a480023880ca4b44e3ad100001d0908730e4294518a224448c82d4d03e3aa174ec99a3ae50c3a028,0x11447a87b03b3b40f88203d1f22acec8a42123fcdc0110500e8ea85d36a38c7a9a507633c1589f0e80a06500544e128fb8663ae1dc738b50ee2142382b18a7a08b00d37656c8d9072167747d9bf0f649c6d1211aecf901934,0x1436118e32260a43d0da1c43b70c83d0c400a6ec738cb430000642524ac2ad9fa10284050190942925381c93b41007105a9a48e3d1038ee0ac0d9229ca28a34c2a88b3e80a9120463e640ca3857456430fd9e62967f4729c1,0x118a6f8920c724ee6c53150156cfc5192840407104893390144e59a409400094ba80921d11c0394ae1711b8c140e3b82b0360aa22c228c84481191590c256a0c218ba2469511993e4a6415058824763342d80e000321110b3,0x1154890230ca00a8acb80c51681548a8490e89501c23807295c2e23718281c810431748cc9f25320a1ec461ab2be82c4123b19a16c0700019088859a1b08c1d8d31c63ac898e21da4b015e198ab3700447c1ea3762a865005,
0x18647542e9c51ac6d4718f534a1d0140730a414c350d204089c251d70ee71c659a70ec35c4387710a11c158c9034364208431741ec460db1b616c0700035288859a1b22f0d0289c912672cd220803812800203634114641bb,0x10f43691d04a3944d02922786a248dd07a2140f52b8f92123fc6b0200500e86986a0463bc818864a64148287d0003605982a1b431429b401207202884800072cda84b2028a8232251161143d85406c15e19a593347601f1db,0x115c3240d0d908210c5d23327c16c07000352451110b34370d8100d30a435cbf0720504d80c0771ca1d46b13b4b88d81c9c40a26289d2390e87244818915e4e47904828871c7e98736810c5d1333508cc9f05b01c0006c0b3,0x144a22cacbaa4b00e12a9154ae3ac000d84448c9292170aa36862c370e88e01c8480008dc608471c21581b0551161146422408c89e1a8536804d4830c400a8ac509cb15832c3f04b0e6468069178688ec668db1b61ec4602b,0x11c66d0089bb15442c690ca00a3161b8c903436420a370f26e4662580709548aa571d6000d4a222048c9292170aa36a1c19f2b68f0ab9ff2aa7d91d03944c1183a208472719159970f65a0842453741e8da84020a1f51b879,0x11668281d0291fe08c2d02b13e4201e872050328029050ca1d4718c50f46d0089bb2b642cee87b24e36a1c1b91989601c25522a3240d07716295c75800352888812324a485c2a9d10728e4e323b3ac4201e87a41041432875,0x1194b2c8b00d37656cd59f923641c7d9bf1165a46d0204263cd019131a61a8118ef0a40d82a9d146e1e50393534e3146b8f810e5ac2b87c42d0c50dc364a641521a354664f8818860862e86481a1b21042d80e0006a48a222,0x1496900a19901040dd229ca28a34c4294a3e80a8f990328e15c511ea1ec0ecfd9e62967f47c8ab3b40f8dc0113aa984e2a0436a3f0aab081ea88c228c83b2291120460500e91597005627d1384a3ee198eb87738e32c2382b,0x116e2348b00d37656c8d9071b40812b8eb1ae3e10b0294a693d098f31a61a85c84e1b21050c8420006a48a0b243414e1ca5f4700e4ac19f476754ada4e09400024890390144ababf39660d2300141407124a89412538a4014,0x148659499a2f3a80f821000492278ec8a2092994040094262b4019524a40e12b8eb40e4d405925096404ed90c0008684510a2544e8231d63ec1109a2444a88ac9c25828c089012175b03312c0383700452a97d36a2cc5a017,0x116805d1384a3ee198eb87738e32c5b88d0ee2142382b22c034dd95b276bf095afb23641c859dd1f66fc459690f649c5c84e43210859a0a0006a48a22243436da094d3e40a8a12403f68f92500148e4249b0183ea4cca29e3,0x1092240ec03e390144ea85d38a3583a0280e62610902942eb61018e9046184a38572040f47b03b3b6430e59b5096404059254b23309c9082124747c8ab454118dc0114aa5f5229aa44a3dcda8b326a6f08296c1ea4a4228c0,
0x107094c321030929548aa251163481005406c95c758d71f015c3e21687436da08538723240d0d90822cd0505b01c000d49144448693833e4a62b46b1214240a50c8421b6d04001a92288890d2168741c001009084000048a2,0x144845c250f71102dc648530d41cc29103092024701b9198764cd05b01c000641141641e90523a1a696513b420ba1d1041d407c1ecb41d72866e83d22608c31002a2b24a76cba0cb08e02804803172764cd0091c08c8e8a58,0x10125180a04314c00c5ca430be50c9814b60c8c81ca02038668d02371ca81c8b1993c0524e28760503e01d9453c61d42e8fb0fe7501f23938c824961ba02276c5b04b0e64209ca453546d4598f5252468068b452c75ca1997,0x14622e4270530d41cc291030924cc221b919889da123b19a82c4107b118869380b34143240d05b01c000d491444434d2c9d7878905150460ec0a112a610ea174002220f41c8ec2263ab0ec00a491a292c51a47366120a200a,0x1352451110d34b30f4000491e410c531380308c81c93737a8dc608471c28e4e30b602e1581b10807a2d47b8551161146413520c4143e93b28242c4922408c310029ba0228ac508cb0fc12c399b51c64680687405045c3b877,0x110a11c1591601a76c8615b47646c5084b20202c928002281e8391563ac11115c3e02e2d47b8b711a8902311601a8ac8611b16c7681f1d78787561da27684764cd0b909c3240d0b34141ec4620b1048ec66a1a4e01cc29000,0x10140247c8ab0061c0dc139084510f491e212654248900a61a8418e62061247a9291ee220048a22924bc2d80e0003a0450d31cc2d51384a1d4764e4c3f0e000804842000024510492ee7601f15833e7542e9553ec1d014077,0x1492814dc1393d0134849c649628cf58814700e405009486595198a60061c0818492661109a9bc0008e8698b54887e8040383c87d11b043686050a199128e5247101910c0dca28c41ca470428483c8134a59df3d62047d03b,0x11048ec668530d41cc290831cc40c249234fa4cc220f5252495581353785d57b8f71105dd6098736871c7e85b01c0007421b1a63985aa4444e128751ca3f4766200940663401d9643e40a89d0183ee66c9b90948c0049c908,0x12f451d5d80a0124d80c12618e00c5c93b4b84ad2d2320726289d17a3d892468a390e8624579793e64e47904828810da1a371ca81c8b0760507d5301e54041d46b1c40a27261f94925e4a5818392aa0245107b11822c5e20b,0x1392240c48af2723c80484f4162091d8cd206124998441ea4a49a9bc00086c698b54883d8c31c63947e8a21f440c8d824c411566e09c8f8076424960fb3be8200e14a02880c2f943262514a42420022101ba4b14691c84887,0x116a910fd1f446c10c041e48840ec7c8ab1f677cdc1392940508492c28e6c90401c3ec0a90185f3e6268a19312926c5210013d0135258a33d6205239090140249b0180062e4f2a0227697119039388144c513a4923451c874,
0x112e894458450f62d00b85406c75c8f95747a39cfd0b746c15c2e0b909c3a48d8b34141ec4608b1788ec66a1a4e014c350730a420c7310309216c07000352451110d34af10cc69e809a0e1a19eb102028048030e00011d0d3,0x13be3e81d8f91566e09c90938c8e01c80964e8cc5304228812620a371ca81c8b0760507d4999453c61d42e9d407c766201fb1b876c5b1cb1583acae04b0e6468069c71fa65d1218736845c250f71108982322b87c3d494a45,0x13d010e228384af10d2cc3d4aa62459a0a0006a48a2224a434e2200d2361f88b88d1940145b01718a2d05a97d1721386481a0006a48a0b24aa6240a14332251ca48e20322181b8e5238214241e48845248519834066d2c14b,0x11908881507a1141d84312626c5d8251ca3b47e9150083b04909a174376520cc0b56885a8f902a1040dcfb99b10a121230013c813524a8549628cf58812705840500948659499a2f0061c0000c81142189b1fa0106ed221f4,0x14044ad2d2433f87102897a3d84c80c2491a2724481793e64e47904800010e229e92ea4a4c602807408c2d0720507d4999453c61d42e94b60c7501f19a34075ca19c71fa65d12047200898232453548947b8451804eca0800,0x12ee8e09b97e24e8dc8b8871ee7e043a150ee4f42b9571ac08069c441721386481a1b2104158ae0f6230458bc1b636d1d8cd4349c12a9891668282d80e0006a48a2224a5118d9a460025180a24b3ce50d409ea09a488639e5,0x14668c0219760a40d82a88b08a3211204646e5f1138c908e4485b01716ad10cc9e02927147c03b1f61fcdd07a2eaac89a90624a6f87a8d9188014ec99a012381158a13f6370ed8b63962b06587e0961cd2c0382340352b8f9,0x13d408da2851392654e28d62100f43a0282061843985a0440e8148a43b0d10cc9e02927147c03b2162487d87f0003211102a0f42283b0861ec4989b176094728ed1fa4547187a1042484d0ba0b50106ee238744700e424000,0x13d6204050091920687491b0006a51102a0f4228010e20ec2187b12626c5d8250ea394768fd22a32c718eb0f42084909a1743682d40444823c7a0269c80a2794241c51ac2101b87405020ce98730b40003d08a0ec218e51c6,0x156e7ccb50e60322081b8e5238214240001d0228710861d47e8fa1e5892050a39c2286640730191040dc7291c10a120a29e33c8134ea03e3d25d4ec8a40500e811b45292428cc1a0336960a59df1f40ec7c8ab370044ddc47,0x101a1501b1774704dcbf12746e45c438f73f021d0a87727a15cab8d604038d108d30c814d278032a494a2323b19a82c410db1b622c5e07b1180ac5721a4e02cd050b909c3240d0d90823a48d85b01c000d4914444544151f7,0x12ca7501f0420009244f1e92487645104909e022240b402e6d4201755644d48312537c4143e8f51b275ca19c71fa65d120b719211c800c400a8982322b1427ec6e1db16c72c560eb2b832c3f04b0e69144ba251161143d91a,
0x14721c42484f010024058813d4134f49750500e9198e40461680184b08616c158ae476334002230881290d9e40e71284a0392760cc682080387c8152072407dccda4600292cf383b3e47a8269e589280c611f52661c993a43,0x14881283d1ca3b47e84521b3c8b641b88342e2151fa320727dcdb2472cc8dc6a9d607c1180024913c8e4389d91441242780801202c409ea09a00c258430b600111886088910251da3f42291d1e43a87a2258d546c0e423000,0x12229180083a12890c4d14329a0cc681f20547d4a51452902101b9f751a20ce9a4b1467182882207402804a4940a7248f1493620e4c68292ea024921e88967542e9c51ac1d01407389400c2582b15c8ec668004461d843044,0x11c8808a4c4d0a271ca39c912611800208038124792073884e0b08e60326e8088e35fc6e45592218e3e01d92b57a3ecef8c90343a48d8003521087b12626c110250ea3943d0921b4414390e21324044a0a5c4c02851cd994b,0x10907916ca0b1040ac570e923610c2d8f51b2494df1b5080000d4a230ec2187b12626c958222440941e8751ca3b47e86288a437139108e20329483d0e73886ec3fa060383e81da0929c3e4e28f51b2000740f64ac3a862a0a,0x13f6370620051961f86481a34acd9158a12340348b8870b6038001a922835c4544f2667d0151d407c7dcd91d73c85180a14989a52e261d91484a4c602807480d0b1f32d450cc813346408ce988206e715011451883948e085,0x13ca120a29483aa1752c0381080dc3a0284a62b4419da0e62610914f4371380184b4aa624598630ee4f443a151ee7e093a3726e5f92b8f908a1ed228970a80d82b9570a6451111510961cc3d8f51d6570d58453962b0ed8b6,0x10ee4f42b9571920687491b00612c2185b0a64512a98916618d111510b6038001a922835cb91112940501d094072634a194d066340f404d3e40a8a49c53d6204fb9b628e7907c243014024eb03e3b2668dc8cc012380fa94a,0x13aa175298ad4064d0118950e80a10914f0e63390d8bc4166e8f5b952967601596211513cbaab224a6f88287d34acd862005456284ed8b63561147595c1961f83d8f50961cc8d00d0a80d92b8f942e3e0bba3824e8dc8b887,0x12f07b0241e92f696924a0625431d0401c4864c491a8140e710a10141cc064a49c549628ca28c41ca470a39e41c64687c243014024f204d3ac0f88103d216248dc8cc012380f49753b22909498c2123fcdd07a4b00e01403a,0x142020cc80e332280c980003524510d1e52863162881c4166e90492c1140dc8424510e5ad0b1211b641c8d00d40e7108b8b51b21052a98916618d111511ae5c8419904064c08287d36a100001a92288684214318a39e281f3,0x10343a48d80309610c2d8b30c6888a88e5238914c20003524510d1e52871485da060382181ba0927622cb48381283681003b52834c248230c2408f420b4406ece190b56c3a80c8e78a0364208e923635cb90850903948e033,
0x10003a08a0021c852c65c5300291c9024b31c8180e04a00082d100451803a80c8b402e39c5a8b711a11c15a092769244f04909e458068381280200491b0fc0ec6780b08e328028c58a290c98a0326038cc88334202e4270c9,0x140e908ea9333e80a8fb8663ae1dce38cb20a1f4da84020646891afe3e664d0196d000710751fa414314719175b40a8f99933ea4cc710193a80f8fb8663ae1dc738b53b22888b00d0100248d87e01611c75a563b67f4fda5d,0x100a32e29a0b3fc7ed2e8eb4ac22cec0c90343a48d803096888a88d72e4214240e5238715010003524510d1e52971501b8872d620c73216242348100d9082000d48d6434210450da536788e50512140f4e48932124b10401c,0x11a40806db4616805c5b88d0ee2145c84e1b21052a98916618d111511ae5c87b85732ea1c001a92288684214722f154559b80223e01d9bb2b63ecdf8f52526d4598001ec2d46db4603238d6d0e716a4580691b20e3694d8c4,0x120a1f471019114a6d0b1211880147595c1b641c6587e2340348bc5540e71c739c21920686c8411d246d2a98916618d111511ae5c8428481ca470001a9228868f29478ac780cc1a01f0270cda333727ac39852114a6d0b121,0x129c5200a1478ac52e2a1438a4514620e5238214240b909c3a48da190842cc31a222a235cb90003524510d1e568e4d50301c42c485059ba1b65a50494e406618001a91ac868a488b8ae0710492c4065b5059ba210914da840,0x109a668d01e9362664850001d0790731f632c388a4c583b48481488206e85c9a8871768180e20b4403a80c8e32344081e90923a6e0089b5166414b60b402e39c5a8b711a458069bb2b646c8390b3ba3694d88b8ae80cc3209,0x13ec110110e246450e2d18d070250f404d076a50f5a39000790110321d71644a0331a00e4c69f20547a02683b5287ed401eb4723a80c9f51a63950f0001d0790731f6044388a2b480547d4a01f35243900c8eb4727ed461ea,0x18b67551d0390940011b8794721c42484f42c338040090e40a0159540162043a85d3d4134ea03e3d2634ec955070250ed9e6076750fd02a3ea500720191d7164f994d0668400184b08616c000e8446868f207a08c1d8731d6,0x18b08cc968e323408c3090207a4248e9972ba51c2b9b80223d9a31b5166414b60451802d00b9f70cc75c3b8e716a2dc4687710a11c1591601a6ecad91b20e42cee87b24e2e4270e92362cc31a222a2795a38003524510d0db,0x13122cc31a222a235cb905b01c000d49144348a8b09372124e479246002120f4a4512e000640422641542524a376921212db1a00c84a1f20540e4c69f52807a0268e40327ed2e9eb5103ad2b03b2225280a1438b4515a4149,0x140a524d883931a6e83d1b50804143e9e809a31002a4b1467ac409db2e832c2384b28c028049d9334024702580701501b2571d681c9a8570f894c32133088858908d204036e2d9e568e3240d0d908200c258430b614c8a255,
0x10a4229050822044c9291e90948a8629f58b8444a5014074250a19300663501c98d2926c4001e928851901b4933a51469a0a0387d0152030be7cc4d2425b67dcdb1473c87581f1d50ba1d1042092587ec7d87b2d042122a49,0x12746245798b4b81209c13a0301501b2271fa11ca393921015c2e1c60a26e008a560f472cf11bb1244281e9092588200e20369281c5d9874a451ca49372f42181b9c54c0514698852947248f1050fa4d4831b508016c07000,0x10923c8f902a270060fd9d42765902d80e00010829132490129251343e87d922136077178a69f20545080a1fb3a852c8883a1280ce2e800070520fa1f628c510d0a5d3f40a8a50143e6340a1a10000520fa1f628c51019c5d,0x11f00ecdd8fb1f68887a8d936a100000c51ec7eda580d22ec848d8dc3f40a8f98d00642501dc5e26e5e84303748a9784294800045021052114828390822648481c2480949289a1f43ec515a50f40ac0d9230010aa7a52189a,0x126e6f4238e116c05c2b03616a6a82a89708a4989d9644880041d094486268198d03e40a8fdb4b48e6cc7b85728c684a2b4a26a4182d80e0002e08a0420a42c84520a0e4208992120705212404a494314fa1f68be2acdc011,0x12926c41c98d0525d4049241721386481a00612c2185b0a645059863444544158ae0f6230458bc4162083985210639881849266111098914a6190690201b636d0d22a1b21046b9720b6038001a92287a5388f227006024000,0x14ac1e8dd8922140f48492c410071039160ecd1501b493962b0a29482340344203748e66ce3a8d28e6c88b8661ee6bc439d93ed17cfac5c36a1008287d1ea3646200549628d159253d6204658470965181103a01402524a05,0x149679ca5a88016204f504d3b62d8258733ca120a2948234034420373ae6d8a39b222e198439d90b603800114004108292540f422905072104948f41f75384c4a1014484004a59df48a25c7d03b0a80d87c8ab0ae170dc011,0x10a80d8739fa0ae1712b0384b23812489e09213c2d80e000450210524a8948fb1f428c128a20098c0050a494e2864c50401c4847a5039160a80d83b0280ae1703a85d4ac0e0ea03e406a552c8e0492278ec8a209213c04009,0x126e5e9038bb10c0dc428483c8134f58813d29c4418e61a40806d8db1b21046b9721162f10d22a0006a48a0c50160e5a61e529405125001292a492189a286534f902a3f63707595c2340352396622e0ac2300048a25c2287b,0x11ae5c9058821162f03d88c4348a92a98916618c2991408616c0184b444544001a92287d062946094512308191ce7e87196d4ac1e90101c3765850493b272bc46481a1d246d05882266111298641d65c4658472061247291c,0x1454954c48b30c614c8a0430b600c25a222a24d48305b01c000d49143e8314a304a8c46190101c412538a41a1072d31038bb10c0dc428483c8134f588101402404c603eea70f4a714a6190418e60e6148690201b636c6c841,
0x10e4408991f63e84d025adc2768200e03869480d4aa4913c02004a4b3ce02c40a071767a82688606e794620852905123093308884c489f75387a538a530c820c730730a4348100db1b6364208d72e482c4108b1781ec4621a,0x18c64252300126c0612189a272420f902a3704e4fd9e6212654ed03e390145229aa3aa174e28d616805c3a0283ae1dce38cb16e2343b885492278ec8a222c03404009496638e59a42769dc8d873016518000b82280085907a,0x106e81ce38f70ae21ca49468c412d6e13520c2e4271030924cc221f75387a538a530c820c730730a4348100db1b6364208d72e482c4108b1781ec4621a454954c48b30c614c8a0430b600c25a222a216c07000352450fa0c5,0x14e294c320831cc1cc290d204036c6d8d908235cb920b10422c5e07b118869152553122cc3185322810c2d803096888a8800352450fa46403880d4aa09276020048381280ecf900b1020cc681ea09a7c8151e50907eda5884,0x146c15c2e256070964701d91441242785b01c0005c1140a42c92a1324a47509b1860131956e04a0004d4de0451802d00b8b711a11c1584909e4580680801246c3f00b08e328028c58c62e4270c903440c249330887dd4e1e9,0x14a46d0e213630c129150c53948256eada1c4064fdb211ce2d4000e84141c841212108390e20ea18a0e08bc663026209d13803062d7993b4ee1289c22709411c1591601a8ac8611b16c4d4de1da07c2d00b85406c75c8f8b7,0x13122cc3185322800c25a222a22e4270c9034364208e9236000d491416e4e8c48af316970241382740602a0362724202b85c3700452b07a44e3f423947376248e30512140f4e48932124b08287d26a4182d80e00014881132,0x1698310028eb2e28ac928cb08e12ca300a01202632a0717661d291472924dcbd08606e754999c54c06d4b01451a6394a00852947d2322530c884c4893308840c248831cc1cc290d204082c410db1b622c5e21a45435cb9255,0x10a41291d07701319c00047224124278b602e020048b30c610c2d8030962e4270450c42d42980b08e328028c50584505b8c9034000d484a44691c8894a0280e84a14930c50c980331a88080e2095ba72c5611a01a45e33039,0x10ea1ace28fa44a1e00584707633c6500518a0b08a0b71920682986a0e61490989144691c2d80e0006a469a0a09421e340c944c1185b01745690459a284721c4ec8a209213c5c84e16a14d128782282dd11a470b6038001a9,0x148e10c3823317216c0700035234c25086006122348d44040701909441224c1c955390144ec2413966d51504644e510248744700e5198b90861c00100901319ce3a510ec0a11d8cd0f62310d02946e76d0b96b40e2ed0c842,0x146412515c6a06e214eb88b1784d00c21a0524e4c0a173a26209d05406c62d001873e84dc788571c28a82304600089ca2219084114312250f04ecd60ca00a3141611416e3240d0530d420c731030924cc2221312294c32223,
0x14321083a86b44a1e08a0b70a61a839852206125098914a619111a470b6038001a91a6128430038d62303d0284340a43baad42e744c313a0a8c54c5a004321083a86b2282dc39852206125098914a6190c48af0006a469a22,0x10c816c0700035234d0504a69c2e8590170845105b8c91721385a8532282dc2d80e0006a42904a09089da683946e3951d8cd0ec0a10d0290f69e10b9d13144e82a03630e6d02b96744c11915c6a4721d0c48af0911a5198b9,0x106c15c3e05522a85814a5407086c4625723e1e8141d607c1dd209db2188a82322769a964701d91441242780801200e358878d088d23a190841d4359d525c8943c00b08e328028c50584505b8c903414c350730a484c48a53,0x11ee2205b8c90ae59d130461721387491b4321083a86b16a14c72a5538a3e9128781f69f0858d23762a86500518a0b08a0b71920682986a0e6148418e6206125098914a6190e59a44564042534e0b6038001a91a68291146c,0x128c050f5a3929695875019292618a19301c65b4739fa28a95d0101c4ac0e07a03b40e4592c8cc1f22ac3b028370044458bc0f6230da8654340a48203d42e745048933d2478849954664f92a915390144590170a80d8e38fd,0x10100245986300612d1146c4966382534e1721390c8420ea1ac5a85338a3e8ea92e3ea30c058472766b0dd8aa1940146282c2282dc6481a0a61a839852266111098914a61902d80e0006a469a0a8da0dc4284810e524f204d,0x116e000d48d32e607104b2f40617cf989a2864c4e3a514840043b02848a6583d88c2680610d0292724210b87c370045038ee0ac0d8da9320aa4552a0384ae8d9239f744e3249b9bd08e4492c8e0492278f49243b22885b017,0x116e1dc58a370f285814a1908416c070003528690904b4e40e51c8714767540400909491c0184b01611c6500518a0b08a0b7192068001a946c8c911a0b1628581487605086c4107b42882a36a131221cc292190841d435914,0x102e5652f9573fe2dc64a380728982323b3aa8ac8095b49c2e4270b50a68943c1bb15469c629091fe0a01d0230b40ac4fa234168cc720720501ec938da04035ca79a50a86ac6d0ca00a314160c9034364208d32e61d435914,0x10461681589f44682d198e40e40a03d9271b40806b94f34a150d58da1940146282c1920686c8411a65cc3a86b2282dc3b8b146e1e50b02943210825a720b6038001a94348491cb4f532154e8a5539094c8290310c550cf8b2,0x10b6038001a94348492522b4a4152371c84a8a64aa19f0aa744ada3b2062191504616405d139002aeaa85b91208c001299520861c0010092b297c248740121c45c84e08a1885a85344a1e0058473762a8d38c52123fc1403a,0x11721385a8532766b0dd8aa0ae1f0d38c52123fc1403a0461681589f2b68f11d039472d3d1b879466390390280f649c6d0201ae53cd28543563686500518a0b06481a1b2104699730ea1ac8a0b70ee2c50b029432108c5a00,
0x100a314160c9034364208d32e61d43591416e1dc58a16052864210003528690924a45694a3780148a65924a8a268060ac19f272604aa9c82666a0c413a4a8a645901748e598c39f42aeaa89b8f116e44921a1108c5c029036,0x100010c38047224008048b602e024700b310c9601c1023a29548a8548dc2e4270450c42d42980b08e95c75a234168cc722370f212d390494ca42c6908b2d208c2d12b35680c610720501ec938da04035ca79a50a86ac6d0ca,0x14ca2e4270450c42d42980b08e42c6912b35615c3e08b2d208c2d2031841c81407b24e368100d729e6942a1ab1b4328028c50583240d0d908234cb98750d64505b87716285814a1908412d3905b01c000d4a1a42492915b50,0x11ae53cd28543563686500518a0b06481a1b2104699730ea1ac8a0b70ee2c51b87942c0a50c8420969c8001a943484905c702ca9080084200091cfb8472249144ba4913c2d80b85406c020048b320a14d278032a494a37849,0x108234cb98750d64505b87716285814a1908416c07000352869092278e2000248900862e8e405116405ce38fd16e3242390044c11915b5049689ce59831721382286216a14ce28fa44a1e111a0b466390390280f649c6d020,0x120a40c430431742c80b9573fe2dc648472002e4270450c42d4299bb15469c629091fe0a01d0230b40ac4fa2341612d3915b4788e81ca3969e8dc3ca331c81c81407b24e368100d729e6942a1ab1b4328028c50583240d0d9,0x11c880c610720501ec93a370f281c9a8771623681021605235ca78d9082864210750d66942a1c51f47d461a250f00ec679ab1b4328028c50584505b8c903434cb98003528690929d390550cfa54532564bb8553a212000253,0x12e614c798731308cce5a5315a4247f9d91480a01d02312a0ac4f8ca00a3141611416e3240d05b01c000d4a13456b78151f751a7ed1f1c60a2929a81cb36a8a8232278e27cc68032128724498392768200e20b8e088d05a33,0x12242d80b8b310c4081e9050ca10c381b4022008049b9198024702580709548a85406c15cab8d60408eceb0db24e95c8f87a0507581f07748276c8604b2022e4270d9082114310750d62d4299d525c02c2390b1a46ec550d3,0x11b21046997328a95c7a03b1f22acdc01136a1948203d2062185901716e3245a853172138848ff0500e81189505627c858d23762a87b8881f69f06500518a0b08a0b7192068001a942689c24c720e88e01c8480008dcbe047,0x10724ec4284828eaed0401c3c8134930c741660cf5a2524a964e50512e87b0e48902f27cce28fa3ea30c959ab2f6acc419da4064d09498c3d25d4bbac138e3f491a5440e458459691b40806b93d0ecb5115ade0e6260ec8a4,0x10ae59c5c84e1d246c5a8531ca954e28fa3aa4b8fa8c31f69f0858d23762a8298f30e6261019344a62b4848ff3b22901403a0462541589f1940146282c2282dc6481a456b782d80e0006a509a278e6764fb1a110c0dca494e,
0x11c406475a2041407104893390144e59a4094d3424c721ce7e8a2a574ac0e07a03b4b23307c8ab370044da8652080f4fd9e62967f5039164868d4818864aa455228973b40f83b2d416405c2a0363ae50ce38fd1ee2205b8c9,0x1466390390280ee4f46b0201b636c6c8411a65cc3a86b2282dc3d88c434a7509a9e0006a511adf2f82d80ba364162cc31a2208c89e39a2b5bc8cce58b909c2d429a250f04505b80035284d4f29a48e66ca39b23ec0a8f9993,0x10728a8232372f889c64847224114312250f002c238ca00a314160c90348ec66a331c81c81407727a358100db1b6364208d32e61d43591416e1ec4621a53a84d4f2235be000d48b76a25f05b01746c82c598631721385a853,0x11940146282c1920692b8f91ac0806d8db434a7509a9e1b2104699734a64145901716ed445a8532282dc5c84e0006a4ac474554558cf8462e056d1d85522a554e40004aa56115b520e0108000020121243a0090e212c80a38,0x1456d482286244a1e111adf0862e8249f32f07b0baa5924831c91a5424e8dc959ab252630bba382f6accaa9c84a80e12c8cc370044da8652080f4818862123fc1403a046168390280ee4f43a86b0f62301589f216348dd8aa,0x11ac0811d8cd4162086d8db0f62310d29d426a78699733762a8bdab32766b0959ab2163481589f1940151287838a3e86282c16a14c3a86b08a1888a0b71b21046481a172138001a9078938ad19f094000ab9ff08e40113046,0x14a80e09a0180927cd2c8cc272420bc1ec370044baa5936a194920c72080f5299054868d4999a8246950818860862e85901716ed4511adf252630848ff0500e9198e44063081185a0e40a12b8f92ee8e09b97e24e8dc3b93d,0x134e42c628b40463bd098f34668c121a110a40d82a9150ae59cd483c0b6038002274709552404b8ea24d0401c3901450392038e3f52300144c1192598e39669115970094000238d546c0e524a8a47297cac4740aa45522996,0x148a658429d7268c3cf5954116f687c85e0543392b8f926e5f8640050e49106b31b43657cfda01196368d504c42e1e4439db0ee3949c9813ea30cd285446c0e4c413a2280352598e476754c5af32361cc7b88822e128c39b4,0x13ec0a89b0183e65a8a19902668c8002424904d1221fa2707d0a413a28820e3b97e1ac0809b0181b223899a324300a44103742e1e4439db1a61a9098f300014c9a0da2702290d13a1088de3b02a3ee66cf996a48c00441037,0x101a914931c53464d4ab1150c41100004b8ea925450492ee11c8011709469c859c71fa75ca18c51686d4991d533208c778432ec90d0885206c1548a8572ce6a41e05b01c00113a384aa5663c1e52940512500128e6c923909,0x14048490b085192d4cd09f73b251ca488606e20e3b945188214241e409a4eca09eb2a822cb11ba0220a81d14925e7a48f1f52de6e40d9392b20e45282905c7601f1c80a2690260c800a7ec6e1db16c72c561ab08a32c3f11a,
0x144e32d3981c40e711059a21cc0641d0941c6bfc199f12640609b97e1ac0810489b1b2238749924300a4f404d2765046d95b4362b8f59543740441503a1d6c8cdc81b2725641c8a50520b89a9d73ca120000f61c86d0110d2,0x14e616c0700044e8e12aae000292468a47336120001f6054914cb0452ac4d23b1f32d42081b8432ec90d088873b6000230530947e9252372702110d0da2747d0454790a86902611401a6ac6d11b0fc45c251a72166a41e000,0x115c6e80882a074215a99b90364e4ac8f90bc0a4170c800a85c3ca3607292d6023b4787ed8384b49c568cf9598f08cd182131e680c898d30d408c7785206c6d4991553903955c0c51681548a84720015cb38f711055cff8cb,0x109451005009086298018b94640e51b8e50ec270248af0e6168298ef3104e81103a47669cc5a7a0565887b88830e6d0048330520b87c85e37206c2d80e00089d1c0c9116b84b108a8f27d4fd8f40764eca08fb0fe36cada1b,0x11969cc7b8884aab80048330722947c85e212328dc81b4b256845ae10b60380022747032411b560e42e00b8482882cc9f04314c2dc6485b01c0011385216812919b551728c81c8020128ecea80b28c0011c00846c12daa146,0x11ce7e8e48903740452b0380905110489b38a784da8651ca705299520861c10c0292080f4010094363348596e0167491d039466d5425b5446e3950b8b140e4585a9390ec27109895206184419d30e6168298ef38e3f475a68,0x13b434c730d71f285c7580043495c6d0836b0684fb9d928e524000383e8510a40876ae0dc4284810e524f204d28c050f499229644474019074250a49862864c07196d0663510101c28a95d059833d68947a03b3941447d87f,0x12362b07d87f1b656ce5051374044e29e136a194729c12080f4999a82062188b84a38e3f4eb9431d69a065a731ee220739fa00089c1c0f82104e0dc08a214768f521a48495d221c84907d09d1fa1671e84721805236010213,0x153e1fcdd0111f40ecda8b31ea4a47c85e37206c000f61922d53a1b23ec0a8a30143e664ca1991296794710194940047499248e424f404d26c060f284826a75c42037106d6043b572924bcec03e3aa4b8a2a572280347a03b,0x112e120a205406c14d4f9f53f63d01d9fb1f64eca08fb0fe36cad8572ce2dc648f711016c0700044e0e07c1082706e04510a3b47a90d0b409410921257376d6447218052360102131e634c350d71f285c7580043495c6d053,0x10905105c0170a6a7c598861b66fc8103d1f40ec828651ea264da011376d652b0384a6549219ee0861c05b8c91ee2202d80e00089d2a0381f04209c1b84b0228851da3d48685a04a006d6a3d0b202e924689c91202e439245,0x11683486c04a494148dac7c6aa14d182320728ece900a01200dad04b6a8955700090660e4528f90bc424651392b26e40da592b422d7090b2c676cf81eb2a886c5702a07408dab02905c2d53a0f711000113a381928da3d872,
0x10540c84a1f73360ecb22460024e80c2432ca4cd178422889246c0490e44dcbf0b802e358100b310c7ed110db37e4081e8fa0767d4b0135304414328f51322dc648f71109144b85406c15cb385b01c001138381f04209c10a,0x10a80d82b96716e3246c88e4300a5258a301402401b5a16a9d07b8884362b8f59543b67c0859630540e81482e4b2568dc81b272564848ca1f21781c8a50120cc2d80e00089d2a0c9114088432161a48090904a0a51f4681f2,0x116a9d07b88800089d2a0c9114088432161a48090904a8fc0052196548e66c211443ec0a9248d80921c8f996a17005c4103716641442b534a40e0fa9fb1ca9f92b8f91e80ec6b0203f63ec7d87f1b656cdd01136b1f122897,0x10520b8048331ee2208b84a34e42d2aae03520f000227470325ad83b1ea2647d9bf3680446d29f376d652b0384a693d21a110865d82947d0722947c85e2123289c95937206d2c95a21658ced9f03d65510d8ae0540e81482e,0x12166a41e00044e315ae0201b67e46b8f93541312b03834a15129952228034010092361cc059460951f86c88e4300a509898406308698520e42710b87910e76c3b8e546d1ed0d8ae0540e811b56116b852c95a37206c7c85e,0x11b641c2587308e400d390b38e3f4eb9430520b81c8a54b2568248744323a8218ba4a64145901717235d1c35b16e3245aa7419001462b5c1969cc7b8883520f02d80e00089c8dc7f08a6a82611a01a6945491505845c251a7,0x13b00f8f996a414070ea9991040dd0393510e5ad2a03828a3104284842c0a52ba9f3c81350d8ae3d65504596241224cf491e0540e8e40513ea5bd098f340644c118ef38a68cd204c0a4510220003f6370ed8b63962b0d5845,0x116405d0c8ea2b297c5c8d70921d11c35b16a9d12c95a37206cbcaf9252ac47c85e0722941482e19001462b5c1969cceb94338e3f4d390b2eeb04ab9ff22e1287b88816e324239003520f00022728a674a39b22924bcfb02a,0x13b67c095af00ec2701503a4064d0398980462550902942e3ad2b03841224cf491e24a9652a9c8390144ba1ec2a867d0d95f396690bdaab2b6938d504c094000ea92e38a3e8d285408a1888a00d2371fd29905246950218ba,0x10003285a1b416c4212cc8011c860148d804084c568d30c89481c2570b81581b05365c85d6405511635c4391601a4543c05b01c0008d0da4348952a258540674a28c42924bca3abb414070f204d3b00f8930c740e458f5954,0x134802ca30b51ee3d5119b51f8715021d54c239c5a9c719675c3b9f70cc81c77047056458069150f01544585b01c89ca28002343286d1fa4348945b04b6ba0f48589220a1f4818863740446200516405cdc8cc1925685ca1b,0x125e3a50f94833a52cff24539451469a0a0387d0152032507cc818a22a051c2b8a71643d81d8fb0fe2ac73a433dc6e8088020126e40d8f90bc0e45282905c024198c800a3955c0c5168951502599008244990932a720289cb,
0x10008599723346010cbb05206c55d5f8571e81146405511655584047056458069150f016c07000234894252479021c85c01709000059a35086594000441682d82304a4869d4778220741481b02b3e015c7a1da07c9194d1d9,0x1288900a38573e664ca19911ec0ec710191f61fc729c13740448203d1d2530dc8502127007c93f4100706c02040644c6986a000368751fa1e86d06b0e63ec8192590221482829c824788e81c95a33e8e43a1592ee8dc3c848,0x14881264229128e15ced9f03e80a87b09c0540e8f9993286644dc81b1f21781482e1c4064640050e6260118951ca7046287d4240a48203d43226c8492c1d2530000ca1d47e90d0761cc758fb1022145290b20990634cfa02a,0x110c928009ca0a22c80ba491a2724480b90e43d5119b51f87150207710a35c438e716a71c659d70ee7dc332071dc15445a434ea11c1591601a4543c0b51ee1146424790212dae85b01c89ca28002343286d0ea3f4869128b6,0x12343286d21a44a2d821c853427d5489470ae515499db45c3d84e03a1286e40d8f90bc0e4528c800a3145a25454096503a18052524c321326850c980731840cc6a20203882641a170f81581b05390452cf2a0b30642cf1103,0x108a321120464567250d95f3f6804759de1b67e4658da3520f1139450008888d1a4357218198c800a020048c516802ce92545408e81ca594368e46ba371822e00b85606c8cc530b317414cbb0030e0154458b51ee16c07000,0x190e6692c2a03b00f92aab83b68b8720190742507199306634074992072634f902a3d0134f5a253ea728f2984394145224843922402400008721425b5d3ee198eb87738e32c738b508e0ac8b00d16e374eaa6138a8108a878,0x1000126438836b012c8098b4008a8231a907889ca28004441d85b0d60881d05a2244340a07c1380848c87a13426c95c420da9109e44503727406043a522666a0c313a16405cc48af1721c8000b61686289c13426c21041049,0x14b2568dc81b272564848ca1f21781c8a50520b804833016494259011f6650cdac237665d1504644e514002220ec2d86b0e63ec858220741687d11221a192d781407b3ac1cc2923a072348102391d43644721861c8dc6a846,0x14a840e449923d0134743483d65507191a0543381185a2040f4390282167743d9271b5220f28c410a520a21a1292428cc1a032e574a38574ac0e09bc2a1ec0ed2a93226a608828651ea265299524662e42187036804401009,0x14300a5098910a61a9299051a4080590174b23306c8501721b0259013966d4ed90c0b6038000b61ac8585a1c43a88ad0d03a1b48291d1b99142b5090294a4c4d0c9103b22901403a1a61241186142e314001a7456868150da,0x116e52c6b9191ce6b4fb95e42e31425901316800dd9974541182d80e44e5140022234e1103a0b4188710ea1f444886a45894072554198d43b00f90101c3ae47d03a034ac0e0e30514aad48e48902b25dc242284723a90489b,
0x10008888d1a75426c0c313a26c9b4c48af2723c8242282666a0298ef16405c1103a4727185c97b0523fc8403d2072252a93220a194da0113732291d9d64168506d9270f40a0398ce2163481d8cf05627c65005192d783b8f6,0x14063086985204616839028476335058821b636c3d88c0562b90d48b3b6430dd997336b087d9940164951504644a1e0fa8c33aa4b8e28fa1ca9546282c16a14c3a86b08a1888a00d3ee5788b8761ce6b46b9190ee3d913945,0x14922791c871330680fd02a24831c0400932e574f990324677071a210065487b03b1447a9290384aa4c87a8994ae47ca39e424ea08959ab368044eb03e1940152c97f3721407c93f3b22909498c1920b86c0200500e9198e4,0x108e0ad1504622c0351294222a150628a90ea6e4d204c476334d595f1b636c3d88c0562b8d3aa144e514d483c0008888d21b6be0052392048a25d0301c0a85c10494c08e35521a631d00651b03929242925a3e1d6a00a2aba,0x11447a8018701ea26492a5b084000959ab368044ea03e092b1c650053721407c93f3b22909498c2123fc6482e1b00801403a466390698520461682287b0e40a02a1703b6430dd997096404059253ae1dc6b88716e2343b885,0x11d68dc3c9470ae858148f6076964bfa1911c4e55a0f927e360102331c884c4c20318434c290230b402c928fb3281143da4512e150b8000434368620f4268951158461ac758fb073918a111b03924c31d1c87124677004009,0x124ea107c91746c0e45c01724a96d1992d166218ea03e2040f4ec8a4252630848ff216348959ab0002d07a1043b42d8eb23a1968e014b605b022cd393b3584acd590b1a48e81c8ca00a8e4388c9066020048032a49481c257,0x10e20000504a08c1111cc8e4da324651373606189d18915e4e4790484504ccd40b202e2e4bd90807a40c308531de0881d0296c02d4598f51324143290b1a416c0700036a128c51da16c7581523a1968e2469dc24431c511ea,0x11ae21c5b88d0ee2142382b22c0348a854348130ed90c356724c5a00096404059254541192a93244a3f0fa96026a6087a89918a1005a8b30ea38cd3aa1436d7cd483c44e51400222234368dac8f0e0108000020121243a009,0x11721b05a8e80964042287b0a85c0001a54561185b1b9922130d5c8634ea84d483c0008888d1a49200e5198b946e1e40100942cd780483319001465c8d4732391d9d60567bc3d0280e72302287b0a85c0fb8663ae1dc738b5,0x19229548aa4512e1143d8542e06eccb9ab3923ecca04b20202c929f70cc75c3b8b711a1dc428470568a82311601a894a11150a82d4740753726924821b6be69d50a2728a0011111a456000218ba092b1c590172124746481b,0x107889ca280044432021c925b051c2ba160523d81da194124e50d0f922e964700c90662e00b8080122cc5d0030e0108000494ca84c4c20318408c2d0720504ed7e12b5f642cee88b2d21ec938da91e4d4c10f51326d0089b9,
0x119a360102520708e81c8d30929650da391ae95c2e237182409348b802e1581b23314c2cc5d0532ec36c838551162d47b8b71ba4543c0d723285c629a6098694a122408c8ac509ab08a9545a0c400a32c3f11a45616c071a9,0x11b27008403d4a64151993e206218590174721d05c8721b641c2a88b16a3dc5b8dd22a1e06b91942e314d304c34a50912046456284d58452348ac8287d4aa2d02d80e3520f1139450008886290a09324c14a1911c84c56a1b,0x116a3dce2a0416e3748a8781ae4650b8c534c130d2942448119158a13561148287d1880146587e2348ac21c920b6038d483c44e5140022219042a4a02943281d0d8cd4b00e11d0394ae1711b8c10ac0d9098910a61a869020,0x108c8ac5091a45616c0722728a6a41e0004443217103947235d1d8cd17005d0d0291662190c88e2040f46c02021265519a304263cc6986a3901442903646e354e39470ae3842300009324c258731b641ce58ac08a3202a88b,0x108c8ac509ab08a7ec6e11a45610c5d24346a6a41e22728a001110b30af2542e2560f41581b25320a14da00b202e364280b90d86e0089bb1240acb190a928310028cb0fc36c838551162d47b9b51f82dc6e9150f0694a1224,0x144e92800a491a2120002471e881c810471c212c398eb2b8114640e735a51c2ba03250394a01451a6914e51f40547cc818a22a029c590f60763ec3f8f90bc3d5118ab1ce6e8089b9036321711b51f87dcaf1a6098694a1224,0x10b6038d483c44e514002224900a50c88e4362b86c0200540e9098f31a61a8118ef1b641c6b91942e314d304c34a50912046456284d58452348ac1482e190b88d483c44e514002220a72580c8e929838cc8a080385092020b,0x101628c5c0174950ad21a75167255238f408e3842b0360a7258538b21ec0ec7d87f374044dc81b1f217804833190b88d304c16e374da8fc34a5088a8781ea88c5a8f70aa22c228c8448119158a13f6370d58450961cc8d22b,0x119627c238e140e4090b87c46e3052b85c1f24fc9cab43721410c88e4b25fc5998a0863780186f00015c6c82b54418d112480002ccc5114444920000533da16d1124800010c6f04b444920000030de1c02100000402424872,0x12640608d00d0ec2709b9bd22e2347ba7b38a68c9a95622a1885b0170880005c8d70921d11c039476748259460140249d941072294048333740446400536a4c8628b416a5f52a0384a62b5199cb4064d0398984240a50d8ae,0x11b2310029fb1f642c490fb0fe3ace18cb1542ac7380040c3e08420a1906ed718aa3740446500536a4c8628b41920b92a0380500e9298ad0462540025637096015213492071059a241224c1d094390144199f13962b0e3a51,0x12048dc608f927e424e020b1048ec66a1a05284d2482b544964bf9b90a095c2e2170f8864470030de0002b8d9190b90a00e40327d0150e92987cc81a08038288a82031d238c8d1f735e39d0e8a71644081e8f60764143e8f5,
0x110292c5180048c02d211455460052189a48a978f902a288684fbab728e708730194928187494c0009181c24a1d4390fa0e23f452104ae50728cc96a390e24081e80801242c6900b08e328029050ca314201b40226ed71a07,0x111822c5e20b10486814a13492964bf9b90a095c2e2170f88644703914a7ac40a4b1461cc2d0833a63acb89030c20881d02905c0ad510cb08e02804809066321720030de0002b8d936ad8502a480027a026a454bc794621eb,0x10903a00c88406e39ce10876ae518d09455467dd570a62a090c2f8a32508080e2095ca524851983407ed1119b4b02adcd0fa07638d108f74a09481c076050954991f52c03d44c8e54fe1d47199770e81c812471e83e49f87b,0x1354710e41f75ce134f28483d281442037490c90739c210e5247a03b28c0507b8b2296444a2aa314c5401d0942926192185f2864c051928066350f588115639c7d87f0061bc002461f02281c00b1046ed01ae609a7a4c91e5,0x13c24101e90b1246e8089b56c240c308220740a4170c85c8424e01ab2be86814a134920ad512592fe6e4282570b885c3e21911c6a41e0030de0002b8d91c725c0691b1584542a1ca0a2690261c751a69caf1170cc6a41e000,0x12f4908008b71ba2181ba45394694b7915186214a51f40547ccc99335fe11c7093956812ca324b1462d49c93b2827ec7da4940c7dd739c91268200e2035cc20ce980a0120241983914a22c5e0f927e91c7a20720482c411c5,0x136ad8475971206184419d349628c658470440e8050090722941482e0120cc642e4416208458bc4340a509a49056a892c97f432238dc8502127007c93f40e4090b87c48e3d12b85c0061bc000571b2a90ab1340301113a937,0x13da6a41e05b01c0002a0d33ea46c9b24a413260229aa098468069a735a45c5a915186694b79a9078000fa8e76c40ec7ba1d1ea7ec730193e8b9471c972925387494c41007101ae61ca7048203d3f63ec858921f61fcdd011,0x123621c744990304d4ab13b2821113a9ba0222d49c9b90364e4ac8c800a908008c55ba9250310925861d562471e88acb80471c21581b1030924cc222530c86d4b01c54c0914e50b71ba694b791518612c398cb0fc72c56053,0x141407104c984969010196d2866447101908e3850390248e3d02b03620612491a7d2661107294028a34cda96048a7285b8dd34a5bc8a8c31ced88258731d6570ed8b626e5e8a3949166628d483c0a67b42d80e000150699f5,0x12061249984436a5805b8dd34a5bc8a8c30961cc218de166628d483c0a67b42d80e000150699f523621e4d141274060dd01126a558dc81b272564222751909a45aab024831c93a82252af0eb2912900512129a2967f895ba7,0x10e611c7098755881c812170f81581b0831cc4cc22213122214a50030de2ccc50431bc16c070533da0002a0d33ea46e4d9560880009a0180921c89d94117005cdd01116a4e4dc9ae272e9084afd1d12649b97a08e3842b036,
0x10f895c2e05606c1cc2921312294c320030de2ccc51a907814cf685b01c0002a0d33eb2705180a0129294c00952a90c2f8b51808080e0440008244d93930212457a180526209d21b17882cdd18b4f44ed3c88a06e21e4d04b,0x11642ac7380a0123d84e1ba0220e4528090666e4360f922e320028b802e3145a0b52fa9501c25940e8244da1805286caf8cb1b46a8261d70ee69c3b07710a4580691b9362dc6e9d52666d4b01a52de5146991518681c81217,0x133a524979452907601f08406e75cdb14736421cec9f60547ec7d9f31a06e8088321286e40d83914a320029db2e832c2383b34422cdd0001047d1058c436875005b6333a8280e14925e80c941d807c288a81db2e851c2b8a7,0x14060264f0543481308a00d34e52c8b88d16c05c5c86c370044dd8aa356368650051920cc04009016d8cea99936a4c8628b44a80e12ca074300a50d88242e1f12b85c3520f05998a0061bc00057104849291f42342d105c9d,0x10f40012b2521946e9253ea370044a30143762a8a5a88194014f504d1ee2c8da93218a2d0f298428a978531504a80e122001156cfd25acf4b23812489e3d24906483348e3d12b85c1464a0a193048617ca498600015d2911a,0x13146a41e0030de0002b8da3e84685a203940c947a03b28c6847c85e072294a49860061bc000d81b47d1019441f43d8fb0c96c85692c0381900152a93218a100002564a4328dac9f2649501c1b4022964ad1b9036320028c5,0x11260002b9024a47d1049aa016d940b8b922e2dc6e8f8076694549150583d46c8c400a325b21f755c3dc590a62a03ec3f8ab1ce6e92514554632c2380a0120264f2430be28c942471e895c2e2530c8348100d954835cab8b3,0x10b820c7310309284c48a530c8348100d954835cab9a90782ccc50030de0002b8da3e84685a4a10547ccc99f75ce389729c53c2394e090407a7ec7d90b1246e9250eb2e292c518cb08e91c7a2570b80e49d909258524a71c9,0x11a40806caa41ae55cd483c00015c6d1f42352882a1a4098450069a729645c468b602e2e4361b80226ec550ca00a6d4990c51689501c2591c03241980801202db29ab2be86814a191368200e20394082e4ea0720485c3e257,0x1012824962491a20242790807a12000245354414b604518011c70a0720491c7a0030de10c6f0000ae4082510a4142d65195f4340a4d504c43281cd38764b00e08b00d4aa5f4d28e822a14c5a4a142e1f12b85c42624529864,0x116b28d058821162f10390248e3d025873356114858923749286587e4ae1700186f00015c411024a47d08da1b948130d28a934e52c6200516c9a46587e356114d483c166628001022362d06436600290c2fa4b1468080e00a,0x19483ec3f8ab1ce6d64f9ba49432c3f11a9447d64e2530c884c4890309220c730d204035caba0720485c3e2471e895c2e0d95481581b0030de14cf685b01c0002a0da5d007104b65406b98050091f21781c8a50120cc64366,
0x118295c2e05606c46c839bb2b6369740b331410c6f0030de14cf685b01c0002a0b4427295b21f755c3dc59145546298a82430be28c9420203882db180a012024198c86cc754cc8c51682d4bea5407096503a0913686014a1b,0x13da16c070000a82d2538543481308a00d34e52c8b88d23641cd59f93520f0000db16f2980691711a454310b602e110000b90d812cea9b84928e81ca591c08e43884909e0200482b13e02c238ca49494c56a3339611c70a37,0x10780002a20c066020048c800a02ce90cb13e8e81c82a0748cc968230c24081e8c5080414329b40226e4361092f62e00ba391d40a48821805284e52a170f88dc6085606c42cee9bb2b686c6d8b794c369740030de2ccc5053,0x11d03240d8d90a00005aa1a3728590910395053c6b0203561146d9070006910d0d84243488db6722a151060004aa9d84b85441800122a0d0f61510600008a43c3b1a6098458069a51d0454298b494e6acfc91b20e369741a9,0x138e32cd38761ce2d46b8870ee2142382b22a14c9a9bc34a3a05c86c1b2140749ae1666280186f0863782290f3520f0000b5372314810ea1b47290507222f2a4fc8da0406a9478d710e4580691b6ce34c248230c2454299a5,0x11360a4882180523d4949150a6694740d90a03a4d70f9156310028c90366e0089b51666a41e00016a868dd0ca42c84a552dc3ea500250001c8064248901c6b68e405138a3583a0283f68043d9a6266110d504c1a4080fb866,0x11a8524978392aa8080e1d807c81d211d50ba75c8f8740509583d1f72bc39cd68771ec94c321a6098349b39fb1b876c5b1ab08a1ec7a91a01a45e549235521cc6702207482d5c9cb3c436cee82b2c63acb890a3d040e54209,0x115a34c48a12954310028c9036364282173d636d161b80226d459a554ec0005aa1a3743295287634c1308b00d3567e48d90722a14cd28e83520f0000b51b68b02b9463423d81d9f52805150f0fb7c63900c83a12838cb6833,0x107c5dd5f1d9148499660280745d57b9b516636d160cb49611c158d710e75c3b8431bc114878030de0005a9172f0298111d44260aa5587634c1308b00d3563688d87e22a14cd28e83520f0000b519692c7ca560f435810253,0x13f63ecdd2a519692c738b53ee198000b543445c6ccad33a8280e0392aa81c5d9d807c2181b9db3e022cb102a95620ced1d70ee0005a9172f0298a3022404210a21d429082109cac09e1200000801212d5580b2e85e8f61da,0x14140710393510e5ad0b0294272b10494c29287c740193aa4cca28d31ca5004294a3e80a8f9903144541018e91c64681186128e15c538b22040f47b03b432238bcba12127007c93f1ea4a48296c15639c759c31f61fc85892,0x126611091a7d206124398521a40806ccad3ee198eb87738e32c6b8870ee2142382b20a5b0da8b31b68b03d9681d670c858923f63ecdd2a519692c2a20c0863780186f08a43c000b543445db4190284050410372967f8459ba,
0x13561148d00d22eda08a85334a3a02a20c0863780186f08a43cd483c0002d50d0d395c28d252db0140252185f4923440484f4040702400041660c259a440e908e50511880150492c392654648ca3aa174e28d62100f43a028,0x149628c9b018014025248d13122bc9c8f201213c2400008e51ce3051392654648ca38a3588403d0e80a099844206124418e60e61488296c26a6f03d9682162489d9413f63ecdd2a519692c258733962b03b8f63ee578d304c,0x12321dc7b1a609876c5b1ab08a468069176d07ec7d90b1243ec3f8eb3862ac7387b2d06e9528f5252414b61150a6694740db45832d25a554ec6a41e00016a8695314a1080dcfa02a1169e8f989a3144e9212db30e6c04397a,0x1148514698e5280214a51d807c7d0151d723e7542e9f32069581c074050288a825315a20ced07313080c748e323408c309470ae29c592120524081e8f6076964bfa1911c424e00f927e360100d395c85c629f72bc39cd68d7,0x11162f1058820ee3d8739ad0961cc7595c3962b0ed8b63f63708d00d22e1d8d304c35657d0d2a634a3a08a85308a43d22a0d444920d483c0002d46cae906e21c5d88b2c48180e2092980a81d20b33a3a00c94925e0e4aa829,0x11040dca5abd28a3107291c10a120950c73c8b64919dc24e8e8438bb144541032e328e15c538b21920b87b03b0500e87d87f15639c7191a046184dd0112044e4dc850252be8849c01f24fc7a92924aac0da8b30562b83d88c,0x12112bc2408406e7916c87b11822c5e0771ec12c399cb15876c5b1fb1b8468069170ec454298831cc348100d95d236d160d7232698261ab2be869531a51d011487a4541a889241a90780005a8866d2050a4a1f28664074019,0x11d6570e58ac3b62d8fd8dc4562848d00d22e1d88a85320612491a7d2661112986438a358ea85d0e80a0398521a40806cae91b68b06b9190ee3d8d304c35657cd28e80f62310d2a626e5e8c3a5210cda4299ed3520f0000b5,0x11b68b0da8b334a3a08a8530863782290f3520f0000b5960250198d40765910101c27406104add072554ec03e40e908eb91f1880152b24a2724206481b376248dc1392140f48296c26a6f0da8b319692d058823ee57825873,0x11727e842072104508f9207962000248f208e51c9c16138c144dd011392654dc91d192328844af26e5e84336938a3583a028266110398521a40806cae93962b0258732340348b8761ae4643b8f634c130d595f0f62310d2a6,0x10a2320029c53c2394e08c50fa4101e90b1243ace18cb154424bda391ae9246c25943671ca3a371aa118000490e49553b05441810c6f0030de114878001727e8ed04a394408ddcb24662281b99a66e21c5d8f922e6e436000,0x123e3880c9d652239db10e943e7d01514833a7dcec9472922181b94b3fc22cdd20a03881e58a030be7cc4d14326220d0b8731c851462085090908f4a3207279026a4b1468ece91eb10202804a091267a48f03914a024199c8,
0x14640e4640054765b8658d22140f4fa96026a608828651ea26462840368044ddcb21f245c8497b272868dc86c47235d248d826e3c51b8d508c000248720a8830218de0061bc2290f0002e4fd1da094728814b307094d10a57,0x13b4128e536a0226ecb09b54da4e50d1b90d80005c9361904c9751b1290050f404d29677cf284828a5207d03b1080dca39b21ee6bc439d91169e4fb02a274060f989a2864c4999fc4847a5258a33d62040500910685c04833,0x1126720289c5404214241e409a82d139eb3ce92800a433f84c9751e92483241980801222cd380b3a48e81ca3325a80c749029668e46ba491b04dc789c728e8dc6aa472cc118000490e4915068030de114878431bc0005c9fa,0x13e2790269d607c328029325d47a4921d91443241980801252cf280b1464dc789eb44a314161d525c7d46191401a46c561ca6d445c15846000124390030de114878431bc0005c9fa3b412925cb41762181b8834648180e209,0x13ea30cd28540ea1ac8a00d41660c8d8ac0f6848e536a46e3549b8f122e0ac230000921c91c8d7492360d483c0061bc2a20c0863782290f0002e4fd1da0952d40a14329a525269f20540e04a1451887dcdb1473c80ec67833,0x10007688d1d83eb2dc971d407c450069d736c45c330003b4468ec1f796c26d0c0294100710b8b140e4583b02842672c398e44640e50d95f476748d504c014024d395e0120ccfb02a190ba90185f3e6268999fc4847a525cb4,0x152452cff0eb440829b59453c67501f1d70ee39c5a94329a0005c9da190760fb1f326c51903117970608da011268ca0ddae31f245c8497b3721b0738b534e1d8000b91907d89b20622e829b58773ac0f88b00d3aa4cc8a8c3,0x11326d0088f43d46ec550ca00a3141611401a45e5c20724051cd993721291800a4313428c819f20547d65b9f796c764510c906602004a4b31c46c3980b28c12a5a8f922e6e4362491b0915068030de0005c9fa3b4bac0a149,0x10165d03b8854966382500008e0ac2487248a8342290f0863780186f0002e4ed9f622e7ce5d0991e87a8da01114640cdd8aa3e40a8650053ea30c6282c1f245cdc86c1920cc040090165d0ed2eb0061bc000b93f47d88acb9,0x13f47da5d89c0e63387b8b242e5ac5315010c0dd0d882156e78459ba10a5210536b2880510392028e6cc9b909292935230010702512189a286534519031065a8198d01f245cdc86c492360159f00768b8a59fd1920cc04009,0x124eaf8dd011354130bb1ec36a580d296f2eaeb47a9fb3e80a8f9cba2f6aac2500034e1d82382b22c0348acb90921c87c917252bd8bcaf83721b08d8b6256a0c64833010024059743b4bacd483c0863782290f0061bc000b9,0x141a00c379a90780005c9151972f06d1aa098328029a50a83141611401a69caf1170cc7da5d8c90660200491b16c02cba1da5d600c379a90780005c9fa5d87705115024431c538b224a6f87b03b1880147d87f15639c658da,
0x14363ad401db3cc92d1f0e54fe414329f52c039d0e9470ae7dcd79233b880c940a22a029c590ab55e5248519834065cae8f60763d44c9b40226ec7d9b90d83e48b8fb44466d461d525c85c629a60986942a1ab4027e976245,0x108a43c0186f0002e48acbd2408180e24600282c412434c68681494557484d2492418e824a621922095c8f9275043a00c8280747581f0e323408c309d91444081e8080124acd590b1a40ac4f80b08e424bd9295ec9246c259,0x138e51cf404d08c000f28c43d620425946288684050090722940483319001465cbc38a3e824872396898628403ea580a38573ee6bca490a330680cb95d1ec0ec7a899368044dd8fb3721b07c9171f6888cda8c3f4bb0218de,0x105627c650051920cc0400947675405946094000eb87708e0ac8b00d22b2f4828651ea26462840368044ed9e63763ec8d8dc3f4bb11c8d73721b08497b0921c85c01716b2c00186f0863782290f166628000b645a144e491e,0x16da915068431bc11d5384521e00c379a907869d768003ec4565fa3616c8b4002576dc7dc5b22d00091db697c16c8b40023797c52c5b22d00069d7688d16c8b4001176d84485b22d00011d538612040f41103a052d80858d2,0x11b812c399f52de468069a41ba4565fa476da915068030de10c6f04754e114879176d86a41e0b645a000fb2a81a29200084800092c5184b28c02804a43134024199f2054320029fb40232c6d1aa0987d4619a50a831416247,0x108a3acae0cb0fc12c398e76de95db72554ec7d9540030de6a41e1a75da10c6f04754e11487800237309851f6550000c3cc156e7d9540001cedbcec9f655000043cc01469280080a01290c4d2491a2024279f2054120001fb,0x198a000d53700a84517700034b3152a9145dc00072cc40584517700018b30c069176d846e61000228bb80c8e34423a4c92520707a026a592b4795011eb102320029c45ce028048e5602314549c9120024279a4098120001ab,0x13d7330a300a5de00025ccb0709553b2576dc966648004a5328048030de02664000014bbcad0c86e20012ccc9066321b8800013320028c598632e63000190dc4ef1aa6e000075cc71b46a9b8000197318261a75da6a41e1a5,0x19826266800031534cc90e899e000f4cd20e8121b9000473344578486e4000c4cd00323ae638e76de396620e399c000744cf0001148784754e10c6f04b9960002437244294a650001c7338e900a5de0011dccd10202977800,0x83711735843cc010735c42cd8001364241e49aa00042cd842e8ca6a00010735d3d18a9a600045cd609a7ae661e99a4000f24d50728ee66a3797c8e6688004653509d187
]
def formula := (demand.map request ++ pins.map pin) ++ arcs.map deny
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem arcs_valid : arcs.all valid = true := by decide +kernel
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat formula := checkW_sound formula keys 11 words (by decide +kernel)

theorem blocked (f : (Nat × Nat) → Fin 5)
    (pinned : ∀ t ∈ pins, (f (vertex t.1)).val = t.2)
    (proper : ∀ t ∈ arcs, incompatible (vertex t.1) (vertex t.2.1) = true → f (vertex t.1) ≠ f (vertex t.2.1)) : False := by
  apply unsat
  refine ⟨coloringBit f,fun c hc => ?_⟩
  rcases List.mem_append.mp hc with left | right
  · rcases List.mem_append.mp left with a | b
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp a
      exact request_ok f v
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp b
      have eq := pinned t ht
      have bound : t.2 < 5 := eq ▸ (f (vertex t.1)).isLt
      refine ⟨2*var t.1 t.2,by simp [pin],?_⟩
      unfold litVal
      rw [show 2*var t.1 t.2/2 = var t.1 t.2 by omega,show 2*var t.1 t.2%2=0 by omega,encoded _ _ _ bound]
      simp [eq]
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp right
    exact deny_ok f t (List.all_eq_true.mp arcs_valid t ht) (proper t ht)
def normalize (a b c d x : Fin 5) : Fin 5 :=
  if x=a then 0 else if x=b then 1 else if x=c then 2 else if x=d then 3 else 4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem injective_recode : ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ x y : Fin 5, x ≠ y → normalize a b c d x ≠ normalize a b c d y := by decide +kernel

def inCross (v : Nat × Nat) := decide (v.1 < 31 ∧ v.2 < 31) && !incidence v.1 v.2 && incompatible v (0,0) && incompatible v (1,1)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem arcCross : arcs.all (fun t => inCross (vertex t.1) && inCross (vertex t.2.1)) = true := by decide +kernel

theorem noFive (f : (Nat × Nat) → Fin 5)
    (proper : ∀ u v, inCross u = true → inCross v = true → incompatible u v = true → f u ≠ f v) : False := by
  let a := f (vertex 1)
  let b := f (vertex 6)
  let c := f (vertex 9)
  let d := f (vertex 22)
  have ab : a ≠ b := proper (vertex 1) (vertex 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ac : a ≠ c := proper (vertex 1) (vertex 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ad : a ≠ d := proper (vertex 1) (vertex 22) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have bc : b ≠ c := proper (vertex 6) (vertex 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have bd : b ≠ d := proper (vertex 6) (vertex 22) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cd : c ≠ d := proper (vertex 9) (vertex 22) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let g := fun u => normalize a b c d (f u)
  apply blocked g
  · intro t ht
    simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · change (normalize a b c d a).val = 0
      simp [normalize,ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]
    · change (normalize a b c d b).val = 1
      simp [normalize,ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]
    · change (normalize a b c d c).val = 2
      simp [normalize,ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]
    · change (normalize a b c d d).val = 3
      simp [normalize,ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]
  · intro t ht he
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp arcCross t ht)
    exact injective_recode a b c d ab ac ad bc bd cd _ _ (proper _ _ first second he)

def Box := Finset (Fin 31) × Finset (Fin 31)
def cell (z : Nat × Nat) : Fin 31 × Fin 31 := (⟨z.1 % 31,Nat.mod_lt _ (by decide)⟩,⟨z.2 % 31,Nat.mod_lt _ (by decide)⟩)
def hit (Q : Box) (z : Nat × Nat) := (cell z).1 ∈ Q.1 ∧ (cell z).2 ∈ Q.2

theorem overflow {k : Nat} (R : Fin k → Box)
    (legal : ∀ i p, p ∈ (R i).1 → ∀ l, l ∈ (R i).2 → incidence p.val l.val = false)
    (cover : ∀ p l : Fin 31, incidence p.val l.val = false → ∃ i, p ∈ (R i).1 ∧ l ∈ (R i).2) :
    6 ≤ (Finset.univ.filter (fun i => ¬ hit (R i) (0,0) ∧ ¬ hit (R i) (1,1))).card := by
  classical
  let S := Finset.univ.filter (fun i => ¬ hit (R i) (0,0) ∧ ¬ hit (R i) (1,1))
  change 6 ≤ S.card
  by_contra! small
  have both (i : Fin k) (u v : Nat × Nat) (ui : u.1 < 31) (uj : u.2 < 31)
      (vi : v.1 < 31) (vj : v.2 < 31) (hu : hit (R i) u) (hv : hit (R i) v) :
      incompatible u v = false := by
    have a := legal i (cell u).1 hu.1 (cell v).2 hv.2
    have b := legal i (cell v).1 hv.1 (cell u).2 hu.2
    simp only [cell, Nat.mod_eq_of_lt ui,Nat.mod_eq_of_lt uj,Nat.mod_eq_of_lt vi,Nat.mod_eq_of_lt vj] at a b
    simp [incompatible,a,b]
  have avail (u : Nat × Nat) (ok : inCross u = true) : ∃ i : S, hit (R i.val) u := by
    obtain ⟨⟨⟨rangeU,clear⟩,a⟩,b⟩ := (show ((decide (u.1 < 31 ∧ u.2 < 31) = true ∧ (!incidence u.1 u.2) = true) ∧ incompatible u (0,0) = true) ∧ incompatible u (1,1) = true by simpa only [inCross,Bool.and_eq_true_iff] using ok)
    have smallU := of_decide_eq_true rangeU
    have blank : incidence u.1 u.2 = false := by cases e : incidence u.1 u.2 <;> simp_all
    have blank' : incidence (cell u).1.val (cell u).2.val = false := by
      simpa [cell,Nat.mod_eq_of_lt smallU.1,Nat.mod_eq_of_lt smallU.2] using blank
    obtain ⟨i,ri,ci⟩ := cover (cell u).1 (cell u).2 blank'
    have hu : hit (R i) u := ⟨ri,ci⟩
    refine ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩,hu⟩
    · intro h
      have no := both i u (0,0) smallU.1 smallU.2 (by decide) (by decide) hu h
      rw [a] at no
      contradiction
    · intro h
      have no := both i u (1,1) smallU.1 smallU.2 (by decide) (by decide) hu h
      rw [b] at no
      contradiction
  let recode (i : S) : Fin 5 := ⟨(Fintype.equivFin S i).val,by
    have h := (Fintype.equivFin S i).isLt
    rw [Fintype.card_coe] at h
    omega⟩
  have inj : Function.Injective recode := by
    intro i j eq
    apply (Fintype.equivFin S).injective
    exact Fin.ext (congrArg Fin.val eq)
  let best (u : Nat × Nat) (h : inCross u = true) := Classical.choose (avail u h)
  let f (u : Nat × Nat) : Fin 5 := if h : inCross u = true then recode (best u h) else 0
  apply noFive f
  intro u v hu hv cross eq
  change (if h : inCross u = true then recode (best u h) else 0) =
    (if h : inCross v = true then recode (best v h) else 0) at eq
  simp only [dif_pos hu,dif_pos hv] at eq
  have equal := inj eq
  have uhit := Classical.choose_spec (avail u hu)
  have vhit := Classical.choose_spec (avail v hv)
  change hit (R (best u hu).val) u at uhit
  change hit (R (best v hv).val) v at vhit
  rw [←equal] at vhit
  have ranges (z : Nat × Nat) (h : inCross z = true) : z.1 < 31 ∧ z.2 < 31 := by
    simp only [inCross,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    exact h.1.1.1
  have u' := ranges u hu
  have v' := ranges v hv
  have no := both (best u hu).val u v u'.1 u'.2 v'.1 v'.2 uhit vhit
  rw [cross] at no
  contradiction
end PEqualNP.Outside.L_meta_10008.OneCut
