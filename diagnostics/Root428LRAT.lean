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

namespace PEqualNP.Outside.L_meta_9246.TrimmedRoot428
open PEqualNP.Library.LRAT
set_option maxRecDepth 16384 in
def bank : List (List Nat) := [
[6,148,113],[148,113,6],[41,84,111],[111,41,84],[113,6,148],
[449,273],[273,343],[273,345],[25,43],[25,115],
[25,63],[151,43],[151,115],[151,63],[43,115],
[43,63],[275,115],[451,63],[115,453],[115,63],
[455,117],[219,347],[219,117],[457,117],[459,117],
[347,277],[117,277],[117,461],[65,67],[65,69],
[65,9],[153,67],[153,69],[67,221],[67,69],
[67,9],[279,69],[221,9],[463,9],[69,465],
[69,9],[9,467],[45,281],[45,27],[45,283],
[45,285],[281,27],[351,27],[469,27],[27,283],
[27,471],[27,473],[27,285],[27,353],[287,87],
[287,71],[47,475],[47,87],[477,87],[479,87],
[87,481],[87,71],[87,483],[355,73],[357,73],
[359,73],[485,73],[487,73],[489,73],[491,73],
[73,361],[493,89],[495,89],[89,223],[289,363],
[289,497],[365,29],[291,29],[499,155],[225,29],
[225,155],[29,501],[29,503],[29,155],[367,157],
[367,119],[293,157],[293,119],[369,157],[369,119],
[371,157],[371,119],[157,373],[157,375],[119,373],
[119,375],[74,504],[90,506,226],[182,508,510,512],[378,514,516,518],
[120,10],[520,122,294],[522,524,20,526],[12,124,48,528],[30,50,184],
[126,76,186,16],[530,296,532,534],[536,298],[538,380],[382,92,384],
[386,388],[540,300],[52],[390,228],[392,542],
[2,544,158],[302,546,548],[550,552],[554,54],[160],
[394,304],[556],[558],[560,562,564],[396,566,306],
[568,570,56],[572,574],[398,188,576],[230],[162,32],
[190,18,128],[400,578,94,580],[582,192,232,584],[402,194,404,308],[586,588,590,234],
[406,408,592],[236,238],[410,310],[312,412,314,316],[34,594,164,596],
[414,598,600,602],[240,604,242],[318,606,196,320],[244,38],[166,608],
[78,246,248],[198,200,610],[168,322],[324,612],[202],
[58,326],[204],[614,616,618],[250,620,622],[130,206],
[328],[208,96],[98,132,624,626],[252,416],[254,134,628,100],
[630,136,256,632],[138,634,258,102],[636,638,640,642],[22,104],[60,644],
[330,140],[210,646],[260],[648,650],[652,418],
[654,656],[170,142,212],[213,171],[80,658],[660],
[662,664],[262,666,332,264],[266,144,214],[172,174],[668],
[177,66,220,462,466],[176,106,670],[14,672,674],[676,420],[425,454,218,456,458,276,460],
[681,366,292,368,370,372,374],[422,424,426,678,680],[268,682,428,270],[5,64,152,66,278,464,8],[685,354,356,358,484,490,360],
[108,4,178,684],[430,686],[689,354,356,358,486,488,360],[432,688],[690,692],
[694],[434],[436],[438],[696,698],
[700],[702,704],[440,706],[708,710],[712],
[714],[209,583],[209,587],[99,163],[99,191],
[253,191],[653,99],[383,31],[171,31],[171,127],
[171,255],[81,523],[81,531],[81,631],[135,319],
[139,413],[263,241],[263,135],[263,139],[267,413],
[267,319],[267,139],[399,125],[193,77],[615,125],
[177,125],[177,77],[177,195],[15,509],[15,515],
[15,525],[15,579],[15,589],[15,595],[15,599],
[131,247],[257,245],[257,59],[23,165],[23,131],
[331,59],[143,245],[143,247],[143,617],[143,257],
[143,23],[173,165],[173,247],[173,23],[173,331],
[107,165],[107,245],[107,23],[107,331],[703,23],
[441,165],[441,23],[211,511],[211,567],[211,571],
[649,545],[663,625],[667,211],[673,211],[709,635],
[547,123],[19,187],[201,123],[639,123],[61,507],
[61,517],[61,533],[61,591],[61,601],[329,611],
[645,329],[647,205],[261,603],[261,613],[261,623],
[657,329],[659,205],[661,651],[665,205],[675,203],
[699,205],[701,609],[711,695],[713,693],[577,161],
[231,549],[641,231],[141,575],[145,141],[671,161],
[439,519],[439,565],[305,385],[593,305],[207,227],
[207,295],[213,227],[213,129],[213,327],[333,295],
[333,129],[175,227],[175,385],[707,129],[301,185],
[53,529],[159,11],[33,159],[581,53],[585,53],
[597,53],[39,185],[249,11],[97,389],[97,159],
[627,53],[629,39],[633,53],[259,11],[259,33],
[105,505],[105,185],[105,315],[435,513],[435,527],
[101,321],[103,317],[265,243],[265,101],[265,103],
[215,317],[215,321],[215,103],[215,643],[253,411,342,344],
[253,99,272],[677,411,448,342,344],[127,31,24,274],[81,31,114],[81,127,62],
[81,255,114],[423,81,42],[269,81,42],[109,31,24,274],[109,537,24],
[109,539,24],[109,255,150],[109,81,42,62],[431,383,24,450],[431,269,24,150,42],
[691,127,24,274,452,62],[135,241,116,348],[139,319,346],[139,135,218,348],[267,135,116],
[425,637,218,276],[77,125,64,278],[251,79,152,220,68,8],[15,125,68],[15,77,8],
[15,399,220],[15,193,68],[15,195,8],[683,15,66],[5,125,64,278],
[5,561,64],[5,569,64],[5,193,152],[5,251,152,8],[5,177,66],
[5,15,66,8],[165,95,44,350,470,352],[245,95,44,468,282,352],[59,165,44],[59,247,44],
[143,21,280,350,472,284],[173,563,280,26,282,284],[107,59,26],[107,131,26],[429,59,44],
[429,131,44],[393,187,286],[405,19,46,476],[607,19,46,482],[201,19,46],
[61,123,86],[61,187,70],[61,19,86],[427,167,46],[179,19,46],
[179,167,46,70],[179,61,474,70],[433,187,286,70],[433,405,46,70],[697,201,46,478,480,70],
[261,203,72],[141,231,88],[145,161,222],[705,161,88],[715,145,492,494,222],
[207,305,362],[207,129,288],[333,327,362],[175,129,496],[679,327,288],
[33,301,28],[605,11,154],[39,11,28],[39,315,290],[249,33,290],
[249,311,290,224,500,502],[97,53,28,154],[105,33,28],[105,97,498,28],[271,53,364],
[437,185,154],[437,159,224],[101,243,118,376],[103,321,156],[103,101,292,376],
[215,101,118],[35,7,21,95],[73,205,687,669],[89,161,417,141],[183,83,51,133],
[71,167,179,61],[89,161,141,421],[133,82,183,209],[51,334,121,13],[379,339,543,235],
[75,181,53,311],[235,338,379,163],[183,217,395,233],[91,337,93,19],[29,53,97,105],
[79,37,387,95],[19,336,91,403],[19,336,91,407],[75,181,381,33],[137,37,21,23],
[199,85,55,309],[167,147,229,309],[21,36,51,79],[391,147,17,557,203],[21,36,3,137],
[33,180,75,237],[17,84,51,199],[79,37,551,95],[223,231,419,145],[233,216,183,163],
[17,442,121,415],[349,241,135,139],[13,335,51,3],[35,7,21,409],[17,146,93,189,167],
[49,40,51,3],[35,7,21,169],[415,443,17,203],[377,243,101,103],[51,334,13,313],
[3,41,541,621],[33,180,75,401],[55,110,49,325],[325,111,55,239],[75,181,301,33],
[183,83,3,133],[35,7,21,131],[3,41,49,555],[199,85,17,203],[167,147,229,239],
[21,149,11,389,57],[21,6,121,35],[325,111,55,323],[307,446,297,3,573],[39,148,387,169],
[21,6,521,35],[619,444,303,397,79],[79,37,21,169],[21,149,11,57,39],[535,340,123,189],
[9,251,5,15],[123,341,299,559,197],[11,112,13,655],[297,447,299,307,197],[49,40,3,137],
[303,445,553,235]
]
set_option maxRecDepth 16384 in
def ids : List Nat := [
341,172,342,223,224,343,225,226,344,96,227,345,136,228,173,174,107,346,347,229,348,349,230,350,351,352,353,354,
175,108,355,356,231,176,137,232,109,357,358,359,233,360,361,117,362,363,364,234,365,366,367,368,369,370,371,372,
373,110,374,375,376,235,236,33,34,35,40,237,238,41,36,377,378,379,177,380,178,138,381,382,383,384,385,139,
386,387,388,239,389,390,391,392,393,394,395,396,50,97,80,179,53,118,12,54,67,60,397,240,68,140,241,141,
11,242,243,42,398,399,119,17,244,400,401,402,403,142,404,180,61,43,77,120,181,245,182,405,183,246,247,21,
406,143,248,57,81,144,98,184,121,2,111,1,407,145,78,18,22,26,69,122,82,83,408,23,19,62,3,16,
44,409,249,99,410,8,45,27,112,123,124,250,411,28,4,412,413,251,252,146,414,46,47,253,254,255,415,84,
10,256,147,416,85,417,257,86,418,419,185,186,51,258,100,420,187,188,259,421,13,422,87,423,260,261,262,263,
264,424,265,425,426,427,63,113,428,88,189,14,125,190,24,429,430,148,266,267,431,432,268,269,433,434,435,270,
436,437,271,59,114,58,89,438,272,439,90,440,149,48,29,115,5,91,441,101,273,442,102,191,443,192,444,103,
20,6,445,126,150,274,9,49,30,7,446,92,93,447,193,448,449,450,275,31,194,451,452,453,127,195,454,276,
151,128,152,277,196,278,455,55,153,197,129,198,25,279,456,457,199,32,130,94,280,131,52,458,459,95,15,460,
461,281,282,283,462,463,200,464,465,284,466,154,104,155,467,468,285,201,286,70,287,288,469,470,471,472,473,474,
475,476,156,477,116,289,290,291,478,157,479,480,158,481,482,292,202,483,484,485,486,487,488,203,293,204,489,490,
491,294,295,205,296,159,492,493,494,495,496,497,498,37,71,499,500,501,502,297,298,503,299,504,160,505,506,300,
507,508,105,509,510,511,512,513,514,515,516,132,301,517,518,302,519,303,520,304,305,521,522,306,523,524,525,526,
307,527,528,529,530,531,161,162,532,533,534,308,535,536,206,537,309,538,539,540,541,310,163,311,207,542,312,208,
209,133,210,543,544,79,545,546,547,134,548,549,135,550,551,552,313,553,211,554
]
set_option maxRecDepth 16384 in
def words : List Nat := [
0x114007a4c083300083c0e6c8090002317c078b5ff6d0ff000e027e2c7f434028005b10f34dfb0d00a0009a070618adeb298509845baf0540002e6ad3947c5001e93020cc000001b42a0fa2a,0x103803a8404a8c06328017fc5934802a1c05330008045e6c809000d1148858be062801000059235a58ba042801000059235a111c830500b8340d03803a840434802a1c05a8c063280182c0c,
0x1330008045e6c8090018b3a4d94ee085e8b280cbc03803a840434802a1c0533000a8c0632801814be0f012a14135201181cc16d892000eb548a34e9300d00a0004b4dcb58c12e2d84f7f457,0x1af0540013524ce58ca0e0500b8340d03803a840434802a1c05a8c063280182c0c14007a4c083300083c0e6c80900089094178c6092d84f7f45703803a8404a8c06328017fc5934802a1c05,
0x13300083c0e6c80900003224248d212328018b18f0001161c934f2110500b8340d03803a840434802a1c05a8c063280182c0c14007a4c083300083c0e6c8090003313c248ce10298509845b,0x12d84f7f45703803a8404a8c06328017fc5934802a1c05330008045e6c809000a33a4d88da153983c001a3244df8d4a00500b8340d03803a840434802a1c05a8c063280182c0c14007a4c08,
0x134802a1c05a8c063280182c0c14007a4c083300083c0e6c8090002301ca94f6180500b8340d03803a840434802a1c05a8c063280182c0c14007a4c083300083c0e6c80900023664078dd33,0x17f45703803a8404a8c06328017fc5934802a1c05330008045e6c80900003214538e21d510789947d4100f000ef0dc6f4f8ce510789947d4100f000310dc6e28e1a0500b8340d03803a8404,
0x1018793521e298509845baf054000ef24ce58e4d132801000c704455500d00500b8340d03803a840434802a1c05a8c063280182c0c14007a4c083300083c0e6c8090002320c074fccf2d84f,0x182c0c14007a4c083300083c0e6c8090002513ca950a20510789947d4100f001430dc6f5044e0500b8340d03803a840434802a1c05a8c063280182c0c14007a4c083300083c0e6c80900023,
0x1018ca00400014093ed442181402e0d0340e00ea1010d200a87016a3018ca0060b0305001e93020cc0020f039b20240009c0b0e49550e240500b8340d03803a840434802a1c05a8c0632801,0x102a5305c0e00ea1010d200a87014cc002a3018ca004a5434ac1ecaf450001e4e38ed38a38f8a4511520110000b03470356278b9900007b4acc55563a8980e00ea1010d200a87014cc002a3,
0x1018ca005ff164d200a87014cc00201179b2024e08b09e0a6210be880ae8b0c2940b0038e0000788514cd61381402e0d0360b0305001e930220f039b2024074fc82134cf1f8220525506034,0x1514001e41151a166ee1b6799596dbc4100f965bb0f012a14135201195dac03803a840434802a1c0533000a8c063280100079045455f89a7f9b43fcb810833814b613dfd15c0e00ea1012a3,
0x10046d3204649c3c04a8504d48044ba0ec4d6a47f2641917d131a87219c5001e93020cc000000401f3063c3d59b74157381593851046d374c034028b44d8200a8a30c80018c4b3f45b644a4,0x10d00a00069184254b4a61426116ebc150b20baad0b5630816908deb0a1e509d6708965084480910403c05674411ac093a1d1599171b04322099398444880e00ea1010d200a87016a3018ca,
0x18340d82c0c14007a4c0883c0e6c80938c7e3384d20d3f08814954180d00a94c1703803a840434802a1c0533000a8c06328012943a0004b1ac6301c48094001a4618f57c26a2b7c9fc0760a,0x134802a1c05a8c063280182c0c14007a4c083300083c0e6c809096310000322417294607ec650f012a14135201116ca43f04468447160463983c2303d52c58640779148090c7c17c830500b,
0x1179b20240000cd121426258d41888f6c5461b83b424002a90135d09400519e45d0d00a9dc5614007a4c0833000224a50e86e51c963506223db2000032a817298a00500b8340d03803a8404,0x11a81ba7c1e280102c4706b091aac9c10ce70212003803a840434802a1c0533000a8c06328010010c4383b1363e33c524b8b613dfd15c0e00ea1012a3018ca005ff164d200a87014cc00201,
0x1245ad32c2d1d01a32840276382363b250d200a87014cc0003950c260e0f51c49437c07120000ed0e4306312c0b1ac051c6401da2b2103728c6f554283480000c89150318fccb0b474068ca,0x10305001e930220f039b202422052550603402a5305c0e00ea1010d200a87014cc002a3018ca004a5789d75b82d1d1615c55f3a40017c0b06c710e6412b8422700e00ea1012a3018ca006aa,
0x108814954180d00a94c1703803a840434802a1c0533000a8c0632801295e4610f060e0b1388f3dde50000b3e05f0b0250ec710e6425509550c260e0f578dd55b11b5b40720c1402e0d0360b,0x1098d0054610946805817298ab6640000cd507cd9778411ad171b0441cc0e00ea1010d200a87014cc002a3018ca004001f4053621f250df01c830500b8340d82c0c14007a4c0883c0e6c809,
0x10f54b6bc4d8f90d755ae3f2af4b0480910403cca0069c3e41917c2b2b09721c7219c5001e930203a1b9472590f34d6d2c41c1a0200a8a30c8620667307c3402a710729606a99074cc00085,0x109d67089650846d320b37b0318fc8814679176771590135c55500c618663198c94982f1b4562783c04a8504d48044100ec7f265131a8bb190121308144cbf18cfc111a111c58118e60f08c,
0x101a0b0320f039b2024382363b250d200a8701639274412b84248cb006e9f078a00406b9004a0c5f90cc704e28e3e2914440a0d0795140c0d6110d87d360040baad0b5630816908deb0a1e5,0x1709b624a3177d195a02c908f97e9f55fd23225f7600e15f5363d59b745c155959386a466da58b9573811046c5e1de45202431f1912905a181fb194e3714242801402e0d0340e00ea1012a3,
0x1000cf204af369315420c0005b04c5d64d473c4e58e4ee2d8ed284b58c1874f0924d0a61426116ebc150bc2ce413018f484dd2bc5c22d7f2e98130cae1ecad79d1b5a41b9051d5aa3264635,0x10e5480ecbb1901190c003085b04c4c2f45d1fa443d19351d957a9dd5d42f1b4562783c04a8504d48045358c8e43c5874f0924d0a61426116ebc150003085b04cbd1741190d7b7c1f648128,
0x15201138d14000af09cc22f85d1f84c2f40d0e6452ac70354952180a0d079138073401402e0d0340e00ea1010d200a87016a3018ca0060b0305001e93020cc0020f039b20240009c8308c0d,0x13d50b23862354d92acbb0000d07c030e4ad91814954180d00a94c1703803a840434802a1c0533000a8c06328012950f6e100b0d1508d482084d33cda2004c04e44168607ec650f012a1413,
0x19cc1f9c41ca581aa641d2142634015184251a01605db4168607ec650f012a14135201138c7e3384d20d4808814954180d00a94c1703803a840434802a1c0533000a8c06328012950d09838,0x1174af09cb11f8be0343991cab1c0d525486028341e44e01c830500b8340d82c0c14007a4c0883c0e6c809178779148090c7c644a43f04468447160463983c2303d52d0e128317e43318819,
0x134802a1c05a8c063280182c0c14007a4c083300083c0e6c8090002702c06034399212103803a840434802a1c0533000a8c0632801374af10923638b3904c0280102f64530dab1347000005,0x1a4c080e08d8ec9434802a1c058e49d2fd01188199cc1f0d00a9c41ca581aa641d330002142634015184251a01605ca62acbb00005034031001f924ab1c0d5254860500b8340d03803a8404,
0x1088149541894c1703803a8404a8c06328012943a02e4801c48128317e4331a81ba7c1e280102c6471708b5fcba604c32b87b2b646098383d50b23862354d91fc990645f44c6a1c86714007,0x134802a1c0533000a8c063280110cae025620000510549928474b4a61426116ebc1503c04a8504d48044002cc375d1da7b83c04a8504d480442e7b4a61426116ebc15000118b3928341e4d4,
0x12ec300d6110d8340287d3600d92441524040baad0b5630816908deb0a1e509d6708965084480910403cca004b30dc6d3201917d131a87219c5001e93020cc0000000c1f124c903803a8404,0x14308e188d5364f94ad232241c1a0200a8a30c8620667307e710729606a9907485098d0054610946805817298a82dd435046e339441e2651f4361da2b210283488814679176771590135cab,
0x101e93020cc0008934827458b8108338641f1240000c310a0db5046e339441e2651f50403c0050c310dd4a508242801402e0d0340e00ea1010d200a87016a301a0b0320f039b20244e23cf7,0x11a01605c391a81ba7c1e280102c4704b08c874a29b0909bc954100f3ed440212003803a840434802a1c0533000a8c0632801000213b42900c051364b0e0f524d00146791743402a7715850,
0x100c4c138210a455934c903803a840434802a1c0533000a8c063280110c88024e8000450164c398444880e00ea1010d200a87014cc002a3018ca0049878000014c152ca12d537128317e433,0x1ae19faedbd3300077d767857711cea0bc6d1589e0f012a1413520110484c204da2b87b2b5b33384d20dad3d88f3e52b48c89071f74b08c874a29b0909bc954100f3ede100005020be26037,
0x12ec64044d15f88b604c317547168607ec6538c7e648f4655f06c0feac4fd58c205a4237a4ed79cec59c22594211202430ddd03803a840434802a1c05a8c06328014d60f3186198c66325f1,0x12426f2550403cfb510b42844a0c5f90cc68058170e46a06e9f078a0040b1669cf594dd591d359c4339c00084ed0a40301409939d46b8fcabd2ca70f9064e270d590f89a14007a4c081f83b,
0x1874a29b0909bc954100f3eddc1164c13a4d2fd011364b374af26563108c903803a840434802a1c0533000a8c06328010264e0802a28c32000ed154a90dc6300c290164f4dd2c2321d28a6c,0x11801534426210199cc1f9c41ca581aa641d3300018e4f150de2a0b750d4a3b0b63bd3e1b8a30d8768ac840a0db0c035844360d00a1f4d800003030050fdc62e04207c490ce33095424b08c,
0x18340d82c0c83c0e6c809028341e4d401d3d088149541894c1703803a840434802a1c05a8c06328012950a25222608f0615c8098383d493400519e45d9dc5614007a4c08224a5058161a63d,0x114007a4c0883c0e6c80901d3d08814954180d00a94c1703803a840434802a1c0533000a8c06328012950a2a0b750d4a0d8768ac840a0db000030c417530860e08d8ec948e49d105490500b,
0x1150de1b8a33186198c66325102edef6c0feac4fd58c205a4237a4ed79cec59c2259421120244100f11cea47d72158cc0f012a1413520111e87549cc23384d20dae824850500b8340d82c0c,0x10667307c3402a710729606a99074cc00085098d00546109468058175300000d7d0c44b47c5001e93020cc0002b55c3f388001b4191283b1fd022a8a6134702c01ba7c1e280101ac39044d1,
0x1a8c06328012950f6e100b0d1500053204079422a000182586d0a83e539d314007a4c0833000000180a89669d4d4c8b4284ec2d8ef4f86e28c361da2b2102836c4a0c5f90cc200a8a30c862,0x1640779148090c7c17e2d3f04468447160463983c2303d52d0e2b07b2bcda3384d20cd00500b8340d82c0c14007a4c0883c0e6c80908814954180d00a94c1703803a840434802a1c0533000,
0x17ac287942759c2259421120244100f2cc371b54e0645f0fce40acac25c871c867078d6210199cc1f9c41ca581aa641d18ca4168607ec650f012a14135201138c7e128317e4331a01605db6,0x1001892ed4f4c5508340004c5b17597946362882a084c4278298842fa202ba2c30a502c00c263653b628f34c5f55acb0481283a0b4924c591cb834015184253054b0102eab42d58c205a423,
0x10c2940b00333cb613dfd15c0e00ea1012a3018ca005ff164d200a8701601179b2024840667307c3402a710729606a99074cc000630c80014ca33640794973119270f012a141352011479e9,0x13901917c7219c5001e930201e35811518780d00b260bb53d883ca1f4bd7a2ca032f2052fa07305b6249524e8ea2d64d2f64f2fc3c04a8504d480464b2e4d0054613189e0a6210be880ae8b,
0x1084480910403cb30dc6d5382b2b09721d998dc22052550625305ca50e8bf18cfc111a111c58118e60f08c0f54b1606a06e9f078a0040b11c04c0ec7f75ab267ab56fac8685c5569131a83f,0x10ae8b0c2940b003124000405307e5313081940139445c22d7f2e98170c5a181fb194e38ed9665251711303cd8b4ece82d249316472e0c152c040baad0b5630816908deb0a1e509d6708965,
0x10625305c23350780d00b26007948d84cca20a821310b613dfd15c0e00ea1012a3018ca005ff164d200a87014cc00201179b2024e82d24931434028c18f2472e0d0054613189e0a6210be88,0x1044a71c04c0ec7f2641917d131a87219c5001e93020bb53d883ca1f4bd7a2ca032f2052fa07305b6249524e8ea2d64d2f64f2fc3c04a8504d480464b2e4b006e9f078a00406b0e8a405255,
0x17310a1e8d773400241024f550146791743402a771585001e93020cc0010124cf40e0274588929416058697240000cb91a46d1589e0f012a1413520110b926000133265484c55500000ccc7,0x128010b01a0afdb54edf948c89071f8098383d493400519e45d0d00a9dc5614007a4c0833000224a5008298842fa202ba2c30a502c27c980000b05e554208a14a7b16ac4156c7172b614c67,
0x1958c7198529ec5ab1055b1c5cad85322d033587a42d07670f64e53553ccd0c84207c492e46903035844360c54c1f43e2c01ba7c1e1ac394f55040d17245f4b29a27b57837d7a7bd79161f3,0x145d399593b72868058179540a0d07981d4f3340000c330365831c6614a7b16ac4156c7172b614c8b40cd61e90b41d9c3d93d540004e8904093895d3553ccd0c84207c492e469000034e40d,
0x19c41ca581aa641d3300018c322882a084c40009f104422e4690ce5807c49000030344068c620667307c3402a710729606a99074cc00085098d0054610968c661a38d4de7c8a00409095d03,0x15a4237ac287942759c2259421120244100f328012cc370143f03440008298842fa202ba2c30a502c27c410013331529964d607e53045461e03402c9814a2f34015184c6210199cc1f0d00a,
0x10be880ae8b0c2940b09f104f7430000952f23d8d96a218f1938fdc12303d52c581a81ba7c1e280102c43e1f035844360d00a0c44b5f04386c456fe284a8ef8651d0644a1b02eab42d58c20,0x10546109468058170e46a06e9f078a0040b10f87c0d6110d8340283112d7c10e1b114191286c0baad0b5630816908deb0a1e509d6708965084480910403cca004b30dc050fc0d100020a621,
0x123cf971c0a0d07913822052550625305ca50e81402e0d0340e00ea1010d200a87016a301a0b0305001e930220f039b2024071204a0c5f90cc620667307e710729606a99074cc00085098d0,0x187000194673cd523947475cda7655d85c0021cf122d518a4ea2d64d2f64f2fc3c04a8504d480464b2e5bc88e6a65a676aa696c22863a278505e1de45202431f1914d8b54c8200a8a30c84e,
0x15a4237ac287942759c2259421120244100f328012cc370143f03440008298842fa202ba2c30a502c27c413c5044186f4251aa6c7234802a1c05330005347f0006749e5b3b8768012480979,0x1a4c0883c0e6c80901c48128317e433188199cc1f9c41ca581aa641d2142634015184251a01605c391a81ba7c1e280102c43e1f035844360d00a0c44b5f04386c450644a1b02eab42d58c20,
0x10b474069242084d33cc22591e3f87921d059d481098383d471195523c88e9749f26c8a070680802a28c32028341e44e088149541894c172943a0500b8340d03803a8404a8c0682c0c14007,0x1ab42d58c205a4237ac287942759c2259421120244100f328012cc370143f03440008298842fa202ba2c30a502c27c411ed10000c92a1580a91c4309143cd35b4b1aac9c10c88110736b5e8,
0x114007a4c0883c0e6c80901c48128317e433188199cc1f9c41ca581aa641d330002142634015184251a01605c391a81ba7c1e280102c43e1f035844360d00a0c44b5f04386c450644a1b02e,0x1028341e44e3cd184206f5347fa6c7241d062285240c820802a28c329ec5ab1055b1c5cad85319e5b4987582485088149541894c172943a0500b8340d03803a840434802a1c05a8c0682c0c,
0x137079195199d481098383d4713fda42a862355132004c2fc633f04468447160463983c2303d52c5804e5423de64757057ce97656f4656b069242084d33cc221d513c08e9749f26c8a07068,0x127c4119519001092a4871c9d214007a4c08330002591e1b02eab42d58c205a4237ac287942759c2259421120244100f328012cc370143f03440008298842fa202ba2c30a502c27c41000ff,
0x11a81ba7c1e280102c43e1f035844360d00a0c44b5f04386c450644a1b02eab42d58c205a4237ac287942759c2259421120244100f328012cc370143f03440008298842fa202ba2c30a502c,0x103803a840434802a1c05a8c0682c0c14007a4c0883c0e6c80901c48128317e433188199cc1f9c41ca581aa641d330002142634015184251a01605c393cd18218793fcdc9d481098383d471,
0x1008298842fa202ba2c30a502c27c4121d05001072a9512285240c829ec5ab1055b1c5cad85319d1a3c08e9749f26c8a070680802a28c32028341e44e088149541894c172943a0500b8340d,0x1190793fcdc9d481098383d4711a81ba7c1e280102c43e1f035844360d00a0c44b5f04386c450644a1b02eab42d58c205a4237ac287942759c2259421120244100f328012cc370143f03440,
0x19541894c172943a0500b8340d03803a840434802a1c05a8c0682c0c14007a4c0883c0e6c80901c48128317e433188199cc1f9c41ca581aa641d330002142634015184251a01605c393c504,0x1a202ba2c30a502c27c41204975306f424a9a6c7234802a1c053300041caa0003b375521985240c829ec5ab1055b1c5cad85322d063c88e9749f26c8a070680802a28c32028341e44e08814,
0x13983c2303d52c581a81ba7c1e280102c43e1f035844360d00a0c44b5f04386c450644a1b02eab42d58c205a4237ac287942759c2259421120244100f328012cc370143f03440008298842f,0x105c39aac9c10c884351c0acad0f89a14007a4c081f83b1349b45c6c1046b1107303803a8404a8c06044a70c8422e46907c493186198c6652011324a82ec640484c2fc633f0446844716046,
0x14100f328012cc370143f03440008298842fa202ba2c30a502c27c41000c554c74068ca0b0cb6b09143cd35b4b1070680802a28c32188199cc1f9c41ca581aa641d2142634015184251a016,0x11a81ba7c1e280102c43e1f035844360d00a0c44b5f04386c4549c7f5306f424a9a6c7234802a1c053300041caa4a8ef8651d0644a1b02eab42d58c205a4237ac287942759c225942112024,
0x15563a1e87582485088149541894c172943a0500b8340d03803a8404a8c0682c0c14007a4c0883c0e6c80901c48128317e433188199cc1f9c41ca581aa641d2142634015184251a01605c39,0x11f83b1349b45c6c1046b11073044a70c8422e46907c493186198c6652011324a82ec640484c2fc633f04468447160463983c2303d52c5820497354965186e0ecdd85e252f0b3904c063da8,
0x149c7f5306f424a9a6c7234802a1c053300041caa31553505cb000659718c84da5855ba0f012a14134a6594c9928ddb76365a09234220519e45d9dc56404d74b98d895bf88db8238622ad02,0x1a7c1e280102c43e1f035844360d00a0c44b5f04386c450644a1b02eab42d58c205a4237ac287942759c2259421120244100f328012cc370143f03440008298842fa202ba2c30a502c27c41,
0x11e87582485088149541894c172943a0500b8340d03803a8404a8c0682c0c14007a4c0883c0e6c80901c48128317e433188199cc1f9c41ca581aa641d2142634015184251a01605c391a81b,0x1569d82285240c820802a28c329ec5ab1055b1c5cad85319cc73587a2451242da74f8f797d2578ceb0484c2fc633f04468447160463983c2303d52c58204970bc6d158cc0f012a141352011,
0x145c6c1046b11073044a70c8422e46907c493186198c66324a82ec64a9d2a484b05a9295186e0ecddaa4fa5bd825dd8b5d58a5cd875c585494ee1da039f1979fdb9a05c0a0dcf36d5c4555f,0x10baad0b5630816908deb0a1e509d6708965084480910403cca004b30dc050fc0d100020a6210be880ae8b0c2940b09f1046597000975db6a0fb6ad3969d4d0acad25ce30f89a1f83b1349b,
0x10546109468058170e5271fd4c1bd092a69b1c8d200a87014cc001072a8c554d3f698861e4ff37275204260e0f51c46a06e9f078a0040b10f87c0d6110d8340283112d7c10e1b114191286c,0x11b4563303c04a8504d480447a1d60921422052550625305ca50e81402e0d0340e00ea1012a301a0b0305001e930220f039b2024071204a0c5f90cc620667307e710729606a9907485098d0,
0x12a0bb192a74a9212c16a4a5461b83b375a9671c756dcd58515581cb579c9574db394747690a1e891448d7739403de5f495e33ac12130bf18cfc111a111c58118e60f08c0f54b1608125c2f,0x1619716112560c9c8046614903208200a8a30ca7b16ac4156c7172b614c8b422a83edab4e5a75342b2b49738c3e2687e0ec4d26d171b0411ac441cc1129c32108b91a41f124c618663198c9,
0x13e96f605776257562173
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem incompatible : ¬ FormulaSat bank :=
  checkW_sound bank ids 10 words (by decide +kernel)
end PEqualNP.Outside.L_meta_9246.TrimmedRoot428
