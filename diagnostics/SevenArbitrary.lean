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
namespace PEqualNP.Outside.L_meta_9806.CoreEmbedding
open PEqualNP.Library.LRAT
set_option maxRecDepth 65536

abbrev Atom := Fin 23
abbrev Code := Fin 32
def bitsLe (a b : Nat) := (a &&& b) == a
def bits (i : Atom) : Nat := (![0,11,22,24,27,30,31,34,43,44,46,47,49,51,54,55,57,58,59,60,61,62,63] : Fin 23 → Nat) i
def fixed : Fin 4 → Atom := ![3,7,18,21]
def target : Fin 4 → Code := ![1,2,27,23]
def consistent (i j : Atom) (a b : Code) : Prop :=
  (i = j → a = b) ∧ (i ≠ j → a ≠ b) ∧
  (bitsLe (bits i) (bits j) = true → bitsLe a.val b.val = true) ∧
  (bitsLe (bits j) (bits i) = true → bitsLe b.val a.val = true)
instance (i j : Atom) (a b : Code) : Decidable (consistent i j a b) := by
  unfold consistent
  infer_instance
def dom (i : Nat) : List Nat := (([[0],[0,3,8,9,10,11,16,17,18,19,24,25,26],[0,3,4,5,6,7,16,17,18,19,20,21,22],[1],[3,9,11,17,19,25],[3,5,7,17,19,21],[3,5,7,9,11,13,15,17,19,21,25,29,31],[2],[3,10,11,18,19,26],[0,3,4,5,6,7,16,17,18,19,20,21,22],[3,6,7,18,19,22],[3,6,7,10,11,14,15,18,19,22,26,30,31],[0,3,8,9,10,11,16,17,18,19,24,25,26],[3,10,11,18,19,26],[3,6,7,18,19,22],[3,6,7,10,11,14,15,18,19,22,26,30,31],[3,9,11,17,19,25],[3,19],[27],[3,5,7,17,19,21],[3,5,7,9,11,13,15,17,19,21,25,29,31],[23],[31]] : List (List Nat)).getD i [])
private theorem domainCover : ∀ (i : Atom) (a : Code),
    (∀ h, consistent i (fixed h) a (target h)) → a.val ∈ dom i.val := by decide +kernel
def num (i a : Nat) := 1+32*i+a
def request (i : Nat) := (dom i).map fun a => 2*num i a
abbrev Bad := Nat × Nat × Nat × Nat
def deny (t : Bad) := [2*num t.1 t.2.1+1,2*num t.2.2.1 t.2.2.2+1]
def bad (t : Bad) := decide (t.1 < 23 ∧ t.2.1 < 32 ∧ t.2.2.1 < 23 ∧ t.2.2.2 < 32 ∧
  ¬ consistent ⟨t.1%23, Nat.mod_lt _ (by decide)⟩ ⟨t.2.2.1%23, Nat.mod_lt _ (by decide)⟩
    ⟨t.2.1%32, Nat.mod_lt _ (by decide)⟩ ⟨t.2.2.2%32,Nat.mod_lt _ (by decide)⟩)
def assignment (E : Nat → Code) (z : Nat) := decide ((E ((z-1)/32)).val = (z-1)%32)
theorem atNum (E : Nat → Code) (i a : Nat) (h : a<32) :
    assignment E (num i a) = decide ((E i).val=a) := by
  unfold assignment num
  rw [show (1+32*i+a-1)/32=i by omega, show (1+32*i+a-1)%32=a by omega]
theorem requestSat (E : Nat → Code) (i : Nat) (h : (E i).val∈dom i) :
    ClauseSat (assignment E) (request i) := by
  refine ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,?_⟩
  unfold litVal
  rw [show 2*num i (E i).val/2=num i (E i).val by omega,
    show 2*num i (E i).val%2=0 by omega,atNum _ _ _ (E i).isLt]
  simp
theorem denySat (E : Nat → Code) (i a j b : Nat) (ha : a<32) (hb : b<32)
    (h : ¬ ((E i).val=a ∧ (E j).val=b)) : ClauseSat (assignment E) (deny (i,a,j,b)) := by
  have lit (k u : Nat) (hu : u<32) (ne : (E k).val ≠ u) :
      litVal (assignment E) (2*num k u+1)=true := by
    unfold litVal
    rw [show (2*num k u+1)/2=num k u by omega,show (2*num k u+1)%2=1 by omega,atNum _ _ _ hu]
    simp [ne]
  by_cases eq : (E i).val=a
  · exact ⟨_, by simp [deny], lit _ _ hb (fun e => h ⟨eq,e⟩)⟩
  · exact ⟨_, by simp [deny], lit _ _ ha eq⟩
def demands : List Nat := [
0,1,2,4,5,6,8,9,10,11,
12,13,14,15,16,17,19,20,22
]
def badPairs : List Bad := [
(1,0,0,0),(2,0,0,0),(2,16,1,16),(4,3,1,3),(4,3,1,8),(4,3,1,9),(4,3,1,10),(4,3,1,11),(4,3,1,16),(4,3,1,17),
(4,3,1,18),(4,3,1,19),(4,3,1,24),(4,3,1,25),(4,3,1,26),(4,9,1,3),(4,9,1,9),(4,9,1,10),(4,9,1,11),(4,9,1,16),
(4,9,1,17),(4,9,1,18),(4,9,1,19),(4,9,1,24),(4,9,1,25),(4,9,1,26),(4,11,1,11),(4,11,1,16),(4,11,1,17),(4,11,1,18),
(4,11,1,19),(4,11,1,24),(4,11,1,25),(4,11,1,26),(4,17,1,3),(4,17,1,8),(4,17,1,9),(4,17,1,10),(4,17,1,11),(4,17,1,17),
(4,17,1,18),(4,17,1,19),(4,17,1,24),(4,17,1,25),(4,17,1,26),(4,19,1,24),(4,25,1,3),(4,25,1,10),(4,25,1,11),(4,25,1,18),
(4,25,1,19),(4,25,1,25),(4,25,1,26),(4,17,2,17),(5,3,2,3),(5,3,2,4),(5,3,2,5),(5,3,2,6),(5,3,2,7),(5,3,2,16),
(5,3,2,18),(5,3,2,19),(5,3,2,20),(5,3,2,21),(5,3,2,22),(5,5,2,3),(5,5,2,5),(5,5,2,6),(5,5,2,7),(5,5,2,17),
(5,5,2,18),(5,5,2,19),(5,5,2,20),(5,5,2,21),(5,5,2,22),(5,7,2,7),(5,7,2,16),(5,7,2,18),(5,7,2,19),(5,7,2,20),
(5,7,2,21),(5,7,2,22),(5,17,2,3),(5,17,2,4),(5,17,2,5),(5,17,2,6),(5,17,2,7),(5,17,2,17),(5,17,2,18),(5,17,2,19),
(5,17,2,20),(5,17,2,21),(5,17,2,22),(5,19,2,4),(5,19,2,5),(5,19,2,6),(5,19,2,7),(5,19,2,19),(5,19,2,20),(5,19,2,21),
(5,19,2,22),(5,21,2,3),(5,21,2,6),(5,21,2,7),(5,21,2,18),(5,21,2,19),(5,21,2,21),(5,21,2,22),(5,17,4,17),(6,3,1,3),
(6,3,1,8),(6,3,1,9),(6,3,1,10),(6,3,1,11),(6,3,1,16),(6,3,1,24),(6,5,1,3),(6,5,1,8),(6,5,1,9),(6,5,1,10),
(6,5,1,11),(6,5,1,16),(6,5,1,24),(6,7,1,8),(6,7,1,9),(6,7,1,16),(6,7,1,24),(6,9,1,16),(6,9,1,24),(6,11,1,16),
(6,11,1,24),(6,13,1,16),(6,13,1,24),(6,15,1,16),(6,15,1,24),(6,17,1,3),(6,17,1,8),(6,17,1,9),(6,17,1,10),(6,17,1,11),
(6,17,1,24),(6,19,1,8),(6,19,1,9),(6,19,1,24),(6,21,1,3),(6,21,1,8),(6,21,1,9),(6,21,1,10),(6,21,1,11),(6,29,1,3),
(6,29,1,10),(6,3,2,4),(6,3,2,5),(6,3,2,6),(6,3,2,18),(6,5,2,5),(6,5,2,6),(6,5,2,18),(6,7,2,16),(6,7,2,18),
(6,9,2,4),(6,9,2,5),(6,9,2,6),(6,9,2,16),(6,9,2,18),(6,9,2,20),(6,9,2,22),(6,11,2,4),(6,11,2,5),(6,11,2,6),
(6,11,2,16),(6,11,2,18),(6,11,2,20),(6,11,2,22),(6,13,2,6),(6,13,2,16),(6,13,2,18),(6,13,2,20),(6,13,2,22),(6,15,2,16),
(6,15,2,18),(6,15,2,20),(6,17,2,4),(6,17,2,5),(6,17,2,6),(6,17,2,7),(6,17,2,17),(6,17,2,18),(6,17,2,19),(6,17,2,20),
(6,17,2,21),(6,19,2,4),(6,19,2,5),(6,19,2,6),(6,19,2,7),(6,19,2,19),(6,19,2,20),(6,19,2,21),(6,21,2,6),(6,21,2,7),
(6,21,2,18),(6,21,2,19),(6,21,2,21),(6,25,2,4),(6,25,2,5),(6,25,2,6),(6,25,2,7),(6,25,2,18),(6,25,2,19),(6,25,2,20),
(6,25,2,21),(6,25,2,22),(6,29,2,6),(6,29,2,7),(6,29,2,18),(6,29,2,19),(6,3,4,9),(6,3,4,11),(6,3,4,19),(6,3,4,25),
(6,5,4,9),(6,5,4,11),(6,5,4,17),(6,5,4,19),(6,5,4,25),(6,7,4,9),(6,7,4,11),(6,7,4,17),(6,7,4,19),(6,7,4,25),
(6,9,4,9),(6,9,4,11),(6,9,4,19),(6,9,4,25),(6,11,4,11),(6,11,4,19),(6,11,4,25),(6,13,4,11),(6,13,4,17),(6,13,4,19),
(6,13,4,25),(6,15,4,19),(6,15,4,25),(6,17,4,9),(6,17,4,11),(6,17,4,17),(6,17,4,19),(6,17,4,25),(6,19,4,9),(6,19,4,11),
(6,19,4,19),(6,19,4,25),(6,21,4,9),(6,21,4,11),(6,21,4,19),(6,21,4,25),(6,25,4,3),(6,25,4,11),(6,25,4,19),(6,25,4,25),
(6,29,4,3),(6,29,4,11),(6,29,4,19),(6,7,5,7),(6,13,5,7),(6,13,5,21),(6,15,5,21),(6,17,5,7),(6,19,5,19),(6,21,5,7),
(6,21,5,19),(6,21,5,21),(6,25,5,3),(6,25,5,5),(6,25,5,7),(6,25,5,19),(6,25,5,21),(6,29,5,3),(6,29,5,7),(6,29,5,19),
(8,3,1,3),(8,3,1,8),(8,3,1,9),(8,3,1,10),(8,3,1,11),(8,3,1,16),(8,3,1,18),(8,3,1,24),(8,3,1,26),(8,10,1,3),
(8,10,1,9),(8,10,1,10),(8,10,1,11),(8,10,1,16),(8,10,1,18),(8,10,1,24),(8,10,1,26),(8,11,1,11),(8,11,1,16),(8,18,1,3),
(8,18,1,8),(8,18,1,9),(8,18,1,10),(8,18,1,11),(8,18,1,18),(8,18,1,24),(8,18,1,26),(8,19,1,9),(8,19,1,10),(8,26,1,3),
(8,26,1,9),(8,26,1,11),(8,26,1,26),(8,18,2,18),(8,11,4,11),(9,0,0,0),(9,16,1,16),(9,4,2,4),(9,5,2,5),(9,16,2,16),
(9,20,2,20),(9,17,4,17),(9,5,5,5),(9,21,5,21),(9,21,6,21),(9,18,8,18),(10,6,2,6),(10,22,2,22),(10,7,5,7),(10,18,8,18),
(10,3,9,3),(10,3,9,5),(10,3,9,6),(10,3,9,7),(10,3,9,19),(10,3,9,21),(10,3,9,22),(10,6,9,5),(10,6,9,6),(10,6,9,7),
(10,6,9,19),(10,6,9,20),(10,6,9,21),(10,6,9,22),(10,7,9,7),(10,7,9,19),(10,7,9,21),(10,7,9,22),(10,18,9,4),(10,18,9,5),
(10,18,9,6),(10,18,9,7),(10,18,9,18),(10,18,9,19),(10,18,9,20),(10,18,9,21),(10,18,9,22),(10,19,9,5),(10,19,9,6),(10,19,9,7),
(10,19,9,19),(10,19,9,21),(10,19,9,22),(10,22,9,3),(10,22,9,5),(10,22,9,7),(10,22,9,19),(10,22,9,21),(10,22,9,22),(11,3,1,3),
(11,3,1,8),(11,3,1,9),(11,3,1,10),(11,3,1,11),(11,3,1,16),(11,3,1,17),(11,3,1,18),(11,3,1,19),(11,3,1,24),(11,3,1,25),
(11,3,1,26),(11,6,1,3),(11,6,1,8),(11,6,1,9),(11,6,1,10),(11,6,1,11),(11,6,1,16),(11,6,1,17),(11,6,1,18),(11,6,1,19),
(11,6,1,24),(11,6,1,25),(11,6,1,26),(11,7,1,8),(11,7,1,9),(11,7,1,16),(11,7,1,17),(11,7,1,19),(11,7,1,25),(11,10,1,3),
(11,10,1,10),(11,10,1,11),(11,10,1,16),(11,10,1,18),(11,10,1,19),(11,14,1,9),(11,14,1,16),(11,14,1,17),(11,14,1,19),(11,14,1,25),
(11,15,1,16),(11,15,1,17),(11,15,1,18),(11,15,1,19),(11,15,1,24),(11,15,1,25),(11,15,1,26),(11,18,1,8),(11,19,1,8),(11,19,1,9),
(11,22,1,8),(11,22,1,9),(11,22,1,17),(11,22,1,19),(11,22,1,25),(11,30,1,3),(11,30,1,9),(11,30,1,11),(11,30,1,17),(11,30,1,19),
(11,30,1,25),(11,22,2,22),(11,15,6,15),(11,3,8,11),(11,3,8,18),(11,3,8,19),(11,6,8,18),(11,7,8,10),(11,7,8,11),(11,7,8,18),
(11,7,8,19),(11,7,8,26),(11,10,8,3),(11,10,8,10),(11,10,8,11),(11,10,8,18),(11,10,8,19),(11,10,8,26),(11,11,8,18),(11,14,8,3),
(11,14,8,11),(11,14,8,18),(11,14,8,19),(11,14,8,26),(11,15,8,18),(11,15,8,19),(11,15,8,26),(11,18,8,3),(11,18,8,10),(11,18,8,11),
(11,18,8,18),(11,18,8,19),(11,18,8,26),(11,19,8,10),(11,19,8,11),(11,19,8,19),(11,19,8,26),(11,22,8,3),(11,22,8,10),(11,22,8,11),
(11,22,8,19),(11,22,8,26),(11,26,8,11),(11,26,8,19),(11,26,8,26),(11,30,8,3),(11,30,8,11),(11,30,8,19),(11,3,9,3),(11,3,9,16),
(11,6,9,3),(11,6,9,16),(11,7,9,16),(11,10,9,3),(11,10,9,4),(11,10,9,16),(11,10,9,17),(11,10,9,20),(11,11,9,4),(11,11,9,5),
(11,11,9,6),(11,11,9,7),(11,11,9,16),(11,11,9,17),(11,11,9,18),(11,11,9,19),(11,11,9,20),(11,11,9,21),(11,11,9,22),(11,14,9,3),
(11,14,9,5),(11,14,9,7),(11,14,9,16),(11,14,9,17),(11,14,9,18),(11,14,9,19),(11,14,9,20),(11,14,9,21),(11,14,9,22),(11,15,9,16),
(11,15,9,17),(11,15,9,18),(11,15,9,19),(11,15,9,20),(11,15,9,21),(11,15,9,22),(11,18,9,3),(11,22,9,3),(11,22,9,5),(11,22,9,7),
(11,22,9,17),(11,22,9,19),(11,22,9,21),(11,22,9,22),(11,26,9,3),(11,26,9,4),(11,26,9,5),(11,26,9,6),(11,26,9,7),(11,26,9,17),
(11,26,9,19),(11,26,9,20),(11,26,9,21),(11,26,9,22),(11,30,9,3),(11,30,9,5),(11,30,9,7),(11,30,9,17),(11,30,9,19),(11,30,9,21),
(11,11,10,6),(11,11,10,7),(11,11,10,18),(11,11,10,19),(11,11,10,22),(11,14,10,3),(11,14,10,7),(11,14,10,18),(11,14,10,19),(11,14,10,22),
(11,15,10,18),(11,15,10,19),(11,15,10,22),(11,19,10,6),(11,19,10,7),(11,19,10,19),(11,19,10,22),(11,22,10,3),(11,22,10,7),(11,22,10,19),
(11,22,10,22),(11,26,10,3),(11,26,10,6),(11,26,10,7),(11,26,10,19),(11,26,10,22),(11,30,10,3),(11,30,10,7),(11,30,10,19),(12,0,0,0),
(12,8,1,8),(12,9,1,9),(12,16,2,16),(12,9,4,9),(12,17,5,17),(12,9,6,9),(12,25,6,25),(12,10,8,10),(12,16,9,16),(13,10,1,10),
(13,11,1,11),(13,26,1,26),(13,11,4,11),(13,11,6,11),(13,10,8,10),(13,26,8,26),(13,18,9,18),(13,18,10,18),(13,10,11,10),(13,26,11,26),
(13,3,12,3),(13,3,12,8),(13,3,12,9),(13,3,12,10),(13,3,12,11),(13,3,12,16),(13,3,12,17),(13,3,12,18),(13,3,12,19),(13,3,12,24),
(13,3,12,25),(13,3,12,26),(13,10,12,3),(13,10,12,9),(13,10,12,10),(13,10,12,11),(13,10,12,16),(13,10,12,17),(13,10,12,18),(13,10,12,19),
(13,10,12,24),(13,10,12,25),(13,10,12,26),(13,11,12,11),(13,11,12,16),(13,11,12,17),(13,11,12,18),(13,11,12,19),(13,11,12,24),(13,11,12,25),
(13,11,12,26),(13,18,12,3),(13,18,12,8),(13,18,12,9),(13,18,12,10),(13,18,12,11),(13,18,12,17),(13,18,12,18),(13,18,12,19),(13,18,12,24),
(13,18,12,25),(13,18,12,26),(13,19,12,8),(13,19,12,9),(13,19,12,10),(13,19,12,11),(13,19,12,19),(13,19,12,24),(13,19,12,26),(13,26,12,3),
(13,26,12,9),(13,26,12,11),(13,26,12,17),(13,26,12,19),(13,26,12,25),(13,26,12,26),(14,3,2,3),(14,3,2,4),(14,3,2,5),(14,3,2,6),
(14,3,2,17),(14,3,2,20),(14,6,2,3),(14,6,2,5),(14,6,2,6),(14,6,2,17),(14,6,2,20),(14,7,2,17),(14,7,2,20),(14,18,2,3),
(14,18,2,4),(14,18,2,5),(14,18,2,6),(14,18,2,17),(14,18,2,18),(14,18,2,20),(14,18,2,22),(14,19,2,4),(14,19,2,5),(14,19,2,6),
(14,19,2,20),(14,22,2,3),(14,22,2,5),(14,22,2,17),(14,22,2,22),(14,7,5,7),(14,7,6,7),(14,19,6,19),(14,18,8,18),(14,6,9,6),
(14,7,9,7),(14,22,9,22),(14,6,10,6),(14,22,10,22),(14,22,11,22),(14,18,12,18),(15,3,2,3),(15,3,2,4),(15,3,2,5),(15,3,2,6),
(15,3,2,7),(15,3,2,16),(15,3,2,17),(15,3,2,18),(15,3,2,19),(15,3,2,20),(15,3,2,21),(15,3,2,22),(15,6,2,5),(15,6,2,6),
(15,6,2,16),(15,6,2,17),(15,6,2,20),(15,7,2,16),(15,7,2,17),(15,7,2,20),(15,10,2,4),(15,10,2,5),(15,10,2,6),(15,10,2,16),
(15,10,2,17),(15,10,2,20),(15,10,2,21),(15,10,2,22),(15,11,2,4),(15,11,2,5),(15,11,2,6),(15,11,2,16),(15,11,2,17),(15,11,2,20),
(15,11,2,21),(15,11,2,22),(15,14,2,5),(15,14,2,16),(15,14,2,17),(15,14,2,20),(15,14,2,21),(15,14,2,22),(15,15,2,16),(15,15,2,17),
(15,15,2,20),(15,18,2,3),(15,18,2,4),(15,18,2,5),(15,18,2,6),(15,18,2,7),(15,18,2,17),(15,18,2,18),(15,18,2,19),(15,18,2,20),
(15,18,2,21),(15,18,2,22),(15,19,2,4),(15,19,2,5),(15,19,2,6),(15,19,2,20),(15,19,2,21),(15,19,2,22),(15,22,2,5),(15,22,2,17),
(15,26,2,4),(15,26,2,5),(15,26,2,6),(15,26,2,17),(15,26,2,20),(15,26,2,21),(15,26,2,22),(15,30,2,3),(15,30,2,5),(15,30,2,7),
(15,30,2,17),(15,30,2,19),(15,30,2,21),(15,11,4,11),(15,7,5,7),(15,15,6,15),(15,10,8,10),(15,18,8,18),(15,26,8,26),(15,6,10,6),
(15,22,10,22),(15,14,11,14),(15,15,11,15),(15,22,11,22),(15,30,11,30),(15,3,12,8),(15,6,12,3),(15,6,12,8),(15,6,12,9),(15,6,12,16),
(15,6,12,17),(15,6,12,24),(15,6,12,25),(15,7,12,8),(15,7,12,9),(15,7,12,16),(15,7,12,24),(15,10,12,24),(15,11,12,24),(15,14,12,9),
(15,14,12,16),(15,14,12,24),(15,15,12,16),(15,15,12,17),(15,15,12,18),(15,15,12,19),(15,15,12,24),(15,15,12,25),(15,15,12,26),(15,18,12,3),
(15,18,12,8),(15,18,12,9),(15,19,12,8),(15,19,12,9),(15,19,12,24),(15,22,12,3),(15,22,12,8),(15,22,12,9),(15,22,12,24),(15,26,12,3),
(15,26,12,9),(15,30,12,3),(15,30,12,9),(15,3,13,11),(15,3,13,19),(15,3,13,26),(15,6,13,19),(15,6,13,26),(15,7,13,10),(15,7,13,11),
(15,7,13,18),(15,7,13,19),(15,7,13,26),(15,10,13,10),(15,10,13,19),(15,10,13,26),(15,11,13,11),(15,11,13,19),(15,11,13,26),(15,14,13,11),
(15,14,13,19),(15,14,13,26),(15,15,13,19),(15,15,13,26),(15,18,13,11),(15,18,13,19),(15,18,13,26),(15,19,13,11),(15,19,13,19),(15,19,13,26),
(15,22,13,3),(15,22,13,10),(15,22,13,11),(15,22,13,19),(15,22,13,26),(15,26,13,3),(15,26,13,11),(15,26,13,19),(15,26,13,26),(15,30,13,11),
(15,30,13,19),(15,7,14,7),(15,14,14,3),(15,14,14,7),(15,14,14,18),(15,14,14,19),(15,14,14,22),(15,19,14,19),(15,22,14,7),(15,22,14,22),
(15,30,14,3),(15,30,14,7),(15,30,14,19),(16,9,1,9),(16,25,1,25),(16,9,4,9),(16,25,4,25),(16,17,5,17),(16,9,6,9),(16,25,6,25),
(16,3,12,3),(16,3,12,8),(16,3,12,9),(16,3,12,10),(16,3,12,16),(16,3,12,24),(16,9,12,3),(16,9,12,9),(16,9,12,10),(16,9,12,16),
(16,9,12,24),(16,9,12,25),(16,11,12,16),(16,11,12,24),(16,17,12,3),(16,17,12,8),(16,17,12,9),(16,17,12,10),(16,17,12,24),(16,19,12,8),
(16,19,12,9),(16,19,12,10),(16,19,12,24),(16,25,12,3),(16,25,12,10),(16,25,12,25),(16,11,13,11),(17,3,1,3),(17,19,1,19),(17,3,2,3),
(17,19,2,19),(17,19,4,19),(17,3,5,3),(17,19,5,19),(17,19,6,19),(17,3,8,3),(17,19,8,19),(17,3,9,3),(17,3,10,3),(17,19,11,19),
(17,3,12,3),(17,3,14,3),(17,19,14,19),(17,3,15,3),(17,19,15,19),(17,19,16,19),(19,17,1,17),(19,5,2,5),(19,17,2,17),(19,21,2,21),
(19,17,4,17),(19,5,5,5),(19,21,5,21),(19,17,6,17),(19,21,6,21),(19,3,9,3),(19,3,9,4),(19,3,9,5),(19,3,9,6),(19,3,9,7),
(19,3,9,16),(19,3,9,17),(19,3,9,18),(19,3,9,19),(19,3,9,20),(19,3,9,22),(19,5,9,3),(19,5,9,5),(19,5,9,6),(19,5,9,16),
(19,5,9,18),(19,5,9,20),(19,7,9,16),(19,7,9,18),(19,7,9,20),(19,7,9,21),(19,7,9,22),(19,17,9,3),(19,17,9,4),(19,17,9,5),
(19,17,9,6),(19,17,9,17),(19,17,9,18),(19,17,9,20),(19,17,9,21),(19,19,9,4),(19,19,9,5),(19,19,9,6),(19,19,9,20),(19,21,9,3),
(19,21,9,6),(19,21,9,18),(19,7,10,7),(19,17,12,17),(19,7,14,7),(19,17,16,17),(19,19,17,19),(20,5,2,5),(20,25,4,25),(20,21,5,21),
(20,29,6,29),(20,3,9,4),(20,3,9,5),(20,3,9,16),(20,5,9,5),(20,5,9,16),(20,5,9,18),(20,7,9,16),(20,7,9,18),(20,9,9,4),
(20,9,9,5),(20,9,9,16),(20,9,9,18),(20,9,9,20),(20,11,9,4),(20,11,9,5),(20,11,9,16),(20,11,9,18),(20,11,9,20),(20,13,9,3),
(20,13,9,6),(20,13,9,16),(20,13,9,18),(20,13,9,20),(20,15,9,16),(20,15,9,17),(20,15,9,18),(20,15,9,19),(20,15,9,20),(20,15,9,21),
(20,15,9,22),(20,17,9,3),(20,17,9,4),(20,17,9,5),(20,17,9,6),(20,19,9,4),(20,19,9,5),(20,19,9,6),(20,21,9,3),(20,21,9,6),
(20,21,9,7),(20,21,9,18),(20,25,9,3),(20,25,9,4),(20,25,9,5),(20,25,9,6),(20,25,9,18),(20,25,9,20),(20,29,9,3),(20,29,9,6),
(20,29,9,7),(20,29,9,18),(20,29,9,19),(20,29,9,22),(20,7,10,7),(20,15,11,15),(20,3,12,8),(20,3,12,9),(20,3,12,16),(20,3,12,18),
(20,5,12,8),(20,5,12,9),(20,5,12,10),(20,5,12,16),(20,5,12,18),(20,5,12,24),(20,7,12,8),(20,7,12,9),(20,7,12,10),(20,7,12,16),
(20,7,12,18),(20,7,12,24),(20,9,12,9),(20,9,12,16),(20,9,12,18),(20,11,12,16),(20,11,12,18),(20,13,12,10),(20,13,12,16),(20,13,12,18),
(20,13,12,24),(20,15,12,16),(20,15,12,17),(20,15,12,18),(20,15,12,24),(20,15,12,25),(20,17,12,3),(20,17,12,8),(20,17,12,9),(20,17,12,18),
(20,19,12,8),(20,19,12,9),(20,19,12,10),(20,19,12,11),(20,21,12,3),(20,21,12,8),(20,21,12,9),(20,21,12,10),(20,21,12,18),(20,21,12,24),
(20,25,12,3),(20,25,12,18),(20,29,12,3),(20,29,12,10),(20,29,12,11),(20,29,12,18),(20,29,12,19),(20,29,12,26),(20,11,13,11),(20,19,13,19),
(20,7,14,7),(20,15,15,15),(20,13,16,3),(20,13,16,11),(20,13,16,17),(20,13,16,19),(20,13,16,25),(20,21,16,19),(20,21,16,25),(20,25,16,3),
(20,25,16,11),(20,25,16,19),(20,25,16,25),(20,29,16,3),(20,29,16,11),(20,29,16,19),(20,19,17,19),(20,3,19,7),(20,3,19,17),(20,3,19,19),
(20,5,19,7),(20,7,19,7),(20,9,19,7),(20,9,19,17),(20,9,19,19),(20,11,19,7),(20,11,19,17),(20,11,19,19),(20,13,19,3),(20,13,19,7),
(20,13,19,17),(20,13,19,19),(20,13,19,21),(20,17,19,7),(20,17,19,17),(20,17,19,19),(20,19,19,7),(20,19,19,19),(20,21,19,3),(20,21,19,7),
(20,21,19,19),(20,21,19,21),(20,25,19,7),(20,25,19,19),(20,25,19,21),(20,29,19,3),(20,29,19,7),(20,29,19,19),(22,31,6,31),(22,31,11,31),
(22,31,15,31),(22,31,20,31)
]
def keys : List Nat := [
257,7,19,21,15,13,3,1,4,30,
5,11,24,16,12,34,28,9,258,774,
775,94,221,179,499,334,500,222,501,776,
335,180,502,259,181,223,122,224,182,260,
143,225,144,261,183,777,336,778,779,503,
337,504,505,262,263,506,338,780,507,339,
508,340,781,509,782,510,341,783,784,785,
786,787,788,511,512,342,513,514,789,790,
791,515,792,793,516,226,517,518,794,795,
796,264,519,797,798,799,800,801,520,802,
803,521,522,265,523,524,804,805,806,525,
526,807,527,528,529,808,809,530,810,811,
531,532,533,812,813,534,814,535,815,343,
816,817,818,344,819,820,345,821,822,823,
346,824,347,825,348,826,349,827,350,828,
351,829,352,830,831,536,832,833,834,835,
266,537,836,837,353,838,839,840,841,842,
538,843,844,845,846,847,848,849,850,539,
851,540,354,541,852,853,542,854,355,356,
543,855,856,357,358,544,857,858,359,545,
546,547,548,859,860,861,862,863,864,865,
549,550,551,866,867,868,869,870,871,872,
873,874,360,552,267,875,553,876,554,877,
878,555,879,880,881,361,882,883,362,363,
884,556,885,364,268,886,557,887,269,888,
558,559,889,560,890,365,561,562,891,366,
892,367,368,893,894,895,563,270,896,897,
271,369,898,899,370,900,272,901,123,902,
564,565,903,904,566,905,906,907,567,908,
568,909,569,371,372,570,373,184,227,910,
911,571,912,913,914,915,916,917,918,572,
919,920,921,922,923,924,374,925,573,574,
575,576,577,578,579,926,580,927,928,581,
929,273,124,274,930,25,22,931,375,376,
932,377,378,933,95,66,934,935,35,936,
582,937,583,938,939,940,584,67,585,941,
76,942,586,587,943,944,945,946,947,948,
949,950,951,952,953,588,954,955,956,957,
958,959,960,961,962,963,964,589,965,966,
967,968,969,970,971,972,973,974,975,976,
977,978,979,980,981,982,983,984,985,986,
987,988,989,990,590,991,992,993,994,995,
996,997,998,999,379,591,380,1000,381,125,
96,145,146,97,112,1001,592,593,1002,58,
77,78,79,80,228,113,229,114,185,186,
126,127,1003,1004,1005,1006,1007,1008,594,1009,
1010,1011,1012,1013,1014,1015,1016,1017,382,383,
595,384,596,385,386,1018,1019,1020,597,1021,
1022,1023,1024,1025,1026,1027,46,47,36,48,
50,598,387,388,275,187,230,1028,389,1029,
390,391,1030,1031,392,1032,1033,1034,1035,1036,
1037,276,1038,1039,1040,1041,1042,1043,599,393,
394,231,277,600,395,278,396,397,232,233,
601,279,280,398,399,1044,98,99,100,101,
102,103,104,1045,281,282,400,401,402,602,
283,603,604,284,403,404,605,606,607,1046,
1047,1048,1049,1050,285,286,405,287,288,406,
234,289,1051,1052,1053,1054,51,52,53,54,
608,609,610,611,612,290,291,292,1055,26,
613,147,235,1056,1057,1058,1059,23,1060,614,
128,148,1061,407,105,293,236,1062,294,615,
149,237,1063,1064,295,1065,1066,1067,616,1068,
1069,617,408,1070,1071,296,618,1072,1073,409,
619,1074,1075,297,620,1076,1077,621,622,1078,
410,129,130,1079,1080,623,1081,1082,624,625,
1083,150,1084,1085,1086,1087,626,1088,188,151,
189,190,191,192,193,1089,1090,411,627,628,
298,1091,629,412,1092,413,299,300,1093,1094,
630,631,1095,1096,301,1097,1098,414,632,302,
1099,633,1100,1101,238,1102,1103,152,1104,1105,
634,115,1106,153,1107,1108,1109,1110,1111,1112,
635,1113,1114,1115,1116,1117,1118,1119,1120,1121,
1122,1123,1124,636,1125,1126,1127,1128,637,638,
1129,1130,1131,1132,1133,1134,415,639,1135,1136,
1137,1138,239,640,416,1139,1140,303,641,417,
1141,1142,1143,1144,1145,1146,1147,1148,1149,1150,
1151,304,1152,642,643,1153,1154,1155,1156,1157,
1158,1159,644,1160,1161,1162,194,154,195,131,
196,197,1163,1164,305,1165,1166,1167,645,1168,
1169,1170,1171,106,646,647,116,306,1172,1173,
1174,1175,132,648,1176,1177,649,1178,650,1179,
651,652,1180,1181,1182,653,1183,1184,654,155,
655,133,418,1185,656,134,419,1186,657,658,
1187,1188,1189,659,156,1190,157,1191,660,1192,
661,158,1193,1194,135,1195,662,136,1196,1197,
137,1198,138,1199,663,159,1200,664,160,1201,
1202,665,420,161,1203,1204,666,107,1205,667,
1206,1207,1208,1209,1210,668,669,1211,421,670,
671,672,422,423,198,162,673,674,199,1212,
424,307,1213,425,675,1214,200,1215,426,308,
1216,427,676,1217,428,240,1218,429,430,309,
1219,677,1220,1221,117,201,1222,678,241,431,
1223,310,202,1224,1225,679,680,1226,432,433,
311,434,1227,1228,1229,435,436,437,1230,242,
1231,203,438,312,1232,243,681,682,1233,313,
683,439,684,440,1234,685,244,686,687,1235,
441,688,1236,442,1237,1238,1239,55,59,1240,
81,1241,60,82,443,1242,1243,689,1244,1245,
1246,1247,108,314,83,1248,1249,444,690,37,
163,1250,445,1251,446,1252,447,1253,164,691,
315,1254,692,165,693,316,1255,694,1256,695,
317,1257,696,697,698,699,700,701,702,703,
1258,166,704,1259,167,705,1260,1261,1262,1263,
1264,1265,204,448,706,1266,707,61,38,68,
56,69,70,1267,168,245,449,450,1268,169,
451,1269,205,708,452,170,453,1270,206,709,
454,455,456,1271,457,1272,1273,207,710,458,
139,171,118,711,172,1274,208,318,1275,173,
319,1276,1277,1278,174,320,1279,712,459,1280,
1281,71,84,85,62,86,87,460,1282,1283,
246,1284,713,1285,1286,461,1287,1288,1289,714,
1290,247,72,73,74,715,1291,1292,1293,1294,
1295,716,1296,1297,717,1298,1299,1300,1301,718,
1302,719,1303,1304,1305,1306,1307,1308,720,1309,
721,722,1310,1311,462,321,322,1312,1313,1314,
1315
]
def words : List Nat := [
0x10aee3c24b8d08601c000740c81882a0520d01d904ad2a4570080800a8202690dc020200200810a417008080060207a8fdc0202000e080d83c00880000606015d08022000012180160c0088000010604d8280220000021807,0x17ccfa1f74696ef48c0eaef046b9d2a2c9308b3cc2ad130cb5cc3ad9226b7c732e11cec040f0004c6ba17b2fe432b500307373419dcc85972e15dcb04972a10c038000e8190310540a41a03b2175a601839b930cee482cb90,0x10a41a11381c00c1cd210674821652005747e1251e2260048656a2175a6825692ff0d2ff807bf70d4f8444bdf110f6443bd710cbdc92a370d01dc3f8630301a552a2954cba4d784300f004080000e8191318540a4f21e73d0,0x12684908a3486ccda0943760ae739698777360003a0640c41502906842e1d9690777280003a0640c4150290684123416a2ff174bdd2a8004c6ba10cad500c1ddce87348419d2085948015d1f84947810c038000e819031054,0x142e1d9048d0432b551381c6ef48d749af452a9894cc60d2a943181808601c00074268190922630a8450293486ccda1e43ce7a0f99f43ee8d34900a119614425838002684908a1280ce50849b580144600a357846424a6800,0x10b2c208c0140ce50839d2544e0710b87608601c00074268190920620a8450293486ccda0241084101d8341285ac05094b0d2325400013424845084073a4a0508c9502122cc390060ce5082b9ce0ee4402cba0092e7d1b002,0x10ea7dc349f623005031818000190922630a8450293486ccda1e43ce7a0f99f43ee2684a0845270186b5c11a9700685bd99d6f4665bc9916ec635ba1c101a000de1b4348650c4129a4c1a11b0026ec73914b9e0ac0190c911,0x1a4c6d5c21896e4000de1a43284a4e78060ee4083a9f50e62cc3494e0b27cc2b94d092370845270ce5083181808601c0006424898c2a1140a4d21b3368790f39e83e67d0fb89a1281a331624021090b5a34d244123403b9f8,0x15424546285534a6f41230908cc5c29b190a8c9c1eb290aacdc2b065364494789a536ac9435b2302c988002650a09241e24f04a94421a4b06c9341d26706e9a42226b0769b428a6f08a70406b0300a90c00800a7b3960a86c,0x18aa22e2a0898a620c09800148289e48f70186d43d1ad2e26a4871a12dc674b69992d86448618d2d6624b49341a24a4e7bef10afa4423e7134f4441bcf0e6f2542b6912ad9c4034912814c0cb12008cd65fb33266c5463995,
0x102c988002650a09241e24f04a94421a4b06c9341d26706e9a42226b0769b428a6f08acd43a4340170543640908f064244290930942930300a90c00800a7b395e79d00242be2e8ad8b82ae2d8a98b429e2c8918ae23e2b08d,0x107893c12a5108692c1b24d07499c1ba690889ac1da6d0a29bc22b350e90d005c150d902423c190910a424c250a4c0c02a430020029ece57a27440233392ac5498b130e6c24233170a6c642a32707aca42ab370acc9435b23,0x100a90c00800a7b395f49d20242be3f0ad8fa2ae3e0a98f629e3d0918f023e3b88d8ec22e3a8898e820c09800148289f3857008cce4c31550ec4c41b0908cc5c29b190a8c9c1eb290aacdc2b3250d6c8c0b26200099428249,0x17de74c02333940c54d0b13108c24233170a6c642a32707aca42ab370acc9435b2302c988002650a09241e24f04a94421a4b06c9341d26706e9a42226b0769b428a6f08acd43a4340170543640908f0642442909309429303,0x1344c4c42b0908cc5c29b190a8c9c1eb290aacdc2b3250d6c8c0b2620009942824907893c12a5108692c1b24d07499c1ba690889ac1da6d0a29bc22b350e90d005c150d902423c190910a424c250a4c0c02a430020029ece5,0x10a6c642a32707aca42ab370acc9435b2302c988002650a09241e24f04a94421a4b06c9341d26706e9a42226b0769b428a6f08acd43a4340170543640908f064244290930942930300a90c00800a7b395a49d4008cce50b15,0x10aacdc2b3250d6c8c0b2620009942824907893c12a5108692c1b24d07499c1ba690889ac1da6d0a29bc22b350e90d005c150d902423c190910a424c250a4c0c02a430020029ece56ce754023334cec5476313128c2423317,0x102c988002650a09241e24f04a94421a4b06c9341d26706e9a42226b0769b428a6f08acd43a4340170543640908f064244290930942930300a90c00800a7b395b49d6008ccd37b15102c4c4030908cc5c29b190a8c9c1eb29,0x108a294da3e93a4fbce9b493a8d9ceab693ad0040830103cc0c029c101a90c00800a7b394941140a74a00537712cd5ccb800690d99b435862a3e0023334e2c561db1312ac24233170a6c642a32707aca42ab370acc9435b23,0x130ab44c32d730eb6489adf1ccb8473b2302c4d4509b518ccd43a4340170543640908f06424429093094293c91eef3ce83d13a2f9c2b8a32ec988002650a09241e24f04a94421a4b06c9341d26706e9a42226b0769b428a6f,
0x1330cc8023151f0f84981a0018f66453591266751819945e65516918028c4c0caef072ba5282e749e6b4b01a9212644ad18d2b0624ab1091646f41230908cc5c29b190a8c9c1eb290aacdc2b1251e2694dab250d6b24c22cf,0x10a09241e24f04a94421a4b06c9341d26706e9a42226b0769b428a6f08a90c00800a7b39494114a52b550c0025d2fa51ba4445290d13a3e42e8ed04a3a00098c2aad70d2ff807afe03afdc352f724add8053df514f5d44357,0x108b0040830103cc0c0284300e90c00800a7b3948ad2a1a214e94065364494789351430d005c150d902423c190910a424c250a4f247bbcf3a0f44e8be70ae28cbb0a5368fa4e93ef3a6d24ea3673aada4eb0555ae98800265,0x102c1d4d33350e90d005c150d902423c190910a424c250a4f247bbcf3a0f44e8be70ae28cbb0a5368fa4e93ef3a6d24ea3673aada4eb0555ae988002650a09241e24f04a94421a4b06c9341d26706e9a42226b0769b428a6f,0x14d8d5ccc332008c4c0caef072ba5282e749e148033151d41dc5b07311e1a47006711c1646f8570f21245a30908cc5c29b190a8c9c1eb290aacdc2b065364c9435863030b24c22cf30ab44c32d730eb6489adf1ccb8473b23,0x179618de485979015de384978810c038000c8150290720ec1d164d2b39e695bf19545c000de12911673ccaa2e2514a48ad2a34a6d4de8240014f6729430d2ff807afe03afdc352f724add8053e1518f7d453d9932f5d44359,0x1092f84218070001902a0520e41d83a2d73ae009048d0452fc113a51432fbd0bbee0d2f7c31a4d0001902a05246c1d168d2d00c1a5ec0677ae18dea8597a815de98497a010c038000c8150290720ec1d167d2c00c1a5e6067,0x112018c3e04300e000941140c8150290720ec8d83a1345c27640a1252a2424a68002504509a1180aeb60012170ec8a4bfa274a4864bf2092fa1a5f386349c000320540a48d83a2df3b001834be60cef9431be40b2f8c2bbe2,0x17a2275ec8877c2225f389e7d227df78a07ae219ef888802040002186eebbe97002452ff513bfc4329510bbfb412fe8002365ce7680a12520a4246e04800c15d6c119222164baa1800485c3b2091a08a4c0a273001a448867,0x14a4b65fc2d77eab4528acf7dab25f5b0103c001742f65ccbf9772275b21c9c701751c00dd389754e0891300275e261578355520d1488335120c91482f42e0b90482d46e1a1c4a9d722a79d4a9f7fc03dfb86a79226de789c,
0x1000b641f002452fd90cbf442efcd04bf20008d9132d75bb4b43abe00caf782abdd0a6f70002365a2b72960757b41cdec8657ac155e90537a20003b2cf5b74ac3abce0e6f3432bca0aaf1829bc50001d964ada03ab84c02df,0x100a20c09c01020001bb988318640d21a8358c498b08e1154228a518a494a29a3a7a5ee9d4400349000157c1955306153c1752305947c154df04936c114d704134c0f4cf03932c0d4c644d28c0c49f02d26c0a49702521801,0x1024c9e290af8902ac960a788ec245db1512cc645e32517aca45f33517ecdc600891822344c891184294410a91862b4623fe01efdc353c9136f3c4e3d113af6443be1112f9c4f3e913efbc503d710cf7c441c101b50404b03,0x12c62246088d132244610a51042a4618ad18820c098007fe238450ae33276c061bd0486d46353c0110d005d2d3954856351d393444e2d0d3870a55242535906551c1526702551332008c8c491a12cc674b29992c6654b08a2,0x132a774090ab44229d100a32cc2246088d132244610a51042a4618ad18820c098007fe238450ae342b78090ab6b029d0f8a32ca2246088d132244610a51042a4618ad18820c098007fe238450ae33a770090ab6ac29d0f0a3,0x10eb47562d1158943561d0914545451d1914949452d2914d4d465d4101200125b273bc02e14aa4832a8e04aa20010d20a424666b7c090ab6a629d0e0a32c22246088d132244610a51042a4618ad18820c098007fe238450ae,0x15413300dc240173b5684d159f0d683c29a0c5b558cc91e53941b4e937400125c08829060a41502d14b4ef8121568a453a28112304468991223085288215230c568c410604c003ff11c228570a236ab800453d07b4b563d21,0x12e86f0061b55c14844551d19d44466d0d199064d5415353024d40a3125424515151474645252514b4a453535196664ed99d3b86856f1953ba22c0ad41012704068007fe620c61903486a0d608e4962b9919e001c53667165,0x1178c945eb2917ccd45fb37180e254eb9153cea54fbfe01efdc353c9136f3c4e3d113af6443be1112f9c4f3e913efbc503d710cf7c441c101b50404b0300a90c00c01020001bba265bf4c00453d0494b4ef9691c45445b949,0x12126950b9912b4634ac1892aca3801a16004148ec2af23eaa48f2a7328a448ea892389bcc626d3169ac8aa6931499d2ba6522898c73251312934c42494ac8a4bfa192fc824be8752f8194bd8552f48dc34309176c544b319,
0x15bf4b4e552158d474e4d1138b434e1c2535905499b32008c8cf03273bc654ee9a15bc674ee1993b62be263ae02ee9e97d351974a45352514b464525151474245108b02a9280038f0e493c2108f082c5e113130326b4b01a9,0x13c27649a90c22a42c2ab380a65683b87f46e1a03285f0e61803a86f000ddd709283225100305966c15d9a85566814cac04966618c3e0650be19c480691221cc300750de10c038000ecb84c68f90186f4121b518d4f004434,0x168818c3e0650be19c480691221cc300750de10c038000ecb84d68fa3b24d48711521a1550c0532121dc3fa370d01942f8730c01d4378006eeb84941a93c677057b5911e590003ff114674f11db15ed5c47962000ffc45199,0x11201a4488730c01d43784300e0003b2e134a3f0ee8af6a823d0d8007fe228ca9e400c16598857660155978532ac125970630f81942f8671201a4488730c01d43784300e0003b2e13123ec0305968e15da305568a14cb0049,0x135a3e8c48fb34a3f03b87f332784ce9e232a791ff00f7ee1a9e489b79e271e889d7b221df08897ce279f489f7de281eb8867be220e080d802040003775c222a9e94500c165a08576801559f85342e1259f0630f81942f867,0x1a1b3d2a080900148284514a3149294534a78c5d708c582802c8a01484aa8092a162c803a1a8c62da8e4b49732a25c8a6a38292e309a87a23243c84b83368030d49e33225109488b8521260c84881211cde8243421f8c68f9,0x1a66011999c56262a5848bb62a2598c8bc64a2f5948be66a2fd9b8c06060140037764cc5991511a64011999c36262a1848bb62a2598c8bc64a2f5948be66a2fd9b8c06060140037764cc599150da6202296cfea3b3e288cf5,0x125222d1b8680ca17c398600ea1bcd087e31a3e4d68fa3123ecd28fc0ee1fccc9e133a788ca9e47fc03dfb86a79226de789c7a2275ec8877c2225f389e7d227df78a07ae219ef88838203600810000ddd7088a0a41508a1bc,0x117aca45f33517ecdc600630f81942f8671201a4488730c01d437a29302c9cef3175c34f4a288b02b4d465d2914d49452d1914945451d091454845384300ec0c028006ee89970a4b6454769a07a3680309a1d935278cc8944,0x11474245152114ec0c02d41012001bba265c292d9153500c15da48496906f2998592ea860012170ec8246811518a154d285303305005b120090d4e6429a0b0968241959102681b333921dc3fa370d0c245db1512cc645e325,
0x16ee89970a4ba6e77cb48e22a22dca497400092e044148314b4ded36008ccce531315b4b00451da694469950da62c245db1512cc645e32517aca45f33517ecdc603273bcc5d70d3d28a22c0ad351974a45352514b46452515,0x13c8674f11993c34d465d2914d49452d1914945451d0914422c0abfe01efdc353c9136f3c4e3d113af6443be1112f9c4f3e913efbc503d710cf7c441a10fd4845398d1f26b47d1891f66947e0770fe70406d4101300408000,0x10013b5684e9a3934567cc9a369467724f9da92676243002001312644cc9a13526c4dc92a969e55c02bdb688f2146d0061a93c6644a21291166f69b52c0114746751119b43466419355054d4c0935028c49322a6b4f4a2995,0x15954a00446804349674c4954f424e0d0d19944466d1538f464e451d19d50404800a414b29e323a689269c808a52b0292abfa12706868cca223368a9c7a327228e8cea8202400520a594f191d3449b4e00dce507533479a4c,0x1a754d560800a414b29e32349f4f29cd359e00029052ca78c8d24d3b006a452528f490a25232a732aaa474aaf24000170a5128c02294ceba4b3aa849c1a1a332888cda2a71e8c9c8a3a33aa08090014829653c6474d127d3a,0x1a6a6fe94ac0a4aafe8cab4a2aaca86ce2a1338674cd99ca0ea668f3992aa147a47512916a0809000a99542aea414b29e24da7d4e29a9bf49800127d3c4934ee969e5486004002624c89993426a4d89ba9024a4a14f191d3d,0x1002001312644cc9a13526c4dc9292824c9a02ba6fce80371a010ced9b73966b4cd55932667c4954e002682493cc00127ab649339d21801000989322664d09a93626e4949412651d5c4b3a8e0089d806e88cf29a337948003,0x1000ddd772e8a7eb469a008a5346692d16a32b328aacba2343a86d0da1342a680aea3ab8926d3ea5a796a0809000989322664d09a93626e54caa1575204949429e1470373b66e4e99b53966bccd55b32554a4e000924f3243,0x14ca3a1318e73421f97001d5bf4c16badd44eb657b925592b69739da5fe1a5ff00f7ee1a9e489b79e271e889d7b221df08897ce279f489f7de281eb8867be22167adb0ee1fd68adc46e1a0e080d4860056c83e60207a00810,0x1338030a6978322510da967352890cca1d32a868b4a0e2ca824a49ff4980009488b114515278254920f0de824a7851d289464974dcd28fc3123ecd68fa31a3e6908a755e481548e954e6553798e4da635359174d245933a58,
0x17124d841813486004002ef8926a6a0d405d2b8d1b868000ddc08d2e43208d7753f000ddd74540044a9801a26004a2664a0999112010c6935eabe0eaa9838a460da8f8348a600a1980085dff80046cba57180e2da8d4a8b87,0x1116055250004d612d2686249e1094700354e0894883355e0d5448325520d1318180c4070298390aa1303484e0ca1343a84f492185288634ca191348654ce179130024120b51b83142e0b90c8234520bd368664de19c448f0,0x14a218d328644d21953385e44c0090482d46e0c50b82e43208d1482f4da1993786710604d21801000bbc441a5a844a9c8017148049d4c4e15ad9055b63152d8848b6111a8945787d75e2605387b74e25c5185d11e105c7872,0x1000bbe249b5a8604856b60156d7c54b5e14ad7048b5b11a88c5787d14e1ec5185d11e104458154940013584b49a1892784251c00d538225220cd578355120c9548344c60603101c0a60e42a84c0d21383284d0ea13d24861,0x149a1892784251c00d538225220cd578355120c9548344c60603101c0a60e42a84c0d21383284d0ea13d248614a218d328644d21953385e44c0090482d46e0c50b82e43208d1482f4da199378671123c0a493510604d21801,0x14520bd368664de19ca4935353504d2d421123c0dad4310604ce080d486004002ef8926f1723232c8038520122da8e4b49732a25c8a6a3815adb055a29152dac48b6a11a89c5787d14e1ec5185d11e104458154940013584b,0x1332574ce95e34257c47841116055250004d612d2686249e1094700354e0894883355e0d5448325520d1318180c4070298390aa1303484e0ca1343a84f492185288634ca191348654ce179130024120b51b83142e0b90c823,0x12a22dcb48e2378b9121801000bbe2488da880485590711a384a600e2ca85852b13248050b6a372d2e2ca8a3626a5c456b69152da048b663580309488b15e1f45387b146174848dd22a2d48c94f31255cc695932256cca95c,0x14940013584b49a1892784251c00d538225220cd578355120c9548344c60603101c0a60e42a84c0d21383284d0ea13d248614a218d328644d21953385e44c0090482d46e0c50b82e43208d1482f4da199378672924d5c4936,0x151c00d5382244c0090482d46e0c50b82e43208d1482f5220cd578355120c9548347124d9e4cca802040002ef892296a281b9a24e6768ca72005cb600e99a6cdd499d2ca420a68e175e261d389771e1ca648f29ca0da749ba,
0x171e1c94700354e089130024120b51b83142e0b90c8234520bd4883355e0d5448325520d0002ef7102ad72a9c7d003dd40177fe209fba837c2a01efa7f7b29f9eba7d7a29edc892a75e261f7c9274e25df3c8d71e1c9e7a84,0x1066abc1aa89064aa41a2630301880e0530721542606909c1942687509e92430a510c6994322690ca99c2f22600482416a3706285c172190468a417a6d0cc9bc3388302690c008005df124460177524b5c892b75e261d3897,0x12a2c84a6a06292c5c0016815a5200716d42a5950694d40c2b0090ab5ca296a288da885a47115116e2a5b80916dc6f17238926c5249a8891e02bc3e8a70f628c2e88f08222c0aa4a0009ac25a4d0c493c2128e006a9c11291,0x106898c0c06203814c1c8550981a42706509a1d427a490c294431a650c89a432a670bc8980120905a8dc18a1705c86411a2905e9b43326f0ce2a4d70ad2905a464c680431244608302690c008005de534f380e2da854b2a0d,0x106285c172190468a417a6d0cc9bc33ba93631a010c4911890c008005df3b046d460242ac838a56322450288d1c2225018af0fa29c3d8a30ba23c2088b02a9280026b0969343124f084a3801aa7044a4419aaf06aa24192a9,0x1366e24cd3af130e9c4bb8f0e5324794e506d3a4dd24a0009ac25a4d0c493c2128e006a9c11291066abc1aa89064aa41a2630301880e0530721542606909c1942687509e92430a510c6994322690ca99c2f22600482416a37,0x1000bbca814811351d72b89252001778ab5ce05dc892a7129cdd789874e25dc787251c00d5382244c0090482d46e0c50b82e43208d1482f5220cd578355120c9548347526c634021892230002ef14ab989ccd0036e400bccd,0x105e9b43326f0ce2a4d70ad2905a464c680431244614d3ce295730ab5ce20c09a43002001779502915246516c01d3b2a31652105a464c680431244614d3ce00177950290236a400e2da848b2a082d232634021892230a69e7,0x10fa29c3d8a30ba23c2088b02a9280026b0969343124f084a3801aa7044a4419aaf06aa24192a906898c0c06203814c1c8550981a42706509a1d427a490c294431a650c89a432a670bc8980120905a8dc18a1705c86411a29,0x10ca1343a84f492185288634ca191348654ce179130024120b51b83142e0b90c8234520bd368664de19c549ae15a520b48c98d00862488c14ab9855ae710604d21801000bbca4d4a01c5b50a1654162400908da90226a38af,
0x14120b43a84f0d21383284d0aa13029839382034002ef09404848a0111a554449fe15e1f45387b14617447841116055250004d612d2686249e1094700354e0894883355e0d5448325520d1318180c4070298390aa1303484e,0x175f129d3c4471f109c4c402da848b2a0829a80ca49fe0002246900c37a2dcda97235a8d8d2b892a1524a4d4a35331e34021892230d095f33a578cc95d32a570c895b31a564c49570c40711300246e0c51482f43208d0b82e,0x155699cdb26555498c9c24f55292c7924d744946282493cd3449ca6d2f25b0071511dae400bba933ae9d3ab8f4e8e24cd3af4f0534709492aa5948416941e90c0080011b326a58ed72005ca800e7526c4b48c98d0086248f0,0x1042c2002469594c667e3179f6c549f313158c8d45b25936c9e4e32993accd4633593ccde4fb0300a001f0d295d00229ad1da5346a92d18a3b4568cd12a2b44284d0ca820240050ca214b29053c9d25240026f9a29acdba69,0x19c1334d9bff132fde42bef904fa63fbdf8e2f66363d78ccf3e2f3af4f0ea4ceba74eae3d3a3893346d5139a944a695119996aa655a918d69a625a516941e5948414d1c2524aad4101270406c01020001e43e611a34cd8448,0x13774d0045295d14968bd1d59b46688d15a1f42685c250a449478ce40373a4a4cc9a974f4121294684651990970a6f0065211eb4b558ced1946b51b9a17106751abe001e5b007511a053449cbd196a646269511dae400bd0d,0x1254e3e21b894e70040800014a0686988c024f9c2bbc91ee20c098891a42446a0001582285708e1442a8540a61481600716d4285a5939654165458e94d40a5250080012235062c140164500a4351ed0a684c1959302684135,0x16ce695ae9a14406750f99943c6550e1916a2635a79896985b5959656485458f94d6345258a9c101a00053826538fa007ba802effc413f7506fbe41be78f2f85403df4fef653f3d74faf453dbcf8c2f262c3af896e9e23391,0x155092c7926b2ee9b4bc96c01c5a50894d20e5250116541854503a6f4f2eb80bba925ae9c9638f338e2494b9125600055cd09935300716d6585a59416564a5459014d6365258b00015209dc51a80185a0071bd6de6d5141ad,0x1a4229d548e954e655349164ce961328e84c639c0026a4d89b95753c494b85752dc46efc4002d10b20757087c5be93968a4d5de1296c83e602078002fe590b396b2e65d0bd831ae915c9a555a6736c995552632709466824d,
0x101c5a50894d20e5250116541854503a6f4f2eb80bba925ae9c9638f338e2494b9125600055a4a4c4991332689c93a1284d0a9c3ce6601b498b8a68d1499344c0026a4d93b13724a4c4991332689c93a12851da9a51d28946,0x1094b641f2d10b2c040f0005fcb21672e05d09246a803552ee953bb351e10944ba8000ab94824f5d800127aad49a3cd24aac4860040026a4d89b9252624c89993425099abac79a4c15d3300dcc9a989acbba6d2f33b46516c,0x10f2000941180ae3f57526f9aa9b66a26b372b806acd03cd4f41e2ff236b3e022c9806abddfae906000125249aa0b8d1bc02000ba418003552eed53bb452292947a48512918002ae4a353c0eaf7828b9e09adf4acb5e02aef,0x11bc424f912911670406800340630d61883486f0c81943306702ad510284d4fe92520a4545a1091b8120030571fa464888592ea860012091a085c3b04300e000310640cc1a0390740ec899142362501482a2ed5b04d4aa115,0x10e6180348910ce2403285f0c61f124d5099abad818053820345281a14e09854827486004000ac1142b84724a4c49a1332644a0ab93726c4d4b86a9adf84a6b20a9330010d199d520284d43d11921e6d0061a9430494fc915,0x12a2c78a4b14144160b68ca29a5e055d4e9d806d2600025222e729439d2506689409927359b8566521559383d6321518b8536121192782537a0929e2ea34a3f0c48fb35a3e8c68f946efe51498144e600d087e0eefa03a86f,0x1146c257700a6d30fdb3c3a6b30d5abc316930b1bb811000cdc1400464b07d8a8ea2c80388a01466b08599d5286a318b497326a1e88c90f36803189819352424929062122c8292ed0ab5459189233a594cc96332a584c8b50,0x1014da61f367872d661a357860d26153770220019482a014da61eb6786ed661935785cd2613b770220018c8299971a010be801f124d83ff944fdd483ef51ef9d46bc94f4f3e303d18c6f5d3e3d933cf7c773e125d00408000,0x1a7a0f69ad00a4b3ea90875a3ab168ccf7a2b3da88ac4a1ab0e84cf36cf0e1acc336af0bda4c29a82025bb8110014b193d5419106005b580150d66242998509660c1597d0265e369878d9e1b35785ad26133770220018b82b,0x14d0999322504dc9b135535aae2ba68acc49aad00024a4c49a1332644a09b93626aa33558574d159693559000494989342664c89413726c4d5456aa80a6d29c5b3a6f6b29b1ab99869299dbb811000ccc16501a50021b400a,
0x1780aa5dcaa7764a3d23a8948a0014824dab153676ace9cab368e0089d2526969e5a2b5568cd56a6b55e848f4a1a2a2888a9a4a33e948aca820240024a4c49a1332644a09b93626a6274f2902ef15d34568a4d37e00125262,0x115209c000a27ee35a47236004fd807a27038f7c773d933c18c2e8550e0194388691701d45ca092248645d2291caffc34853032f2542bcf0e6f4441be7134fa4423ef10a85ccb3d7951004080007c0bfd89b57146bc001aaf,0x13b485ccb2d784abbc252d907cba4182d10b2c040f0005c0d5d6f2ce44c8211b55a03abfc5d2f74aab25f52ef094b641f2e9060b442cb0103c001702d65bcb3973219ab216057c8915b22055c8711f21845c8414a06853826,0x17b32a9e8a9379329200810000f81ef3d679cd645780462a20584999646229928aa64e1d59a8ab6060159982c6320a59482a66e0a18b82b00148589367ab6b751bbf70008996b9e803abfc72af7304b25f6228004866acae7,0x11eb00408377022bbc252d907cba4182d10b2c040f000a42bf9672c85ecb9aae00462a3b184a66646229928aa64e1d59a8ab6060159982c6320a59482a66e0a18b82b001485893495e203dffcb47ef2cdf7a987d32bdf3cae,0x152cf654abd1528f2549368014d2578b5915ed9eadbcf508c4c0cbd7918d5ccb28e006148ec216004f7e482af23eaa48f2a7328a448ea892388dd29a292fe864bf2092fa1d4be0652f6154bd2de03ab5cf42275b2b8453be1,0x115b1a455c681469f047c671171945281a14e09854827000f5c2d00f7fea69fba997de68df4a977cea59efcac7b2a55ebca97a2a51e7ca5792a4a00810000f81b49e93b48ddff0005ce1b407bff534fdd4cbef346fa54bbe7,0x11eaddc08800a42d61e8d5d008c5498b130e6c2543323114c94553270eacd455b0300accc16319052ca415337050c5c15800a42f3d7905815f1c056c6f1571b85199e11f1b445c6b14a0685382615209c003d91ae16057c6a,0x1024c54d0b131082be408ad9002ad4108f50222c97b23114c94553270eacd455b0300accc16319052ca415337050c5c15883026224690911a829c130a904e2940d000a42231f4d5e014d2578b6794ed5e53313106da4f4be1,0x1abcfa00788d1a6fbeafbd1abad6457bcf5e4f847abd91aef5c2d40102000290bde7ecff9f33c8ac00118a9a262621584a8f646229928aa64e1d59a8ab6060159982c6320a59482a66e0a18b82b001485f7d5f5dcc20020a2,
0x15b61dded80059e1716d07779e0016485b3b08dd298752f8194bd8552f4000292df3d40118aa8e62626984a8d646229928aa64e1d59a8ab6060159982c6320a59482a66e0a18b82b001485f3af31ee28d3d0a5034001e483f,0x1022c0c02b33058c6414b29054cdc14317056f241fbd70b400290bdeac20012899049e63d269194964617b55c49235531ab84caae533aba4d2aed35abc4daaf537abe5c229d2180159e1717386d59216d748300014857f2f4,0x15749955ca6357090c00883026224690911a829c130a904e2940d3c907e0029081f014d9c403575e0c48020a21acd2659315522c25483f6ac0d6457b23114c94553270eacd455b693d2f847abcf5e4f9d79bff0d2bf97a377,0x1a522b2968ada4207ea0809000c4d33d6202a9280008a02493e2788f336e380bbaf536ea65cba7970e465bb8996c2be398ad8e42accf8a31dcf7ab0a51326934c9249236bf97a08d1a6f9d79a6f57c9b55ea6b5789a55da67,0x135b4247a50d15144454d2519f4a45652d15b3249c4cd55d34557d152754649dd1d2784a4203c907f4840fd410120017fb134c74f17a88b37a8d0001290800229e837a6b3c68ece8a3339a8ace5a123d2868a8a222a6928cf,0x10d22e02a8700ca1c43a8b908601c002ff0a41889294a1a24947891518b3900dc140173b68f4351ed065649353774d0044e9292154380650e214c0cb49128d9c4036912af3c39bd1106f9c4d3e9108fbc42c0934f094d5c29,0x1108fbc429bd0486b49bcec037394a1cd155f3a4a0d3c5eb335574c9270494a506303014c0c9c101a4a4203c907e0017fb134c7056b18060e654c339520ae544248e30b23903b91046c0091381c4322e9148e54124490b876,0x1134fa4423ef10b024d3c253570a4d684300e4a4203c907e0017fb134c7590061b50f46a4871a5464684b719d2da664b6191218634b59892d24d068995542454628550e019438b49128d9c4036912af3c39bd1106f9c4d3e9,0x14d55940307311e19c470570f2450689351430d005c15ac6494a54190914f17a8772208d80122703885c3b063030124718550e0164720650e21a45c075172824892191748a472853032d244a367100da44abcf0e6f4441be7,0x12284902bd6600c1dc5b07311e19c4706316a15c3c8491c6154380591c8194388691701d45c84300e0017f85222abd812d3c5de93800249236934c92513269952e2694ba9b52f267ac498eb252103e90c008005fec4d2526e,
0x1371324db9bd0494f0045355854755bd155674345452519f44454d091e94655ad291594b4569c101a4a42004300f50404d2103e0017fb134d618ab394226ac3c94840000450920671b07389a9546ee04494840000d21b3368,0x16746459c98d66e625991091661c8030671b015eb30772208d80112529489c0e2170ec124718550e0164720650e21a45c075172824892191748a472b49128d9c4036912a4557b0530326b49bcec0373941dcd13733a5584cd,0x1a4207ea0809000bfd89a6bad016047a261168905281a14e098548270002a8570ac1446a4f580c36a1e8d490e34a8c8e080d0006b0de188318640ca1983386809aaf70f46d0061345ac6a5a19a56846859e99d6786659d995,0x115ee969e0089d806d57003a6ab0a8eab7a32ad68aab39d2ac27283b9a26e6669b89926dd53bb751e12c559775124854892255248e848f4a1a2a2888a9a4a33e948aca5a2b48aaf60a60645281a14e0985482738203494840,0x165200056877006abd262a7496a3d24a89242a44912a92460017fa6f5f01604790a11659cda00c3527acd2b7d2480509aaf734257cce95e332574ca95c32256cc695931255c8c94f2123745185d0c559cde82435a4dc56ccd,0x101ef84d03df33e2a8093f71ac23469bd91aef241fbd70b500408083026224690911a829c130ad0ee2a4138a50342bc3c0007fcf39e83e67d0fb84508e1455a40716d65a5a59516564c5459114d6385258c00015e1e0a4169,0x1292800475691475a953bb1116055255654d75a1f78857d2211f389a7a220de78735124854892255248dff8694debe0002ff6263640535915ed5d783e125cf7c77349128d9c4036912af3c39b77022f5c2d0005fec4c51d6a,0x132a86cc6b4e312d2cb6a132d2840b2a0a29a810a4a007ce15dfb8d67b235de483f7ae16a008103820345281a000ff85108f29605dd7c517223b5570032a0039d4a7774e9d9c799b7129c9478412da84cb4a102ca828a6a04,0x17ce15dfb8d67b235de483f7ae16a0081014a068003fe1442ac7f00f7de691efa9b7c24c1d7017340031e8c8b7223b4c8b862a0039f4a8179f17dd4a7774e9d9c799b7129c8dea2a36a428d6b65352898d2b5a33a590cc962,0x154e3adc70176cc029d79a47232e9b49a36b2a61abcb16932c157c8f5124854892255248dc4c4174f115d4c496ee044002ff116fbcf61a47dc03dd70177d2a09f09a07be67de8c6479f189d492d74e4b1c892b71e671c4929,
0x1a82025818056660b18c8296520a99b82862e0ac0031264c98d923348314a29e56d29414c830005fe18892d6c0114d67fd2d9fb4967cd09379434ded1137d4549d5192774749e52103f504048004c74a29e309ad600d47872,0x166e0a18b82b7ae1685687715e1e05482714e0985281a000bfc513ce64cd9931b68690d66b70f6a680221a00ba5a4fe9293d8524d2128ef82a31e0493262801184d6b64605a849bca1a6f6889bea2a4ea8c93ba3a4f29081f,0x16280121484981211d84846a795b694ae87c02be0c8c87bf2ade8a9366a9b592a6b23224c2a8700ca1c5898d97ce15df492f7de7b0450581563f84794b7fe1a59181624b5b031818252101e483f6060159982c6320a59482a,0x162e0ac0031264cc89a48da008cd5353254d2c25343151f0d5805359adcc4c6cb2302cc0c02b33058c6414b29054cdc14317056ddc088005fe289e73266cc98db4348ade2c8290d12100509a8a186802e128ef82a31c8a8ea,0x1102c24ccb66aded246d32302cc4c6cb0300accc16319052ca415337050c5c15b27160da41c0005fe289e7263ae155296ac7000c9c581e97c32b4003690700119ac2b64b0a18a8ec612999818056660b18c8296520a99b828,0x1268492b880b8533320c8c88d0085ac00a8926c21acc384b3020acbd8132edb39996ae9a1b48386ee04400348612be807be1516f7e4d3d192ef646bbc907ef5c2d401020001ff3e67ecfa1f73ce646be4023354e0c9537315,0x14860069081fa82025eb85a6d20e1938b014a0685687715e1e05482714e098002ff144f3927315ae40183b9020e62cc318dd0a62c8840140ce360248e30aa1c02c8e40ca1c4348b80ea2e42b8fd08601c94840000bfc8a118,0x182a31e049327bea25b388122a3a92491b49a649289934ca97134a5d4da97937af83527acc4a1932a868cca1d34a888da96749605531d7069236991af97de7b1f492f114160558fe11e52dfb8d67ce15dff869626364e080d,0x131a8ac9257135a4de7601b99a6e1350009ca50e749419a2502649cd4ce0dcde824a780229a8f6a3a7309a8a186802cd0930a3272e0c8c823224df00af6b03e29693fa524fa9293da2a71a889c4a1a70a849c08524d2128ef,0x16060159982c6320a59482a66e0a18b82b64e2c05687715e1e05482714e0985281a000bfc513ceae6029b3a706b29b5aba6a6d20e1bb811000d219a9ee014d9d373594d6d5d34b69070ddc08800690c94f680c33a8c4c8a2c,
0x1a7a0969aac1a3aada8c9cb49d5c9ac0f8a5a4fe9493ea4a4f68a9c6a22712869c2a12701b38816280119a9ee64a7b584afa69236991af9626365f38577ee359f492f7de7b0450581563f84794b7fe1a69081fa82025b4838,0x15dcf84973df1dcc8c490a2ae6f3eba3131b2da41c30300accc16319052ca415337050c5c15b27160f5c2d0005fe1b80233592cc964a323926c5498b0950cc0c02b33058c6414b29054cdc14317056c9c58000624f3eba008,0x1210050338d80aa9908a8ea0b29942b8fd23224c3a9a626a2861a00b832321ac00a6ce205ab9976923b20493284a3be1493482a31c21807252101bb8116d20e0003152495d47c367102c50023353dcc94f6b5915ed246d309,0x15ce1b56c83e59e1717f86e5d20c168859602078e080d08601e9081fa820245687715e1e05281a14e09854827252101ec8d77920fdeb85a802041b48386ee04400315aec0183b9020e62cc3494e0ca7d0318dd0a62c8248dc,0x13330908c8930b2995f000f6b002a9693fa524fa9293da2a71a889c4a1a70a849c08524d2128ef82a31e049327ff28dfba917de689f49a17cea39efa897a2a1de79316ce205ab9976923b0cac200aa9912180159216d7784a,0x10d27ec339520ca7e829906092414925754de115348444ce0dd2884349e094de824a780212581534a888c4a19a6a3da8e9cc36a3183a9a6492354d49eb1141604794b86802c2b8fd5c3244d09301566805192ea3272e0c8c8,0x10e654c349fb0ce548329fa0b2c2c2b9510aa7e4299060924157483059e1717386d59216d7f86e08601c001253de0013591a49a46536ba44c60617b01d358030310065ae75d6f9ea4cae8ccea313228b0c6a2b0ee7f039953,0x10ca7d0318dd0b27cc2a9f20a62c8248dc2100502b8fd0ce36021807252100929ef0004d08a118aee0895300344c00957a6355298948a6151e98144a5f46e60d149825ecba50cb9c42ee6104b910c40196b9d70ee7f03ab0c,0x144e8f90ba3b4128e8002180ab5e576a373068a4c12f603a89c0e2d73aeb7cf5129080b242daef094b9c36ad907cb3c2e2ff0dcba4182d10b2c040f0000cc188320680e41d03b2e00a4152bc0060ee4083a9f50e62cc3494e,0x123eaa48f2a7328a448ea892389bcc626d3169ac8aa6931499d2ba6522898c73251312934c40a32cc2ad10a491aab843f0a503429c130a904e2bc3c0ad0ee90c00acf0b8b242daff0dcba418000342b7ebd00246e91114a43,
0x1312dc43b9f80ea7dc399500d27d832b090c653c8c5770ce3616785c6d20e1bb81164e2c12180159216d7784a5ce1b56c83e5fe1b9748305a21658081e382034929ef0004d08a57b0b022c0a88f0829280028e00693d762af,0x14de96d36a5a4d646934a594ca6452899049e63d269194964617b01d5bf5e96b9e862606513a3d412e38295780ab5e5248d55c21f8d000c6b224d0c91137a8ccda90f35ae04d4b7f34adf0cea303328bccaa2d322dd4c6b73,0x1022da41c0006469217bd7c008cd4f73253dac257d3491b4c9c58315aecc5c15b37050ca415319052ccc1630300a00189322163569ab00a46e60da48da646059310006ce3ad33bb554c00d57a6355298948a6151e98144a5f,0x159216d7784a5ce1b56c83e59e1717f86e5d20c168859602079bb8116d20e0218077920fc001155c07c00026f4b69b52d26b2349a52ca65322944c824f31e9348ca4b23098c0b267248d9805359250d249335724e90c00b77,0x111a34df38571462493392454e3adb300a6b24a1a49266ae49d910b1626064290060ae1e43b8b60b237c3388e0e623c248b40ca40c3a9040aa378348e00c62d441813112348488d414e0985687715209c5281a15e1e121801,0x14962397d8fe154049ff9e0116054478414940014700349ebb15791f5524794891d5124713798c4da62d359154d2629329144a2625269885bc0757bd7c492354c496831a5a8c890b34a5bcd490d35a5c16b9e844e8f531816,0x134a5bcd490d35a5c0468d37ce15c518926442c5898190a40182b8790ee2d82c8df0ce2383988f0922d0329030ea4102a8de0d2380318b511605441813112348488d414e0985687715209c5281a15e1e1e483f08601c00115,0x10d2380318b508601dbb8116d20e29081f15a1dc5787800045526d7d0186f5151b5214674b21992c4624b418d2d4644859956ee694b79a921a6b4b81a10fcb80f81c101a0008a88f5f83f8550127fe780c496831a5a8c890b,0x19927369e147496bec47afc4a2519548e94ca3a1538eb4de6393698d4d645d349164ce491b300a6b24a1a49266ae49d579205c07c1318166442c5898190a40182b8790ee2d82c8df0ce2383988f0922d0329030ea4102a8de,0x1626064290060ee2d83a9040e623c348e00ce238329030c62d42c8df0ae1e42a8de0922d29081f6d20e1bb81108601c001155fa038a8ba6521560a69782927fcb2a092d2838455532da32a7601b9d25066894099abae72943,
0x126808000049aff5ec8aafd0004d0100d824a7bc8aafd00019ebf0ae49b5f668940a7851d25afb11ebf12894655e481548e94de6393698d4d645d349164ca3a1701f054e3ad339246cc029ac9286ae49da49264c6059910b1,0x1000676c516c26808000199b12de09a020000656c410c26808000191b0e5ac9a020000636c316926808000189b0ac489a0200001dec231126808000075b06c409a0200001a6c130e26808000059b025509a02000015ec01fd,0x10005a6c80b737853000151b1e5d0de14c000526c72f7268080d0d8b313614c6d8632361ccad88333624ced8a35b630001bc2986ec9a0200014d4f88a126808000435b1a5c49a0200006b6c616e268080001a1b165b49a020,0x1a1b38e76cdd9cb36268cd399b34a649b6a7a3fe9081f00099ec981d5ee645708e85be4516bc0759216d7784a5ce1b56c83e59e1717f86e5d20c16885960207800265b2553d57bc1000946c88243785300053d1fe388de14c,0x1162c4d77b23a7a9b6caa69b2899ec9a65b24946c8d3d1ff4840f8004c49293526eb2c00d57bc3552ef553bb8522ebd47bad512ea80026db2a00d57bc2552ef153bb6522eb947bac512ea400269b285267401ba5b3be88ce4,0x137d434ded09378c8c0b53d1ff4840fd353e3504048004c76640eaf7234b848badf22ab5e042c90b6bbc252e70dab641f2cf0b8bfc372e9060b442cb0103c00135d98006abd262a977ca9d25a91760a3d24a8975600137d97,0x1a52c1052a4a11a00292b0314892846800a32c0851a4a11a0028ab0114492846800a12c008c24a11a0017baff80c928468005aebfacb26fb2e9aecc263b320012508d0114b456d2915949467b121634749e5192774549d511,0x15fcb242daef094b9c36ad907cb3c2e2ff0dcba4182d10b2bdd7fb0103d4f47fd15603465815096014840fd256074a5825353e35040480062766d74aff0dcb242dad75fcb9c36acf0b8ba4182f75fe00031d9a14c92846800,0x1350c886d80081367058b13b36001910db34a150034140161cc300650bf065642e003b470042df3d54b456d111534345442935b094d5c0934e14c0c84300e1dec2059b0219ebf049afe15ec0075b061a6c1063b350d6c6ad7,0x1a32c0a88da0a1b67e8ab01a7a3fe8eda1a5b688005a33be546c7949b1c5a6c8419b3c92846c09b39056ce800a5b688673221b60028eda119ac886d800a23680663221b600286d9f354c886d800833678d4b221b60020ad9d,
0x808a820269a9f1a52c1292b03a4207e84b00
]

def formula := demands.map request ++ badPairs.map deny
set_option maxHeartbeats 0 in
private theorem unsat : ¬ FormulaSat formula :=
  checkW_sound formula keys 11 words (by decide +kernel)
private theorem demandBounds : ∀ i ∈ demands, i < 23 := by decide +kernel
set_option maxHeartbeats 0 in
private theorem pairBounds : badPairs.all bad = true := by decide +kernel

theorem fixedImpossible (F : Atom → Code) (law : ∀ i j, consistent i j (F i) (F j))
    (frame : ∀ h, F (fixed h) = target h) : False := by
  let E (i : Nat) : Code := F ⟨i%23,Nat.mod_lt _ (by decide)⟩
  apply unsat
  refine ⟨assignment E,fun c hc => ?_⟩
  rcases List.mem_append.mp hc with l|r
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp l
    have bound := demandBounds i hi
    let j : Atom := ⟨i,bound⟩
    have ch : (F j).val ∈ dom j.val := domainCover j (F j) (fun h => frame h ▸ law j (fixed h))
    exact requestSat E i (by simpa [E,j,Nat.mod_eq_of_lt bound] using ch)
  · obtain ⟨⟨i,a,j,b⟩,ht,rfl⟩ := List.mem_map.mp r
    have v := of_decide_eq_true (List.all_eq_true.mp pairBounds _ ht)
    change i < 23 ∧ a < 32 ∧ j < 23 ∧ b < 32 ∧ _ at v
    obtain ⟨hi,ha,hj,hb,ban⟩ := v
    apply denySat E i a j b ha hb
    rintro ⟨e1,e2⟩
    apply ban
    let x : Atom := ⟨i%23,Nat.mod_lt _ (by decide)⟩
    let y : Atom := ⟨j%23,Nat.mod_lt _ (by decide)⟩
    have ax : F x = ⟨a%32,Nat.mod_lt _ (by decide)⟩ := Fin.ext (by simpa [E,x,Nat.mod_eq_of_lt ha] using e1)
    have by' : F y = ⟨b%32,Nat.mod_lt _ (by decide)⟩ := Fin.ext (by simpa [E,y,Nat.mod_eq_of_lt hb] using e2)
    exact ax ▸ by' ▸ law x y

set_option maxHeartbeats 1000000
def unit : Fin 5 → Code := ![1,2,4,8,16]
def negUnit : Fin 5 → Code := ![30,29,27,23,15]
def within (up : Bool) (a b : Code) := if up then bitsLe a.val b.val else bitsLe b.val a.val
def block (up : Bool) (a : Code) : Finset Code := Finset.univ.filter fun b => within up a b
private theorem highBand : ∀ x : Code, 9 ≤ (block true x).card → x ≠ 0 → ∃ i, x = unit i := by decide +kernel
private theorem lowBand : ∀ x : Code, 9 ≤ (block false x).card → x ≠ 31 → ∃ i, x = negUnit i := by decide +kernel
private theorem belowZero : ∀ a : Code, bitsLe a.val 0 = true → a = 0 := by decide +kernel
private theorem aboveFull : ∀ a : Code, bitsLe 31 a.val = true → a = 31 := by decide +kernel
def witnesses : Fin 4 → Fin 9 → Atom := ![![3,4,5,6,16,17,18,19,20],![7,8,10,11,13,14,15,17,18],![0,1,3,4,7,8,12,13,16],![0,2,3,5,7,9,10,14,17]]
def upper (h : Fin 4) := h.val < 2
instance (h : Fin 4) : Decidable (upper h) := by unfold upper; infer_instance
private theorem witnessOrder : ∀ h j, (if upper h then
    bitsLe (bits (fixed h)) (bits (witnesses h j)) else bitsLe (bits (witnesses h j)) (bits (fixed h))) = true := by decide +kernel
private theorem witnessDistinct : ∀ h a b, a ≠ b → witnesses h a ≠ witnesses h b := by decide +kernel
def switchBit (i : Fin 4) (a : Code) : Code :=
  if a.val.testBit i.val = a.val.testBit (i.val+1) then a else
    ⟨(a.val ^^^ (3 <<< i.val))%32, Nat.mod_lt _ (by decide)⟩
private theorem swapTwice : ∀ i a, switchBit i (switchBit i a) = a := by decide +kernel
private theorem swapOrder (i : Fin 4) : ∀ a b : Code,
    bitsLe a.val b.val = true → bitsLe (switchBit i a).val (switchBit i b).val = true := by
  fin_cases i <;> decide +kernel
def rearrange : List (Fin 4) → Code → Code
  | [], x => x
  | i :: is, x => rearrange is (switchBit i x)
private theorem reInj (w : List (Fin 4)) : Function.Injective (rearrange w) := by
  induction w with
  | nil => intro a b e; exact e
  | cons i is ih =>
    intro a b e
    have h := congrArg (switchBit i) (ih e)
    simpa only [swapTwice] using h
private theorem reOrder (w : List (Fin 4)) (a b : Code) (ab : bitsLe a.val b.val = true) :
    bitsLe (rearrange w a).val (rearrange w b).val = true := by
  induction w generalizing a b with
  | nil => exact ab
  | cons i is ih => exact ih _ _ (swapOrder i a b ab)
def script (a b c d : Fin 5) : List (Fin 4) :=
  ([[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[3],[],[],[2],[],[2,3],[],[],[3,2],
[3,2,3],[],[],[],[],[],[],[],[],[],[1],[1,3],
[],[],[],[],[],[],[1,2],[],[],[1,2,3],[],[1,3,2],
[],[1,3,2,3],[],[],[],[],[],[],[],[],[2,1],[],
[2,1,3],[],[2,1,2],[],[],[2,1,2,3],[],[],[],[],[],[],
[2,1,3,2],[2,1,3,2,3],[],[],[],[],[],[],[],[],[],[3,2,1],
[3,2,1,3],[],[],[3,2,1,2],[],[3,2,1,2,3],[],[],[3,2,1,3,2],[3,2,1,3,2,3],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[0],[0,3],[],[],[0,2],[],
[0,2,3],[],[],[0,3,2],[0,3,2,3],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[0,1],[0,1,3],
[],[],[],[],[],[],[],[],[],[],[0,1,2],[],
[],[],[0,1,2,3],[0,1,3,2],[],[],[0,1,3,2,3],[],[],[],[0,2,1],[],
[0,2,1,3],[],[],[],[],[],[0,2,1,2],[],[],[],[0,2,1,2,3],[],
[],[],[],[],[0,2,1,3,2],[],[0,2,1,3,2,3],[],[],[],[],[0,3,2,1],
[0,3,2,1,3],[],[],[],[],[],[],[0,3,2,1,2],[],[],[0,3,2,1,2,3],[],
[0,3,2,1,3,2],[],[0,3,2,1,3,2,3],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[1,0],[1,0,3],[],[],[],[],
[],[],[1,0,2],[],[],[1,0,2,3],[],[1,0,3,2],[],[1,0,3,2,3],[],[],
[],[],[1,0,1],[1,0,1,3],[],[],[],[],[],[],[],[],
[],[],[1,0,1,2],[],[],[],[1,0,1,2,3],[1,0,1,3,2],[],[],[1,0,1,3,2,3],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[1,0,2,1],[],[],[1,0,2,1,3],[1,0,2,1,2],[],[],[],[1,0,2,1,2,3],[],
[],[],[],[],[],[],[],[],[],[1,0,2,1,3,2],[1,0,2,1,3,2,3],[],
[],[],[],[1,0,3,2,1],[],[1,0,3,2,1,3],[],[1,0,3,2,1,2],[],[],[1,0,3,2,1,2,3],[],
[],[],[],[],[],[1,0,3,2,1,3,2],[1,0,3,2,1,3,2,3],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[2,1,0],[],
[2,1,0,3],[],[2,1,0,2],[],[],[2,1,0,2,3],[],[],[],[],[],[],
[2,1,0,3,2],[2,1,0,3,2,3],[],[],[],[],[2,1,0,1],[],[2,1,0,1,3],[],[],[],
[],[],[2,1,0,1,2],[],[],[],[2,1,0,1,2,3],[],[],[],[],[],
[2,1,0,1,3,2],[],[2,1,0,1,3,2,3],[],[],[],[2,1,0,2,1],[],[],[2,1,0,2,1,3],[2,1,0,2,1,2],[],
[],[],[2,1,0,2,1,2,3],[],[],[],[],[],[],[],[],[],
[],[2,1,0,2,1,3,2],[2,1,0,2,1,3,2,3],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[2,1,0,3,2,1],[2,1,0,3,2,1,3],[],[],
[2,1,0,3,2,1,2],[],[2,1,0,3,2,1,2,3],[],[],[2,1,0,3,2,1,3,2],[2,1,0,3,2,1,3,2,3],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[3,2,1,0],[3,2,1,0,3],[],[],[3,2,1,0,2],[],[3,2,1,0,2,3],[],[],
[3,2,1,0,3,2],[3,2,1,0,3,2,3],[],[],[],[],[],[],[],[],[],[3,2,1,0,1],
[3,2,1,0,1,3],[],[],[],[],[],[],[3,2,1,0,1,2],[],[],[3,2,1,0,1,2,3],[],
[3,2,1,0,1,3,2],[],[3,2,1,0,1,3,2,3],[],[],[],[],[],[],[],[],[3,2,1,0,2,1],
[],[3,2,1,0,2,1,3],[],[3,2,1,0,2,1,2],[],[],[3,2,1,0,2,1,2,3],[],[],[],[],[],
[],[3,2,1,0,2,1,3,2],[3,2,1,0,2,1,3,2,3],[],[],[],[],[],[],[],[],[],
[3,2,1,0,3,2,1],[3,2,1,0,3,2,1,3],[],[],[3,2,1,0,3,2,1,2],[],[3,2,1,0,3,2,1,2,3],[],[],[3,2,1,0,3,2,1,3,2],[3,2,1,0,3,2,1,3,2,3],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[],[],[],[],[],[],[],[],[],[],[],[],
[]] : List (List (Fin 4))).getD (125*a.val+25*b.val+5*c.val+d.val) []
def does (a b c d : Fin 5) : Prop :=
  let w := script a b c d
  rearrange w (unit a)=1 ∧ rearrange w (unit b)=2 ∧ rearrange w (negUnit c)=27 ∧ rearrange w (negUnit d)=23
instance (a b c d : Fin 5) : Decidable (does a b c d) := by unfold does; infer_instance
def usable (a b c d : Fin 5) : Prop := unit a ≠ unit b ∧ negUnit c ≠ negUnit d ∧
    bitsLe (unit a).val (negUnit c).val = true ∧ bitsLe (unit a).val (negUnit d).val = true ∧
    bitsLe (unit b).val (negUnit c).val = true ∧ bitsLe (unit b).val (negUnit d).val = true
instance (a b c d : Fin 5) : Decidable (usable a b c d) := by unfold usable; infer_instance
set_option maxHeartbeats 1200000 in
private theorem tab0 : ∀ b c d, usable 0 b c d → does 0 b c d := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem tab1 : ∀ b c d, usable 1 b c d → does 1 b c d := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem tab2 : ∀ b c d, usable 2 b c d → does 2 b c d := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem tab3 : ∀ b c d, usable 3 b c d → does 3 b c d := by decide +kernel
set_option maxHeartbeats 1200000 in
private theorem tab4 : ∀ b c d, usable 4 b c d → does 4 b c d := by decide +kernel
private theorem table (a : Fin 5) : ∀ b c d, usable a b c d → does a b c d := by
  fin_cases a <;> first | exact tab0 | exact tab1 | exact tab2 | exact tab3 | exact tab4

theorem normalize (F : Atom → Code) (law : ∀ i j, consistent i j (F i) (F j)) :
    ∃ G : Atom → Code, (∀ i j, consistent i j (G i) (G j)) ∧ ∀ h, G (fixed h)=target h := by
  have nz (i : Atom) (ne : i ≠ 0) (u : bitsLe (bits 0) (bits i) = true) : F i ≠ 0 := by
    intro z
    have h := (law 0 i).2.2.1 u
    rw [z] at h
    exact (law i 0).2.1 ne (z.trans (belowZero _ h).symm)
  have nf (i : Atom) (ne : i ≠ 22) (u : bitsLe (bits i) (bits 22) = true) : F i ≠ 31 := by
    intro z
    have h := (law i 22).2.2.1 u
    rw [z] at h
    exact (law i 22).2.1 ne (z.trans (aboveFull _ h).symm)
  have big (t : Fin 4) : 9 ≤ (block (decide (upper t)) (F (fixed t))).card := by
    let w (i : Fin 9) : ↥(block (decide (upper t)) (F (fixed t))) := ⟨F (witnesses t i),by
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
      have h := witnessOrder t i
      by_cases up : upper t
      · simpa [within,up] using ((law (fixed t) (witnesses t i)).2.2.1 (by simpa [up] using h))
      · simpa [within,up] using ((law (witnesses t i) (fixed t)).2.2.1 (by simpa [up] using h))⟩
    have inj : Function.Injective w := by
      intro a b e
      by_contra n
      exact (law _ _).2.1 (witnessDistinct t a b n) (congrArg Subtype.val e)
    simpa using Fintype.card_le_of_injective w inj
  obtain ⟨a,ha⟩ := highBand (F 3) (big 0) (nz 3 (by decide) (by decide))
  obtain ⟨b,hb⟩ := highBand (F 7) (big 1) (nz 7 (by decide) (by decide))
  obtain ⟨c,hc⟩ := lowBand (F 18) (big 2) (nf 18 (by decide) (by decide))
  obtain ⟨d,hd⟩ := lowBand (F 21) (big 3) (nf 21 (by decide) (by decide))
  have avail : usable a b c d := by
    unfold usable
    rw [←ha,←hb,←hc,←hd]
    exact ⟨(law 3 7).2.1 (by decide),(law 18 21).2.1 (by decide),(law 3 18).2.2.1 (by decide),
      (law 3 21).2.2.1 (by decide),(law 7 18).2.2.1 (by decide),(law 7 21).2.2.1 (by decide)⟩
  have done := table a b c d avail
  let w := script a b c d
  refine ⟨fun i => rearrange w (F i),?_,?_⟩
  · intro i j
    obtain ⟨eq,ne,up,down⟩ := law i j
    exact ⟨fun h => congrArg _ (eq h),fun h k => ne h (reInj w k),fun h => reOrder w _ _ (up h),fun h => reOrder w _ _ (down h)⟩
  · intro h
    obtain ⟨wa,wb,wc,wd⟩ := done
    fin_cases h
    · change rearrange w (F 3) = 1
      rwa [ha]
    · change rearrange w (F 7) = 2
      rwa [hb]
    · change rearrange w (F 18) = 27
      rwa [hc]
    · change rearrange w (F 21) = 23
      rwa [hd]


def graph (x : Fin 14 → Bool) := (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
def pins (l r : Nat) : Fin 14 → Bool := ![l.testBit 0,l.testBit 1,l.testBit 2,l.testBit 3,l.testBit 4,l.testBit 5,l.testBit 6,r.testBit 0,r.testBit 1,r.testBit 2,r.testBit 3,r.testBit 4,r.testBit 5,r.testBit 6]
def board (l r : Nat) := graph (pins l r)

abbrev Six := Fin 64
def rawSide (right : Bool) (i : Atom) : Nat :=
  if right then ![0,64,4,2,66,6,70,1,65,32,33,97,16,17,5,21,18,3,83,34,50,39,119] i else ![1,9,65,33,41,97,105,17,25,5,21,29,3,19,81,83,35,49,59,37,39,117,127] i
def atSide (right : Bool) (a y : Nat) := if right then board y a else board a y
private theorem comparable : ∀ (s : Bool) (a b : Atom), bitsLe (bits a) (bits b) = true →
    bitsLe (rawSide s a) (rawSide s b) = true := by decide +kernel
private theorem distinctProbe : ∀ (s : Bool) (a b : Atom), a ≠ b → ∃ j : Fin 7,
    atSide s (rawSide s a) (2^j.val) ≠ atSide s (rawSide s b) (2^j.val) := by decide +kernel
private theorem leftContains : ∀ a, bitsLe 1 (rawSide false a) = true := by decide +kernel
private theorem rightBelow : ∀ a, bitsLe (rawSide true a) 119 = true := by decide +kernel
def sees (a : Six) (i : Fin 6) := a.val.testBit i.val
def shrink (i : Fin 6) (a : Six) : Code :=
  ⟨((a.val % (2^i.val)) + ((a.val / (2^(i.val+1))) * (2^i.val))) % 32, Nat.mod_lt _ (by decide)⟩
private theorem diffSlot : ∀ a b : Six, bitsLe a.val b.val = true → a ≠ b → ∃ i, sees a i = false ∧ sees b i = true := by
  decide +kernel
private theorem bitUp (i : Fin 6) : ∀ a b : Six, bitsLe a.val b.val = true → sees a i = true → sees b i = true := by
  fin_cases i <;> decide +kernel
private theorem downUp (i : Fin 6) : ∀ a b : Six, bitsLe a.val b.val = true → bitsLe (shrink i a).val (shrink i b).val = true := by
  fin_cases i <;> decide +kernel
private theorem downInj (i : Fin 6) : ∀ a b : Six, sees a i = sees b i → shrink i a = shrink i b → a = b := by
  fin_cases i <;> decide +kernel

theorem cutToFive (s : Bool) (E : Nat → Six) (D : Six → Nat → Bool)
    (mono : ∀ a b, bitsLe a b = true → bitsLe (E a).val (E b).val = true)
    (reads : ∀ a y, D (E a) y = atSide s a y) :
    ∃ F : Atom → Code, ∀ i j, consistent i j (F i) (F j) := by
  have different {a b y : Nat} (ne : atSide s a y ≠ atSide s b y) : E a ≠ E b := by
    intro e
    apply ne
    rw [←reads,←reads,e]
  have slot : ∃ t : Fin 6, ∀ i j, sees (E (rawSide s i)) t = sees (E (rawSide s j)) t := by
    cases s with
    | false =>
      have diff : E 0 ≠ E 1 := different (y:=8) (by decide)
      obtain ⟨t,_,h⟩ := diffSlot (E 0) (E 1) (mono 0 1 (by decide)) diff
      exact ⟨t,fun i j => (bitUp t _ _ (mono _ _ (leftContains i)) h).trans
        (bitUp t _ _ (mono _ _ (leftContains j)) h).symm⟩
    | true =>
      have diff : E 119 ≠ E 127 := different (y:=1) (by decide)
      obtain ⟨t,h,_⟩ := diffSlot (E 119) (E 127) (mono _ _ (by decide)) diff
      have zero (i : Atom) : sees (E (rawSide true i)) t = false := by
        cases hi : sees (E (rawSide true i)) t with
        | false => rfl
        | true =>
          have no := bitUp t _ _ (mono _ _ (rightBelow i)) hi
          rw [h] at no
          contradiction
      exact ⟨t,fun i j => (zero i).trans (zero j).symm⟩
  obtain ⟨t,ht⟩ := slot
  let F (i : Atom) := shrink t (E (rawSide s i))
  have inj : Function.Injective F := by
    intro a b eq
    by_contra neq
    obtain ⟨j,h⟩ := distinctProbe s a b neq
    exact different h (downInj t _ _ (ht a b) eq)
  have up (a b : Atom) (h : bitsLe (bits a) (bits b) = true) :
      bitsLe (F a).val (F b).val = true :=
    downUp t _ _ (mono _ _ (comparable s a b h))
  exact ⟨F,fun i j => ⟨congrArg F, fun ne eq => ne (inj eq),up i j,up j i⟩⟩


theorem sevenSignals (side : Bool) (E : Nat → Six) (D : Six → Nat → Bool)
    (mono : ∀ a b, bitsLe a b = true → bitsLe (E a).val (E b).val = true)
    (correct : ∀ a y, D (E a) y = atSide side a y) : False := by
  obtain ⟨F,law⟩ := cutToFive side E D mono correct
  obtain ⟨G,consistentG,shape⟩ := normalize F law
  exact fixedImpossible G consistentG shape

end PEqualNP.Outside.L_meta_9806.CoreEmbedding
