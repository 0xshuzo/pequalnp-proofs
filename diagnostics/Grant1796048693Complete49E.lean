import PEqualNP.Outside.L_pcx_150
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


def onlyRaw (i : Fin 22) (x : Nat) : Prop := ∀ k, k ∈ labels x → k=i.val+1

theorem constForm {D : LinClause V} (sat : ∃ a, LinClauseSat a D)
    (dead : ∃ a, ¬LinClauseSat a D) :
    ∃ m : Nat, ∃ b : Bool, m < 4096 ∧ m ≠ 0 ∧ ∀ x, ¬LinClauseSat (assignment x) D → parity x m=b := by
  obtain ⟨_,e,he,yes⟩ := sat
  obtain ⟨a,no⟩ := dead
  have hn : e.1.Nonempty := by
    by_contra void
    have q : e.1=∅ := Finset.not_nonempty_iff_eq_empty.mp void
    exact no ⟨e,he,by simpa [LinEqSat,q] using yes⟩
  refine ⟨formMask e.1,!e.2,mask_lt _,mask_nz hn,?_⟩
  intro x hx
  have h : parity x (formMask e.1) ≠ e.2 := fun eq => hx ⟨e,he,(linEqSat_iff x e).2 eq⟩
  have flip : ∀ a b : Bool, a ≠ b → a = !b := by decide
  exact flip _ _ h

noncomputable def properSites (P : Parents) (r : Nat) : Finset Nat :=
  ((Live P r).erase r).filter (fun u => 2 ≤ InDegree P (Live P r) u)
theorem stopPrice (P : Parents) (r : Nat) : (properSites P r).card ≤ Surplus P r := by
  classical
  calc
    (properSites P r).card = ∑ _ ∈ properSites P r, (1 : Nat) := by simp
    _ ≤ ∑ u ∈ properSites P r, (InDegree P (Live P r) u - 1) := by
      apply Finset.sum_le_sum
      intro u hu
      have h : 2 ≤ InDegree P (Live P r) u := (Finset.mem_filter.mp hu).2
      omega
    _ ≤ ∑ u ∈ (Live P r).erase r, (InDegree P (Live P r) u - 1) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intros; exact Nat.zero_le _
    _ = Surplus P r := rfl

end PEqualNP.Outside.L_pcx_120.Oldest
namespace PEqualNP.Outside.L_pcx_118.Strip

open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_118.Graph

variable {V : Type} [DecidableEq V]

def strip (D : LinClause V) : LinClause V := D.filter (fun q => q.1 ≠ ∅)

theorem no_false_empty {D : LinClause V} (live : ∃ a, ¬ LinClauseSat a D) :
    (∅, false) ∉ D := by
  intro hm
  obtain ⟨a,ha⟩ := live
  exact ha ⟨_,hm,by simp [LinEqSat]⟩

theorem strip_sat {D : LinClause V} (live : ∃ a, ¬ LinClauseSat a D) (a : V → Bool) :
    LinClauseSat a (strip D) ↔ LinClauseSat a D := by
  constructor
  · rintro ⟨q, hq, hs⟩
    exact ⟨q, (Finset.mem_filter.1 hq).1, hs⟩
  · rintro ⟨⟨f,b⟩, hq, hs⟩
    have hn : f ≠ ∅ := by
      rintro rfl
      cases b
      · exact no_false_empty live hq
      · simp [LinEqSat] at hs
    exact ⟨_, Finset.mem_filter.2 ⟨hq,hn⟩,hs⟩

theorem nonempty_equation_sat (q : LinEq V) (hn : q.1 ≠ ∅) :
    ∃ a : V → Bool, LinEqSat a q := by
  rcases q with ⟨f,b⟩
  cases b
  · exact ⟨fun _ => false, by simp [LinEqSat]⟩
  · obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.2 hn
    let a := fun j : V => decide (j = v)
    have fe : f.filter (fun j => a j = true) = {v} := by
      ext j
      simp only [a, Finset.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hv, h⟩⟩
    exact ⟨a, by simp [LinEqSat, fe]⟩

theorem strip_false {D : LinClause V} (h : ∀ a, ¬ LinClauseSat a D) : strip D = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro q hq
  obtain ⟨hm,hn⟩ := Finset.mem_filter.1 hq
  obtain ⟨a,ha⟩ := nonempty_equation_sat q hn
  exact h a ⟨q,hm,ha⟩

theorem strip_ax {D : LinClause V} (axes : ∀ q ∈ D, q.1.card = 1) : strip D = D := by
  refine Finset.filter_true_of_mem ?_
  intro q hq he
  have eq := axes q hq
  simp [he] at eq

theorem strip_rules {F : Set (LinClause V)} {C : ClauseMap V}
    {P : Parents} {r : Nat} (rules : ∀ i ≤ r, Rule F C P i)
    (useful : ∀ i ≤ r, ∃ a, FalseAt C a i)
    (pure : ∀ D ∈ F, ∀ q ∈ D, q.1.card = 1) :
    ∀ i ≤ r, Rule F (fun i => strip (C i)) P i := by
  intro i hi
  rcases rules i hi with ⟨p0, f⟩ | ⟨j,ji,p1,hw⟩ | ⟨j,ji,k,ki,p2,g,hj,hk,hr⟩
  · exact Or.inl ⟨p0, by simpa only [strip_ax (pure _ f)] using f⟩
  · refine Or.inr (Or.inl ⟨j,ji,p1,fun a ha => ?_⟩)
    have hs := strip_sat (useful j (ji.le.trans hi)) a
    exact (strip_sat (useful i hi) a).2 (hw a (hs.1 ha))
  · have nz : g ≠ ∅ := by
      rintro rfl
      exact no_false_empty (useful j (ji.le.trans hi)) hj
    refine Or.inr (Or.inr ⟨j,ji,k,ki,p2,g,Finset.mem_filter.2 ⟨hj,nz⟩,
      Finset.mem_filter.2 ⟨hk,nz⟩,?_⟩)
    simp [strip, hr, Finset.filter_erase, Finset.filter_union]

theorem php_pure {D : LinClause (Fin 4 × Fin 3)}
    (h : D ∈ (linOfClause '' PHP 4 3)) : ∀ q ∈ D, q.1.card = 1 := by
  obtain ⟨C, _, rfl⟩ := h
  intro q hq
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.1 hq
  simp

end PEqualNP.Outside.L_pcx_118.Strip

namespace PEqualNP.Outside.L_pcx_119_compile
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

private theorem twoCompatible {R : Clause V} (no : ∃a,¬ClauseSat a R)
    {l m : Literal V} (hl : l∉R) (hm : m∉R) (ok : l.1=m.1 → l.2=m.2) :
    ∃a,¬ClauseSat a R ∧ a l.1=l.2 ∧ a m.1=m.2 := by
  obtain ⟨z,hz⟩:=no
  let a (i : V) := if i=l.1 then l.2 else if i=m.1 then m.2 else z i
  have la : a l.1=l.2 := by simp [a]
  have ma : a m.1=m.2 := by
    by_cases h : m.1=l.1
    · simp [a,h,ok h.symm]
    · simp [a,h]
  refine ⟨a,?_,la,ma⟩
  rintro ⟨i,hi,h⟩
  by_cases e : i.1=l.1
  · have f : i=l := Prod.ext e (by rw [←h,e,la])
    exact hl (f ▸ hi)
  by_cases e' : i.1=m.1
  · have f : i=m := Prod.ext e' (by rw [←h,e',ma])
    exact hm (f ▸ hi)
  exact hz ⟨i,hi,by simpa [a,e,e'] using h⟩

private theorem ordinaryWeak {C R : Clause V} (nt : ∃a,¬ClauseSat a R)
    (wk : ∀a,ClauseSat a C → ClauseSat a R) : C⊆R := by
  intro l hl
  by_contra miss
  obtain ⟨a,no,on,_⟩:=twoCompatible nt miss miss (fun _=>rfl)
  exact no (wk a ⟨l,hl,on⟩)

private theorem ordinaryPair {C D R : Clause V} (nt : ∃a,¬ClauseSat a R)
    (hr : ∀a,ClauseSat a C → ClauseSat a D → ClauseSat a R) :
    C⊆R ∨ D⊆R ∨ ∃T,T⊆R ∧ (IsResolvent C D T ∨ IsResolvent D C T) := by
  classical
  by_cases cs : C⊆R
  · exact Or.inl cs
  by_cases ds : D⊆R
  · exact Or.inr (Or.inl ds)
  right;right
  obtain ⟨l,lc,lr⟩:=Finset.not_subset.mp cs
  obtain ⟨m,md,mr⟩:=Finset.not_subset.mp ds
  have cross {i j : Literal V} (ic : i∈C) (jd : j∈D) (ir : i∉R) (jr : j∉R) :
      i.1=j.1 ∧ i.2≠j.2 := by
    by_contra! fail
    obtain ⟨a,no,ia,ja⟩:=twoCompatible nt ir jr fail
    exact no (hr a ⟨i,ic,ia⟩ ⟨j,jd,ja⟩)
  have ex:=cross lc md lr mr
  have cpart : C.erase l ⊆ R := by
    intro i hi
    obtain ⟨ne,ic⟩:=Finset.mem_erase.mp hi
    by_contra ir
    have f:=cross ic md ir mr
    apply ne
    apply Prod.ext (f.1.trans ex.1.symm)
    cases a:i.2 <;> cases b:l.2 <;> cases c:m.2 <;> simp_all
  have dpart : D.erase m ⊆ R := by
    intro i hi
    obtain ⟨ne,di⟩:=Finset.mem_erase.mp hi
    by_contra ir
    have f:=cross lc di lr ir
    apply ne
    apply Prod.ext (f.1.symm.trans ex.1)
    cases a:i.2 <;> cases b:l.2 <;> cases c:m.2 <;> simp_all
  refine ⟨C.erase l ∪ D.erase m,Finset.union_subset cpart dpart,?_⟩
  rcases l with ⟨v,b⟩;rcases m with ⟨w,d⟩
  change v=w ∧ b≠d at ex
  obtain ⟨rfl,hn⟩:=ex
  cases b <;> cases d <;> simp at hn
  · exact Or.inr ⟨v,md,lc,Finset.union_comm _ _⟩
  · exact Or.inl ⟨v,lc,md,rfl⟩

inductive Log (F : Set (LinClause V)) :
    List (LinClause V × LinClause V) → List (LinClause V) → Prop where
| nil : Log F [] []
| ax {W π C} : Log F W π → C∈F → Log F W (C::π)
| res {W π C D R} : Log F W π → C∈π → D∈π → IsLinResolvent C D R → Log F W (R::π)
| weak {W π C D} : Log F W π → C∈π → (∀a,LinClauseSat a C → LinClauseSat a D) →
    Log F ((C,D)::W) (D::π)

theorem hasLog {F : Set (LinClause V)} {π} (h : IsLinDerivation F π) : ∃W,Log F W π := by
  induction h with
  | nil => exact ⟨[],.nil⟩
  | ax _ ax ih => obtain ⟨W,ih⟩:=ih;exact ⟨W,.ax ih ax⟩
  | res _ c d r ih => obtain ⟨W,ih⟩:=ih;exact ⟨W,.res ih c d r⟩
  | weak _ c w ih => obtain ⟨W,ih⟩:=ih;exact ⟨_,.weak ih c w⟩

private def SatAll (R : Clause V) := ∀a,ClauseSat a R
private def Track (ρ : List (Clause V)) (R : Clause V) := SatAll R ∨ ∃T∈ρ,T⊆R
private theorem up {C D : Clause V} {a : V→Bool} (cd : C⊆D) :
    ClauseSat a C → ClauseSat a D := fun ⟨l,hl,hit⟩=>⟨l,cd hl,hit⟩

theorem compile {F : Set (Clause V)} {W π} (h : Log (linOfClause '' F) W π)
    (m : LinClause V→Clause V) (axes : ∀A∈F,m (linOfClause A)=A)
    (res : ∀C D R,IsLinResolvent C D R → ∀a,ClauseSat a (m C) → ClauseSat a (m D) → ClauseSat a (m R))
    (weakens : ∀p∈W,∀a,ClauseSat a (m p.1) → ClauseSat a (m p.2)) :
    ∃ρ, IsDerivation F ρ ∧ ρ.length+W.length≤π.length ∧ ∀A∈π,Track ρ (m A) := by
  classical
  induction h with
  | nil => exact ⟨[],.nil,by simp,by simp⟩
  | @ax W π Q _ ax ih =>
    obtain ⟨ρ,der,len,tr⟩:=ih weakens
    obtain ⟨P,fp,rfl⟩:=ax
    refine ⟨P::ρ,.ax der fp,by simp <;> omega,?_⟩
    intro A hA
    rcases List.mem_cons.mp hA with rfl|old
    · exact Or.inr ⟨P,List.mem_cons_self,by rw [axes _ fp]⟩
    · rcases tr _ old with t|⟨T,mem,sub⟩
      · exact Or.inl t
      · exact Or.inr ⟨T,List.mem_cons_of_mem _ mem,sub⟩
  | @weak W π C D _ cm _ ih =>
    obtain ⟨ρ,der,len,tr⟩:=ih (fun p hp=>weakens p (List.mem_cons_of_mem _ hp))
    refine ⟨ρ,der,by simp <;> omega,?_⟩
    intro A hA
    rcases List.mem_cons.mp hA with eq|old
    · subst A
      by_cases t : SatAll (m D)
      · exact Or.inl t
      have nt : ∃a,¬ClauseSat a (m D) := by simpa [SatAll] using t
      have w:=weakens (C,D) List.mem_cons_self
      rcases tr C cm with full|⟨T,tm,ts⟩
      · exact (t (fun a=>w a (full a))).elim
      · exact Or.inr ⟨T,tm,ordinaryWeak nt (fun a h=>w a (up ts h))⟩
    · exact tr _ old
  | @res W π C D R _ cm dm step ih =>
    obtain ⟨ρ,der,len,tr⟩:=ih weakens
    have semantic:=res C D R step
    suffices work : ∃σ,IsDerivation F σ ∧ σ.length≤ρ.length+1 ∧
        (∀T∈ρ,T∈σ) ∧ Track σ (m R) by
      obtain ⟨σ,sd,sl,inc,src⟩:=work
      refine ⟨σ,sd,by simp <;> omega,?_⟩
      intro A hA
      rcases List.mem_cons.mp hA with rfl|old
      · exact src
      · rcases tr _ old with t|⟨T,mem,sub⟩
        · exact Or.inl t
        · exact Or.inr ⟨T,inc _ mem,sub⟩
    have keep (q : Track ρ (m R)) : ∃σ,IsDerivation F σ ∧ σ.length≤ρ.length+1 ∧
        (∀T∈ρ,T∈σ) ∧ Track σ (m R) := ⟨ρ,der,by omega,fun _ h=>h,q⟩
    by_cases t : SatAll (m R)
    · exact keep (Or.inl t)
    have nt : ∃a,¬ClauseSat a (m R) := by simpa [SatAll] using t
    rcases tr C cm with cfull|⟨A,am,asub⟩ <;> rcases tr D dm with dfull|⟨B,bm,bsub⟩
    · exact (t (fun a=>semantic a (cfull a) (dfull a))).elim
    · exact keep (Or.inr ⟨B,bm,ordinaryWeak nt (fun a h=>semantic a (cfull a) (up bsub h))⟩)
    · exact keep (Or.inr ⟨A,am,ordinaryWeak nt (fun a h=>semantic a (up asub h) (dfull a))⟩)
    · rcases ordinaryPair nt (fun a ha hb => semantic a (up asub ha) (up bsub hb)) with s|s|⟨T,sub,rr⟩
      · exact keep (Or.inr ⟨A,am,s⟩)
      · exact keep (Or.inr ⟨B,bm,s⟩)
      · have td : IsDerivation F (T::ρ) := by
          rcases rr with rr|rr
          · exact .res der am bm rr
          · exact .res der bm am rr
        exact ⟨T::ρ,td,by simp,fun a h=>List.mem_cons_of_mem _ h,Or.inr ⟨T,List.mem_cons_self,sub⟩⟩

end PEqualNP.Outside.L_pcx_119_compile
namespace PEqualNP.Outside.L_pcx_119_image
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_119_compile
variable {V : Type} [DecidableEq V]

def exotic (q : LinEq V) : Prop := q.1.card≠1
abbrev extras (C : LinClause V) := C.filter (fun q=>q.1.card≠1)
def atoms (q : LinEq V) : Clause V := q.1.image (fun v=>(v,q.2))
def plainPart (C : LinClause V) : Clause V := (C.filter (fun q=>q.1.card=1)).biUnion atoms
def imageC (M : LinEq V→Clause V) (C : LinClause V) :=
  plainPart C ∪ (extras C).biUnion M
def Real (x : V→Bool) (C : LinClause V) : Prop := ∃q∈extras C,LinEqSat x q

theorem realParts (x : V→Bool) (C : LinClause V) :
    LinClauseSat x C ↔ ClauseSat x (plainPart C) ∨ Real x C := by
  have atom (q : LinEq V) (single : q.1.card=1) : LinEqSat x q ↔ ClauseSat x (atoms q) := by
    rcases q with ⟨s,b⟩
    obtain ⟨v,eq⟩:=Finset.card_eq_one.mp single
    change s={v} at eq
    subst s
    cases hx:x v <;> cases b <;> simp [atoms,LinEqSat,ClauseSat,Finset.filter_singleton,hx]
  constructor
  · rintro ⟨q,hq,on⟩
    by_cases one : q.1.card=1
    · obtain ⟨l,hl,hit⟩:=(atom q one).1 on
      exact Or.inl ⟨l,Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,one⟩,hl⟩,hit⟩
    · exact Or.inr ⟨q,Finset.mem_filter.mpr ⟨hq,one⟩,on⟩
  · rintro (⟨l,hl,lit⟩|⟨q,hq,on⟩)
    · obtain ⟨q,hq,ll⟩:=Finset.mem_biUnion.mp hl
      obtain ⟨mem,one⟩:=Finset.mem_filter.mp hq
      exact ⟨q,mem,(atom q one).2 ⟨l,ll,lit⟩⟩
    · exact ⟨q,(Finset.mem_filter.mp hq).1,on⟩

theorem imageParts (M : LinEq V→Clause V) (x : V→Bool) (C : LinClause V) :
    ClauseSat x (imageC M C) ↔ ClauseSat x (plainPart C) ∨ ∃q∈extras C,ClauseSat x (M q) := by
  unfold ClauseSat imageC
  simp only [Finset.mem_union,Finset.mem_biUnion]
  grind

theorem plainLift (C : Clause V) (M : LinEq V→Clause V) : imageC M (linOfClause C)=C := by
  ext l
  simp only [imageC,plainPart,extras,atoms,linOfClause,Finset.mem_union,Finset.mem_biUnion,
    Finset.mem_filter,Finset.mem_image,Finset.card_singleton]
  constructor
  · rintro (⟨q,⟨⟨l',hl,rfl⟩,_⟩,v,hh,rfl⟩|⟨q,⟨⟨l',hl,rfl⟩,hn⟩,_⟩)
    · have eq : v=l'.1 := Finset.mem_singleton.mp hh
      subst v
      exact hl
    · simp at hn
  · intro hl
    exact Or.inl ⟨({l.1},l.2),⟨⟨l,hl,rfl⟩,by simp⟩,l.1,by simp,rfl⟩

theorem imageEmpty (M : LinEq V→Clause V) : imageC M ∅=∅ := by
  simp [imageC,plainPart]

def DisjointSigns (M : LinEq V→Clause V) := ∀ (f : Finset V) x,
  ClauseSat x (M (f,false)) → ¬ClauseSat x (M (f,true))

def atomImage (M : LinEq V→Clause V) (q : LinEq V) :=
  if q.1.card=1 then atoms q else M q

theorem imageAtom (M : LinEq V→Clause V) (x : V→Bool) (C : LinClause V) :
    ClauseSat x (imageC M C) ↔ ∃q∈C,ClauseSat x (atomImage M q) := by
  rw [imageParts]
  unfold plainPart ClauseSat
  simp only [Finset.mem_biUnion,Finset.mem_filter]
  constructor
  · rintro (⟨l,⟨q,⟨m,one⟩,hl⟩,hit⟩|⟨q,⟨m,one⟩,l,hl,hit⟩)
    · exact ⟨q,m,l,by simpa [atomImage,one] using hl,hit⟩
    · exact ⟨q,m,l,by simpa [atomImage,one] using hl,hit⟩
  · rintro ⟨q,m,l,hl,hit⟩
    by_cases one:q.1.card=1
    · exact Or.inl ⟨l,⟨q,⟨m,one⟩,by simpa [atomImage,one] using hl⟩,hit⟩
    · exact Or.inr ⟨q,⟨m,one⟩,l,by simpa [atomImage,one] using hl,hit⟩

theorem validRes (M : LinEq V→Clause V) (ok : DisjointSigns M)
    (C D R : LinClause V) (hr : IsLinResolvent C D R) (x : V→Bool)
    (sc : ClauseSat x (imageC M C)) (sd : ClauseSat x (imageC M D)) :
    ClauseSat x (imageC M R) := by
  obtain ⟨f,lf,rf,rfl⟩:=hr
  obtain ⟨q,hq,on⟩:=(imageAtom M x C).1 sc
  obtain ⟨r,hr,on'⟩:=(imageAtom M x D).1 sd
  apply (imageAtom M x _).2
  by_cases eq:q=(f,false)
  · by_cases eq':r=(f,true)
    · subst q;subst r
      by_cases one : f.card=1
      · obtain ⟨v,rfl⟩:=Finset.card_eq_one.mp one
        simp [atomImage,atoms,ClauseSat] at on on'
        grind
      · exact (ok f x (by simpa [atomImage,one] using on) (by simpa [atomImage,one] using on')).elim
    · exact ⟨r,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨eq',hr⟩),on'⟩
  · exact ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hq⟩),on⟩

def AllEarlier (W : List (LinClause V × LinClause V)) (C : LinClause V) :=
  ∀q∈extras C,∃a∈W,q∈extras a.2

inductive Ordered : List (LinClause V × LinClause V)→Prop where
| nil : Ordered []
| cons {P D W} : Ordered W → AllEarlier W P → Ordered ((P,D)::W)

theorem history {F : Set (Clause V)} {W π} (h : Log (linOfClause '' F) W π) :
    Ordered W ∧ ∀C∈π,AllEarlier W C := by
  induction h with
  | nil => exact ⟨.nil,by simp⟩
  | ax _ ax ih =>
    refine ⟨ih.1,?_⟩
    intro C hc
    rcases List.mem_cons.mp hc with rfl|old
    · obtain ⟨A,_,rfl⟩:=ax
      intro q hq
      obtain ⟨mem,non⟩:=Finset.mem_filter.mp hq
      obtain ⟨l,_,rfl⟩:=Finset.mem_image.mp mem
      simp at non
    · exact ih.2 _ old
  | res _ cm dm rr ih =>
    refine ⟨ih.1,?_⟩
    intro A ha
    rcases List.mem_cons.mp ha with rfl|old
    · obtain ⟨f,_,_,rfl⟩:=rr
      intro q hq
      obtain ⟨mem,non⟩:=Finset.mem_filter.mp hq
      rcases Finset.mem_union.mp mem with l|r
      · exact ih.2 _ cm q (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase l,non⟩)
      · exact ih.2 _ dm q (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase r,non⟩)
    · exact ih.2 _ old
  | weak _ cm _ ih =>
    refine ⟨.cons ih.1 (ih.2 _ cm),?_⟩
    intro A ha q hq
    rcases List.mem_cons.mp ha with rfl|old
    · exact ⟨_,List.mem_cons_self,hq⟩
    · obtain ⟨a,am,aq⟩:=ih.2 _ old q hq
      exact ⟨a,List.mem_cons_of_mem _ am,aq⟩

end PEqualNP.Outside.L_pcx_119_image

namespace PEqualNP.Outside.L_pcx_119_analysis
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

def Exception (P A : Clause V) (x : V→Bool) := ClauseSat x P ∧ ¬ClauseSat x A

def flip (x : V→Bool) (v : V) (i : V) := if i=v then !(x i) else x i

theorem opposite {x : V→Bool} {f : Finset V} {v : V} (hv : v∈f) (b : Bool) :
    LinEqSat (flip x v) (f,b) ↔ ¬LinEqSat x (f,b) := by
  let S := (f.erase v).filter (fun i=>x i=true)
  have nv : v∉S := by simp [S]
  have h0 : f.filter (fun i=>x i=true) = (if x v then insert v S else S) := by
    ext i
    by_cases he : i=v
    · subst i
      cases hx : x v <;> simp [hx,hv,S]
    · cases hx : x v <;> simp [hx,S,he]
  have h1 : f.filter (fun i=>flip x v i=true) = (if x v then S else insert v S) := by
    ext i
    by_cases he : i=v
    · subst i
      cases hx : x v <;> simp [hx,hv,S,flip]
    · cases hx : x v <;> simp [hx,S,he,flip]
  unfold LinEqSat
  change (Odd (f.filter (fun i=>flip x v i=true)).card ↔ b=true) ↔
    ¬(Odd (f.filter (fun i=>x i=true)).card ↔ b=true)
  rw [h0,h1]
  cases xx : x v <;> cases b <;> simp [xx,Finset.card_insert_of_notMem nv,Nat.odd_iff] <;> omega

private theorem flippedValue {x y : V→Bool} {v : V} (ne : x v≠y v) : flip x v v=y v := by
  unfold flip
  cases hx:x v <;> cases hy:y v <;> simp_all

private theorem guard {A : Clause V} {x y : V→Bool} {v : V} (ne : x v≠y v)
    (hx : ¬ClauseSat x A) (hy : ¬ClauseSat y A) : ¬ClauseSat (flip x v) A := by
  rintro ⟨l,hl,lit⟩
  by_cases eq : l.1=v
  · have haveY : y l.1=l.2 := by rwa [eq,flippedValue ne,←eq] at lit
    exact hy ⟨l,hl,haveY⟩
  · exact hx ⟨l,hl,by simpa [flip,eq] using lit⟩

theorem exceptionCoordinate {P A : Clause V} {f : Finset V} {b : Bool}
    (side : ∀x,Exception P A x → LinEqSat x (f,b)) {v : V} (hv : v∈f)
    {x y : V→Bool} (hx : Exception P A x) (hy : Exception P A y) : x v=y v := by
  by_contra ne
  have failure {a d : V→Bool} (ha : Exception P A a) (hd : Exception P A d)
      (dif : a v≠d v) : ¬ClauseSat (flip a v) P := by
    intro wins
    exact ((opposite hv b).1 (side _ ⟨wins,guard dif ha.2 hd.2⟩)) (side _ ha)
  have fx := failure hx hy ne
  have fy := failure hy hx (Ne.symm ne)
  obtain ⟨l,hl,lit⟩ := hy.1
  have same : l.1=v := by
    by_contra nn
    exact fy ⟨l,hl,by simpa [flip,nn] using lit⟩
  exact fx ⟨l,hl,by rw [same,flippedValue ne,←same];exact lit⟩

def RawTest (t : (V→Bool)→Bool) :=
  (∃ b : Bool,t=fun _=>b) ∨ ∃(v : V)(b : Bool),t=fun x=>decide (x v=b)

theorem separator {P A Q B : Clause V} {f : Finset V}
    (left : ∀x,Exception P A x → LinEqSat x (f,false))
    (right : ∀x,Exception Q B x → LinEqSat x (f,true)) :
    ∃t : (V→Bool)→Bool, RawTest t ∧
      (∀x,Exception P A x → t x=false) ∧ ∀x,Exception Q B x → t x=true := by
  classical
  by_cases l : ∃x,Exception P A x
  · obtain ⟨a,ha⟩:=l
    by_cases r : ∃x,Exception Q B x
    · obtain ⟨d,hd⟩:=r
      have diff : ∃v∈f,a v≠d v := by
        by_contra! eq
        have fs : f.filter (fun i=>a i=true)=f.filter (fun i=>d i=true) := by
          ext i
          by_cases hi : i∈f
          · simp [hi,eq i hi]
          · simp [hi]
        have h0:=left a ha
        have h1:=right d hd
        unfold LinEqSat at h0 h1
        simp only [Bool.false_eq_true,iff_false,iff_true] at h0 h1
        exact h0 (fs ▸ h1)
      obtain ⟨v,hv,ne⟩:=diff
      refine ⟨fun x=>decide (x v=d v),Or.inr ⟨v,d v,rfl⟩,?_,?_⟩
      · intro x hx
        simp [exceptionCoordinate left hv hx ha,ne]
      · intro x hx
        simp [exceptionCoordinate right hv hx hd]
    · exact ⟨fun _=>false,Or.inl ⟨false,rfl⟩,fun _ _=>rfl,fun x hx=>False.elim (r ⟨x,hx⟩)⟩
  · exact ⟨fun _=>true,Or.inl ⟨true,rfl⟩,fun x hx=>False.elim (l ⟨x,hx⟩),fun _ _=>rfl⟩

end PEqualNP.Outside.L_pcx_119_analysis
namespace PEqualNP.Outside.L_pcx_119_image
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_119_analysis PEqualNP.Outside.L_pcx_119_compile
variable {V : Type} [DecidableEq V]

def yesC (v : V) : Clause V := {(v,true),(v,false)}
private theorem topYes (v : V) (x : V→Bool) : ClauseSat x (yesC v) := by
  cases hx:x v
  · exact ⟨(v,false),by simp [yesC],hx⟩
  · exact ⟨(v,true),by simp [yesC],hx⟩

private theorem noEmpty (x : V→Bool) : ¬ClauseSat x (∅ : Clause V) := by simp [ClauseSat]
private theorem whenPlain {C : LinClause V} (k : extras C=∅) (x : V→Bool) :
    LinClauseSat x C ↔ ClauseSat x (plainPart C) := by simp [realParts,Real,k]
private theorem imagePlain {C : LinClause V} (k : extras C=∅) (M : LinEq V→Clause V) (x : V→Bool) :
    ClauseSat x (imageC M C) ↔ ClauseSat x (plainPart C) := by simp [imageParts,k]

private def compatible (s : Finset (LinEq V)) := ∀f,(f,false)∈s → (f,true)∉s
private def oppositeEq (d e : LinEq V) := d.1=e.1 ∧ d.2≠e.2
private def chosen (s : Finset (LinEq V)) (A : Clause V) (q : LinEq V) : Clause V :=
  if q∈s then A else ∅
private theorem chosenDisj {s : Finset (LinEq V)} (cs : compatible s) (A : Clause V) :
    DisjointSigns (chosen s A) := by
  intro f x hl hr
  by_cases l : (f,false)∈s
  · have r:=cs f l
    exact noEmpty x (by simpa [chosen,r] using hr)
  · exact noEmpty x (by simpa [chosen,l] using hl)
private theorem chosenGood (s : Finset (LinEq V)) (v : V) {q : LinEq V} {D : LinClause V}
    (hq : q∈s) (hd : q∈extras D) (x : V→Bool) : ClauseSat x (imageC (chosen s (yesC v)) D) := by
  apply (imageParts _ _ _).2
  exact Or.inr ⟨q,hd,by simpa [chosen,hq] using topYes v x⟩
private theorem oneCompatible (q : LinEq V) : compatible {q} := by
  intro f a b
  simp only [Finset.mem_singleton] at a b
  have := congrArg Prod.snd (a.trans b.symm)
  contradiction
private theorem pairCompatible {d e : LinEq V} (h : ¬oppositeEq d e) : compatible {d,e} := by
  intro f a b
  simp only [Finset.mem_insert,Finset.mem_singleton] at a b
  rcases a with eq|eq <;> rcases b with eq'|eq'
  · have impossible := congrArg Prod.snd (eq.trans eq'.symm)
    contradiction
  · apply h
    rw [←eq,←eq']
    exact ⟨rfl,by intro k; cases k⟩
  · apply h
    rw [←eq,←eq']
    exact ⟨rfl,by intro k; cases k⟩
  · have impossible := congrArg Prod.snd (eq.trans eq'.symm)
    contradiction

abbrev RealWeak (P D : LinClause V) := ∀x,LinClauseSat x P → LinClauseSat x D
abbrev ImageWeak (M : LinEq V→Clause V) (P D : LinClause V) :=
  ∀x,ClauseSat x (imageC M P) → ClauseSat x (imageC M D)

private theorem binaryParity {f : Finset V} {b : Bool} (x : V→Bool) :
    ¬LinEqSat x (f,!b) ↔ LinEqSat x (f,b) := by cases b <;> simp [LinEqSat]

private theorem concrete (v0 : V) {t : (V→Bool)→Bool} (ht : RawTest t) :
    ∃G : Bool→Clause V,∀s x,ClauseSat x (G s) ↔ t x=s := by
  rcases ht with ⟨b,rfl⟩|⟨v,b,rfl⟩
  · refine ⟨fun s=>if b=s then yesC v0 else ∅,?_⟩
    intro s x
    by_cases h:b=s <;> simp [h,topYes,noEmpty]
  · refine ⟨fun s=>{(v,if s then b else !b)},?_⟩
    intro s x
    cases s <;> cases b <;> cases hv:x v <;> simp [ClauseSat,hv]

private theorem signedSep {P A Q B : Clause V} {f : Finset V} {b : Bool}
    (l : ∀x,Exception P A x → LinEqSat x (f,b))
    (r : ∀x,Exception Q B x → LinEqSat x (f,!b)) :
    ∃t,RawTest t ∧ (∀x,Exception P A x → t x=b) ∧ ∀x,Exception Q B x → t x= !b := by
  cases b
  · exact separator l r
  · obtain ⟨t,g,h0,h1⟩:=separator r l
    exact ⟨t,g,h1,h0⟩

private theorem singlePair (v0 : V) {P D Q E : LinClause V} {f : Finset V} {b : Bool}
    (p0 : extras P=∅) (ed : extras D={(f,b)}) (ee : extras E={(f,!b)})
    (qsub : extras Q ⊆ extras D) (pd : RealWeak P D) (qe : RealWeak Q E) :
    ∃M,DisjointSigns M ∧ ImageWeak M P D ∧ ImageWeak M Q E := by
  classical
  let B := if (f,b)∈extras Q then yesC v0 else plainPart Q
  have l (x : V→Bool) (hx : Exception (plainPart P) (plainPart D) x) : LinEqSat x (f,b) := by
    obtain h|h:=(realParts x D).1 (pd x ((whenPlain p0 x).2 hx.1))
    · exact (hx.2 h).elim
    · simpa [Real,ed] using h
  have r (x : V→Bool) (hx : Exception B (plainPart E) x) : LinEqSat x (f,!b) := by
    by_contra fail
    have old:LinClauseSat x Q := by
      apply (realParts _ _).2
      by_cases has : (f,b)∈extras Q
      · exact Or.inr ⟨_,has,(binaryParity x).1 fail⟩
      · exact Or.inl (by simpa [B,has] using hx.1)
    obtain yes|yes:=(realParts x E).1 (qe x old)
    · exact hx.2 yes
    · exact fail (by simpa [Real,ee] using yes)
  obtain ⟨t,ht,tl,tr⟩:=signedSep l r
  obtain ⟨G,gg⟩:=concrete v0 ht
  let M (q : LinEq V) : Clause V := if q.1=f then G q.2 else ∅
  have test (s : Bool) (x : V→Bool) : ClauseSat x (M (f,s)) ↔ t x=s := by simpa [M] using gg s x
  refine ⟨M,?_,?_,?_⟩
  · intro k x a c
    by_cases h:k=f
    · subst k
      have := ((test _ x).1 a).symm.trans ((test _ x).1 c)
      contradiction
    · exact noEmpty x (by simpa [M,h] using a)
  · intro x xp
    apply (imageParts _ _ _).2
    by_cases yes : ClauseSat x (plainPart D)
    · exact Or.inl yes
    · exact Or.inr ⟨(f,b),by simp [ed],(test b x).2 (tl x ⟨(imagePlain p0 M x).1 xp,yes⟩)⟩
  · intro x xq
    apply (imageParts _ _ _).2
    by_cases yes : ClauseSat x (plainPart E)
    · exact Or.inl yes
    · have active : ClauseSat x B := by
        by_cases has : (f,b)∈extras Q
        · simpa [B,has] using topYes v0 x
        · obtain old|⟨q,hq,_⟩:=(imageParts _ _ _).1 xq
          · simpa [B,has] using old
          · have eq : q=(f,b) := by simpa [ed] using qsub hq
            exact (has (eq ▸ hq)).elim
      exact Or.inr ⟨(f,!b),by simp [ee],(test _ _).2 (tr x ⟨active,yes⟩)⟩

theorem twoImages (v0 : V) {P D Q E : LinClause V} (p0 : extras P=∅)
    (qsub : extras Q⊆extras D) (pd : RealWeak P D) (qe : RealWeak Q E) :
    ∃M,DisjointSigns M ∧ ImageWeak M P D ∧ ImageWeak M Q E := by
  classical
  by_cases dnon : (extras D).Nonempty
  · obtain ⟨d,dd⟩:=dnon
    by_cases enon : (extras E).Nonempty
    · obtain ⟨e,ee⟩:=enon
      by_cases pair : ∃q∈extras D,∃r∈extras E,¬oppositeEq q r
      · obtain ⟨q,qd,r,re,ok⟩:=pair
        exact ⟨chosen {q,r} (yesC v0),chosenDisj (pairCompatible ok) _,
          fun x _=>chosenGood {q,r} v0 (by simp) qd x,
          fun x _=>chosenGood {q,r} v0 (by simp) re x⟩
      · push_neg at pair
        have op:=pair d dd e ee
        have oe : e=(d.1,!d.2) := by
          apply Prod.ext
          · exact op.1.symm
          change e.2= !d.2
          cases hd:d.2 <;> cases he:e.2 <;> simp_all [oppositeEq]
        have ds : extras D={d} := by
          ext q
          simp only [Finset.mem_singleton]
          constructor
          · intro hq
            have h:=pair q hq e ee
            apply Prod.ext (h.1.trans op.1.symm)
            cases h1:q.2 <;> cases h2:d.2 <;> cases h3:e.2 <;> simp_all [oppositeEq]
          · rintro rfl;exact dd
        have es : extras E={e} := by
          ext q
          simp only [Finset.mem_singleton]
          constructor
          · intro hq
            have h:=pair d dd q hq
            apply Prod.ext (h.1.symm.trans op.1)
            cases h1:q.2 <;> cases h2:d.2 <;> cases h3:e.2 <;> simp_all [oppositeEq]
          · rintro rfl;exact ee
        exact singlePair v0 p0 ds (es.trans (congrArg _ oe)) qsub pd qe
    · have ez:extras E=∅ := Finset.not_nonempty_iff_eq_empty.mp enon
      by_cases missing : ∃q∈extras D,q∉extras Q
      · obtain ⟨q,qd,qn⟩:=missing
        let M:=chosen {q} (yesC v0)
        refine ⟨M,chosenDisj (oneCompatible q) _,fun x _=>chosenGood {q} v0 (by simp) qd x,?_⟩
        intro x xq
        apply (imagePlain ez M x).2
        apply (whenPlain ez x).1
        apply qe x
        apply (realParts _ _).2
        rcases (imageParts _ _ _).1 xq with h|⟨i,iq,on⟩
        · exact Or.inl h
        · have ne:i≠q := fun eq=>qn (eq ▸ iq)
          exact (noEmpty x (by simpa [M,chosen,ne] using on)).elim
      · push_neg at missing
        have transfer (x : V→Bool) {q : LinEq V} (qd : q∈extras D) (on : LinEqSat x q) :
            ClauseSat x (plainPart E) :=
          (whenPlain ez x).1 (qe x ((realParts x Q).2 (Or.inr ⟨q,missing q qd,on⟩)))
        by_cases clean : compatible (extras D)
        · let M:=chosen (extras D) (plainPart E)
          refine ⟨M,chosenDisj clean _,?_,?_⟩
          · intro x xp
            apply (imageParts _ _ _).2
            rcases (realParts _ _).1 (pd x ((whenPlain p0 x).2 ((imagePlain p0 M x).1 xp))) with h|⟨q,dq,on⟩
            · exact Or.inl h
            · exact Or.inr ⟨q,dq,by simpa [M,chosen,dq] using transfer x dq on⟩
          · intro x xq
            apply (imagePlain ez M x).2
            obtain p|⟨q,iq,on⟩:=(imageParts _ _ _).1 xq
            · exact (whenPlain ez x).1 (qe x ((realParts x Q).2 (Or.inl p)))
            · simpa [M,chosen,qsub iq] using on
        · have clash : ∃f,(f,false)∈extras D ∧ (f,true)∈extras D := by
            unfold compatible at clean
            push_neg at clean
            exact clean
          obtain ⟨f,h0,h1⟩:=clash
          refine ⟨chosen {d} (yesC v0),chosenDisj (oneCompatible d) _,
            fun x _=>chosenGood {d} v0 (by simp) dd x,?_⟩
          intro x _
          apply (imagePlain ez _ x).2
          by_cases pos:LinEqSat x (f,true)
          · exact transfer x h1 pos
          · exact transfer x h0 ((binaryParity (b:=false) x).1 pos)
  · have dz : extras D=∅ := Finset.not_nonempty_iff_eq_empty.mp dnon
    have qz : extras Q=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q h=>by simpa [dz] using qsub h)
    have first (M : LinEq V→Clause V) : ImageWeak M P D :=
      fun x h=>(imagePlain dz M x).2 ((whenPlain dz x).1 (pd x ((whenPlain p0 x).2 ((imagePlain p0 M x).1 h))))
    by_cases enon:(extras E).Nonempty
    · obtain ⟨e,ee⟩:=enon
      exact ⟨chosen {e} (yesC v0),chosenDisj (oneCompatible e) _,first _,
        fun x _=>chosenGood {e} v0 (by simp) ee x⟩
    · have ez : extras E=∅ := Finset.not_nonempty_iff_eq_empty.mp enon
      let M : LinEq V→Clause V := fun _=>∅
      exact ⟨M,fun _ x h=>False.elim (noEmpty x h),first M,
        fun x h=>(imagePlain ez M x).2 ((whenPlain ez x).1 (qe x ((whenPlain qz x).2 ((imagePlain qz M x).1 h))))⟩

end PEqualNP.Outside.L_pcx_119_image
namespace PEqualNP.Outside.L_pcx_119_image
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_119_compile
variable {V : Type} [DecidableEq V]

private theorem realLog {F : Set (LinClause V)} {W π} (h : Log F W π) :
    ∀p∈W,RealWeak p.1 p.2 := by
  induction h with
  | nil => simp
  | ax _ _ ih => exact ih
  | res _ _ _ _ ih => exact ih
  | weak _ _ wk ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|old
    · exact wk
    · exact ih _ old

private theorem tailOrder {p : LinClause V × LinClause V} {W} (ok : Ordered (p::W)) :
    Ordered W ∧ AllEarlier W p.1 := by cases ok;constructor <;> assumption
private theorem noPrior {P : LinClause V} (h : AllEarlier [] P) : extras P=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  simpa using h q hq

theorem twoWeakRefutation (v0 : V) {F : Set (Clause V)} {W π}
    (h : Log (linOfClause '' F) W π) (few : W.length≤2) (empty : (∅ : LinClause V)∈π) :
    ∃ρ, IsRefutation F ρ ∧ ρ.length+W.length≤π.length := by
  classical
  have ordered := (history h).1
  have wk := realLog h
  have maps : ∃M : LinEq V→Clause V,DisjointSigns M ∧ ∀p∈W, ImageWeak M p.1 p.2 := by
    rcases W with _|⟨⟨Q,E⟩,W⟩
    · exact ⟨fun _=>∅,fun _ x h=>False.elim (by simpa [ClauseSat] using h),by simp⟩
    rcases W with _|⟨⟨P,D⟩,W⟩
    · have q0:=noPrior (tailOrder ordered).2
      have ee : extras (∅ : LinClause V)=∅ := by simp [extras]
      obtain ⟨M,ok,_,valid⟩:=twoImages v0 (P:=∅) (D:=∅) ee (by rw [q0,ee]) (fun _ a=>a) (wk (Q,E) (by simp))
      refine ⟨M,ok,?_⟩
      intro p hp
      have eq:p=(Q,E) := by simpa using hp
      exact eq ▸ valid
    have emptyW : W=[] := by
      have sz : W.length=0 := by
        change W.length+1+1≤2 at few
        omega
      exact List.length_eq_zero_iff.mp sz
    subst W
    have qprior := (tailOrder ordered).2
    have p0 := noPrior (tailOrder (tailOrder ordered).1).2
    have qd : extras Q⊆extras D := by
      intro q hq
      simpa using qprior q hq
    obtain ⟨M,ok,vp,vq⟩:=twoImages v0 p0 qd (wk (P,D) (by simp)) (wk (Q,E) (by simp))
    refine ⟨M,ok,?_⟩
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact vq
    · exact vp
  obtain ⟨M,disj,weakens⟩:=maps
  obtain ⟨ρ,der,len,track⟩:=compile h (imageC M) (fun A _=>plainLift A M) (validRes M disj) weakens
  refine ⟨ρ,⟨der,?_⟩,len⟩
  have tr:=track ∅ empty
  rw [imageEmpty] at tr
  rcases tr with t|⟨C,mem,sub⟩
  · exact False.elim (by simpa [ClauseSat] using t (fun _=>false))
  · have eq : C=∅ := Finset.Subset.antisymm sub (Finset.empty_subset _)
    exact eq ▸ mem

end PEqualNP.Outside.L_pcx_119_image
namespace PEqualNP.Outside.PhpLiveLog
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_118.Graph PEqualNP.Outside.L_pcx_119_compile
variable {V : Type} [DecidableEq V]

/-- Read precisely the live antecedents in their original chronological order.
Every emitted weakening records a different live unary entry. -/
theorem livePrefix {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule F C P i) (n : Nat) (nr : n ≤ r+1) :
    ∃ (W : List (LinClause V × LinClause V)) (L : List (LinClause V)) (charged : Finset Nat),
      Log F W L ∧ L.length ≤ n ∧ W.length = charged.card ∧
      (∀ j ∈ charged, j < n ∧ j ∈ WithArity P r 1) ∧
      ∀ j < n, j ∈ Live P r → C j ∈ L := by
  classical
  induction n with
  | zero => exact ⟨[],[],∅,.nil,by simp,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨W,L,S,log,len,paid,owned,haveLine⟩ := ih (by omega)
    have old (j : Nat) (hj : j ∈ S) : j<n+1 ∧ j ∈ WithArity P r 1 :=
      ⟨by have := (owned j hj).1; omega,(owned j hj).2⟩
    by_cases live : n ∈ Live P r
    · have out (j : Nat) (jn : j < n+1) (jl : j ∈ Live P r) : C j ∈ C n :: L := by
        by_cases eqn : j=n
        · simp [eqn]
        · exact List.mem_cons_of_mem _ (haveLine j (by omega) jl)
      have sz : (C n :: L).length ≤ n+1 := by simpa using Nat.succ_le_succ len
      rcases rules n (by omega) with ax | wk | res
      · exact ⟨W,C n::L,S,.ax log ax.2,sz,paid,old,out⟩
      · obtain ⟨j,jn,par,infer⟩ := wk
        have jlive := live_closed rules live (show Edge P n j by simp [Edge,par])
        have nj : n ∉ S := fun hm => (Nat.lt_irrefl n) (owned n hm).1
        have ownn : n ∈ WithArity P r 1 := Finset.mem_filter.mpr ⟨live,by simp [par]⟩
        refine ⟨(C j,C n)::W,C n::L,insert n S,.weak log (haveLine j jn jlive) infer,sz,?_,?_,out⟩
        · simp [nj,paid]
        · intro i hi
          rcases Finset.mem_insert.mp hi with eq | mem
          · subst i
            exact ⟨by omega,ownn⟩
          · exact old i mem
      · obtain ⟨j,jn,k,kn,par,infer⟩ := res
        have jl := live_closed rules live (show Edge P n j by simp [Edge,par])
        have kl := live_closed rules live (show Edge P n k by simp [Edge,par])
        exact ⟨W,C n::L,S,.res log (haveLine j jn jl) (haveLine k kn kl) infer,sz,paid,old,out⟩
    · refine ⟨W,L,S,log,by omega,paid,old,?_⟩
      intro j small jl
      have ne : j ≠ n := fun eq => live (eq ▸ jl)
      exact haveLine j (by omega) jl

theorem refutationLog {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule F C P i) (empty : C r = ∅) :
    ∃ W L, Log F W L ∧ (∅ : LinClause V) ∈ L ∧ L.length ≤ r+1 ∧ W.length ≤ (WithArity P r 1).card := by
  classical
  obtain ⟨W,L,S,log,len,paid,own,mem⟩ := livePrefix rules (r+1) le_rfl
  exact ⟨W,L,log,empty ▸ mem r (by omega) ((live_iff rules).2 .refl),len,
    paid.trans_le (Finset.card_le_card (fun i hi => (own i hi).2))⟩
end PEqualNP.Outside.PhpLiveLog
namespace PEqualNP.Outside.PhpLiveLog
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_118.Graph PEqualNP.Outside.L_pcx_118.Strip
open PEqualNP.Outside.L_pcx_119_image
theorem threePaid {C : ClauseMap (Fin 4 × Fin 3)} {P : Parents} {r : Nat}
    (rules : ∀ i ≤ r, Rule (linOfClause '' PHP 4 3) C P i)
    (useful : ∀ i ≤ r, ∃ a, FalseAt C a i) (root : ∀ a, FalseAt C a r)
    (short : r+1 ≤ 51) : 3 ≤ (WithArity P r 1).card := by
  by_contra! few
  have ss := strip_rules rules useful (fun _ h => php_pure h)
  obtain ⟨W,L,log,hasEmpty,price,bill⟩ := refutationLog ss (strip_false root)
  obtain ⟨ρ,refutes,bound⟩ := twoWeakRefutation ((0,0) : Fin 4 × Fin 3) log (by omega) hasEmpty
  exact PEqualNP.Outside.L_pcx_150 ⟨ρ,refutes,by omega⟩
end PEqualNP.Outside.PhpLiveLog
namespace PEqualNP.Outside.L_pcx_120.Oldest
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_118.Linear PEqualNP.Outside.L_pcx_118.Graph
open PEqualNP.Outside.L_pcx_118.Bridge PEqualNP.Outside.L_pcx_120_owner
theorem fiveActualSites (π : List (LinClause V)) (proof : IsLinRefutation (PHP 4 3) π) (short : π.length ≤ 51) :
    ∃ (C : ClauseMap V) (P : Parents) (r : Nat) (own : Leaf P r → Nat) (ix : Leaf P r → Fin 22)
      (f : Nat), 3 ≤ (WithArity P r 1).card ∧ (properSites P r).card + 46 ≤ π.length ∧
      (∀ k, own k ≠ r → own k ∈ properSites P r) ∧ Function.Injective ix ∧ f < 4096 ∧ f ≠ 0 ∧
      (∀ k, C k.val = physicalAx (ix k)) ∧
      (∀ k, own k ∈ Live P r ∧ Stop P r (own k) ∧ own k ≤ r) ∧
      (∀ u ∈ Live P r, Stop P r u → u < r →
        (∃ m : Nat, ∃ b : Bool, m < 4096 ∧ m ≠ 0 ∧ ∀ x, FalseAt C (assignment x) u → parity x m=b) ∧
        Later (earlier ix own u) (onSite ix own u) (fun x => FalseAt C (assignment x) u) ∧
        (∀ x, FalseAt C (assignment x) u → AnyOn (onSite ix own u) (labels x) ∨
          ∃ k : Leaf P r, (ix k).val+1∈labels x ∧ own k<u ∧ FalseAt C (assignment x) (own k))) ∧
      ∀ x, ∃ k : Leaf P r, (ix k).val+1 ∈ labels x ∧
        ((own k=r ∧ ∀ y, onlyRaw (ix k) y → parity x f=parity y f) ∨
        (own k ≠ r ∧ FalseAt C (assignment x) (own k))) := by
  classical
  obtain ⟨xs,der,nd,sublist,mem⟩ := derivation_dedup proof.1
  have empty : ∅∈xs.filter useful := List.mem_filter.2
    ⟨(mem _).1 proof.2,(useful_spec _).2 ⟨fun _ => false, by simp [LinClauseSat]⟩⟩
  obtain ⟨C,P,graph⟩ := build_graph (prune_taut der)
  obtain ⟨r,hr,bottom,prev,c,_,d,_,ne,parents,f,fnz,mark⟩ := first_false graph empty php_sat
  have rules : ∀ i≤r, Rule (linOfClause '' PHP 4 3) C P i := fun i hi => graph.1 i (hi.trans_lt hr)
  have size := actual_leaves rules bottom hr (encoded_injective graph (nd.filter _))
  obtain ⟨own,index,grid,inj,home,all⟩ := layers rules bottom size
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
  have gridBad (x : Nat) (k : Leaf P r) :
      FalseAt C (assignment x) k.val ↔ (index k).val+1 ∈ labels x := by
    simpa only [FalseAt,grid] using grid_false x (index k)
  have cell (k : Leaf P r) : own k ≤ r :=
    walk_le (bounded_edge rules) ((live_iff rules).1 (home k).1)
  have livePrice : (Live P r).card ≤ 51 :=
    (live_card_le _ _).trans ((Nat.succ_le_of_lt hr).trans
      ((List.length_filter_le _ _).trans (sublist.length_le.trans short)))
  have price := arity_count rules
  rw [size] at price
  have sites := stopPrice P r
  have maxr : r+1 ≤ π.length :=
    (Nat.succ_le_of_lt hr).trans ((List.length_filter_le _ _).trans sublist.length_le)
  have three := PEqualNP.Outside.PhpLiveLog.threePaid rules
    (fun i hi => encoded_useful graph (hi.trans_lt hr)) bottom (maxr.trans short)
  have realPrice := (live_card_le P r).trans maxr
  have budget : (properSites P r).card + 46 ≤ π.length := by omega
  have proper (k : Leaf P r) (off : own k ≠ r) : own k∈properSites P r := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨off,(home k).1⟩,(home k).2.1.resolve_left off⟩
  refine ⟨C,P,r,own,index,formMask f,three,budget,proper,inj,mask_lt _,mask_nz (Finset.nonempty_iff_ne_empty.mpr fnz),grid,
    fun k => ⟨(home k).1,(home k).2.1,cell k⟩,?_,?_⟩
  · intro u hu stop lt
    exact ⟨constForm (prev u lt) (encoded_useful graph (lt.trans hr)),
      (all u hu stop (prev u lt) (encoded_useful graph (lt.trans hr))).2⟩
  · intro x
    by_cases ok : ∃ k : Leaf P r, (index k).val+1∈labels x ∧ own k=r ∧
        ∀ y, onlyRaw (index k) y → parity x (formMask f)=parity y (formMask f)
    · obtain ⟨k,h,e,t⟩ := ok
      exact ⟨k,h,Or.inl ⟨e,t⟩⟩
    · let pt (a : V → Bool) (k : Leaf P r) := ∃ y, onlyRaw (index k) y ∧ a=assignment y
      have privateOnly (a) (k : Leaf P r) (h : pt a k) (j : Leaf P r)
          (bad : FalseAt C a j.val) : j=k := by
        obtain ⟨y,inside,rfl⟩ := h
        have eq := inside _ ((gridBad y j).1 bad)
        exact inj (Fin.ext (by omega))
      have blocked (k : Leaf P r) (bad : FalseAt C (assignment x) k.val) (off : own k=r) :
          ∃ a, pt a k ∧ side (assignment x) ≠ side a := by
        have h : ¬∀ y, onlyRaw (index k) y → parity x (formMask f)=parity y (formMask f) :=
          fun w => ok ⟨k,(gridBad x k).1 bad,off,w⟩
        push_neg at h
        obtain ⟨y,hy,hp⟩ := h
        refine ⟨assignment y,⟨y,hy,rfl⟩,?_⟩
        change decide (Odd _) ≠ decide (Odd _)
        rwa [← parity_form, ← parity_form]
      obtain ⟨k,bad,off,ff⟩ := rootCoverage rules rc rd ne (fun k : Leaf P r => k.val) own
        (fun k => (home k).2.2) side (fun a k => FalseAt C a k.val) pt privateOnly marked route
        (assignment x) blocked
      exact ⟨k,(gridBad x k).1 bad,Or.inr ⟨off,ff⟩⟩
end PEqualNP.Outside.L_pcx_120.Oldest

namespace PEqualNP.Outside.L_pcx_120.Oldest
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_118.Linear PEqualNP.Outside.L_pcx_118.Graph
open PEqualNP.Outside.L_pcx_120_owner

structure LabelPair (f m n : Nat) (s t : Bool) (owner : Fin 22 → Nat) : Prop where
  covered : ∀ x, ∃ i : Fin 22, i.val+1 ∈ labels x ∧
    ((owner i=0 ∧ ∀ y, onlyRaw i y → parity x f = parity y f) ∨
     (owner i=1 ∧ parity x m=s ∧ ∀ y, onlyRaw i y → parity y m=s) ∨
     (owner i=2 ∧ parity x n=t ∧ ∀ y, onlyRaw i y → parity y n=t))

private theorem two_names {α : Type} (l : List α) (d : α) (h : l.length ≤ 2) :
    ∀ x ∈ l, x = l.getD 0 d ∨ x = l.getD 1 d := by
  cases l with
  | nil => simp
  | cons a l =>
    cases l with
    | nil => simp
    | cons b l =>
      cases l with
      | nil => simp
      | cons c l => simp at h

theorem physical_pair (π : List (LinClause V)) (proof : IsLinRefutation (PHP 4 3) π)
    (short : π.length ≤ 48) :
    ∃ f m n : Nat, ∃ s t : Bool, ∃ owner : Fin 22 → Nat,
      0<f ∧ f<4096 ∧ 0<m ∧ m<4096 ∧ 0<n ∧ n<4096 ∧ LabelPair f m n s t owner := by
  classical
  obtain ⟨C,P,r,own,ix,f,_,cost,loc,inj,fs,fn,_,home,alls,walk⟩ :=
    fiveActualSites π proof (by omega)
  let sites := properSites P r
  have price : sites.card ≤ 2 := by dsimp [sites]; omega
  let a := sites.toList.getD 0 r
  let b := sites.toList.getD 1 r
  have two (u) (hu : u ∈ sites) : u=a ∨ u=b := by
    exact two_names sites.toList r (by simpa using price) u (by simpa using hu)
  have siteFacts (u) (hu : u ∈ sites) : u ∈ Live P r ∧ Stop P r u ∧ u<r := by
    have uv := Finset.mem_filter.mp hu
    have membership := Finset.mem_erase.mp uv.1
    have below : u < r+1 := Finset.mem_range.mp (Finset.mem_filter.mp membership.2).1
    exact ⟨membership.2,Or.inr uv.2,by omega⟩
  have selector (u : Nat) : ∃ g : Nat, ∃ val : Bool, 0<g ∧ g<4096 ∧
      (u∈sites → ∀ x, FalseAt C (assignment x) u → parity x g=val) := by
    by_cases hu : u ∈ sites
    · obtain ⟨live,stop,lt⟩ := siteFacts u hu
      obtain ⟨g,h,small,nz,trueval⟩ := (alls u live stop lt).1
      exact ⟨g,h,by omega,small,fun _ => trueval⟩
    · exact ⟨1,false,by decide,by decide,fun h => (hu h).elim⟩
  choose mask sig hnz hsmall shows using selector
  let name (k : Leaf P r) := if own k=r then 0 else if own k=a then 1 else 2
  let owner (i : Fin 22) := if h : ∃ k, ix k=i then name (Classical.choose h) else 0
  have atIx (k : Leaf P r) : owner (ix k) = name k := by
    have existsK : ∃ j, ix j=ix k := ⟨k,rfl⟩
    simp only [owner,dif_pos existsK]
    rw [inj (Classical.choose_spec existsK)]
  refine ⟨f,mask a,mask b,sig a,sig b,owner,by omega,fs,hnz a,hsmall a,hnz b,hsmall b,⟨?_⟩⟩
  intro x
  obtain ⟨k,fault,path⟩ := walk x
  refine ⟨ix k,fault,?_⟩
  rcases path with ⟨root,phase⟩ | ⟨off,bad⟩
  · left
    exact ⟨by simp [atIx,name,root],phase⟩
  · have hs := loc k off
    obtain ⟨live,stop,lt⟩ := siteFacts _ hs
    have priv (y) (hy : onlyRaw (ix k) y) : FalseAt C (assignment y) (own k) := by
      apply (alls (own k) live stop lt).2.1.exclusive
      intro j hj
      change decide (∃ l : Leaf P r, (ix l).val+1=j ∧ own l=own k)=true
      exact decide_eq_true ⟨k,(hy j hj).symm,rfl⟩
    by_cases first : own k=a
    · right; left
      exact ⟨by simpa only [atIx,name,if_neg off,if_pos first],first ▸ shows _ hs _ bad,
        fun y hy => first ▸ shows _ hs _ (priv y hy)⟩
    · have second := (two _ hs).resolve_left first
      right; right
      exact ⟨by simp [atIx,name,off,first],second ▸ shows _ hs _ bad,
        fun y hy => second ▸ shows _ hs _ (priv y hy)⟩
end PEqualNP.Outside.L_pcx_120.Oldest

namespace PhaseCut
inductive Proof where
  | done | flip (t : Proof) | branch (x : Nat) (l r : Proof)
  deriving Repr

def check (can : Nat → Bool) (row : Nat → Nat) (leaf : Nat → Nat → Bool) :
    Proof → Nat → Nat → Bool
  | .done,a,b => leaf a b
  | .flip t,a,b => check can row leaf t b a
  | .branch x l r,a,b =>
    (! can x) && check can row leaf l (a &&& row x) b &&
      check can row leaf r a (b &&& row x)

theorem sound (can : Nat → Bool) (row : Nat → Nat) (leaf : Nat → Nat → Bool)
    (K : Nat → Nat → Prop) (comm : ∀ i j, K i j → K j i)
    (terminal : ∀ a b, leaf a b = true → ∀ i j, a.testBit i = true →
      b.testBit j = true → K i j) (t : Proof) :
    ∀ a b, check can row leaf t a b = true → ∀ i j,
      a.testBit i = true → b.testBit j = true →
      (∀ x, can x = true ∨ (row x).testBit i = true ∨ (row x).testBit j = true) → K i j := by
  induction t with
  | done =>
    intro a b ok i j ha hb _
    exact terminal a b ok i j ha hb
  | flip t ih =>
    intro a b ok i j ai bj cover
    exact comm j i (ih b a ok j i bj ai (fun x => by
      rcases cover x with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)))
  | branch x l r ihL ihR =>
    intro a b ok i j ai bj cover
    simp only [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
    rcases cover x with root|left|right
    · simp_all
    · exact ihL _ _ ok.1.2 i j (by simp [Nat.testBit_and,ai,left]) bj cover
    · exact ihR _ _ ok.2 i j ai (by simp [Nat.testBit_and,bj,right]) cover

def emptyEnd (a b : Nat) := a == 0 || b == 0
theorem empty_ok (a b : Nat) (h : emptyEnd a b = true) (i j : Nat)
    (ha : a.testBit i = true) (hb : b.testBit j = true) : False := by
  simp only [emptyEnd,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|rfl <;> simp_all

end PhaseCut

namespace PhaseCut.Literal
set_option maxRecDepth 60000
set_option maxHeartbeats 0
def seed : Nat := 0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555
def axes : List (Nat × Nat) := [(0,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc), (1,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0), (2,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00), (3,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000), (4,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000), (5,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000), (6,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000), (7,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000), (8,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (9,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (10,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (11,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]
def toggles (x : Nat) : List (Nat × Nat) → Nat
  | [] => seed
  | (i,p)::tail => (if x.testBit i then p else 0) ^^^ toggles x tail
def face (x : Nat) := toggles x axes
def privatePoints : List (Nat × Bool × List Nat) := [(7,false,[672, 784, 1120, 1288, 2128, 2184]), (56,false,[644, 770, 1092, 1281, 2114, 2177]), (448,false,[532, 546, 1036, 1057, 2058, 2065]), (3584,false,[84, 98, 140, 161, 266, 273]), (9,true,[1289, 2185]), (65,true,[1121, 2129]), (72,true,[1100, 2122]), (513,true,[673, 785]), (520,true,[652, 778]), (576,true,[596, 610]), (18,true,[786, 2130]), (130,true,[674, 2186]), (144,true,[660, 2193]), (1026,true,[1122, 1290]), (1040,true,[1108, 1297]), (1152,true,[1164, 1185]), (36,true,[676, 1124]), (260,true,[788, 1292]), (288,true,[802, 1313]), (2052,true,[2132, 2188]), (2080,true,[2146, 2209]), (2304,true,[2314, 2321])]
def fault (x m : Nat) (b : Bool) := (x &&& m) == (if b then m else 0)
def intersect (xs : List Nat) : Nat := xs.foldr (· &&& ·) (2^8192-1)
def bank := privatePoints.map (fun (m,b,pr) => (m,b,intersect (pr.map face)))
def applicable (x : Nat) : List (Nat × Bool × Nat) → Nat
  | [] => 0
  | (m,b,w)::xs => (if fault x m b then w else 0) ||| applicable x xs
def cell (x : Nat) := face x &&& applicable x bank
def blocked (f x : Nat) := (cell x).testBit (2*f) || (cell x).testBit (2*f+1)
def universeWord : Nat := 2^8192-4
def prebank : List (Nat × Bool × Nat) := [(7,false,0xaaaa00000000000000000000000055550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005555000000000000000000000000aaaa00000000000000000000000000000000000055550000000000000000aaaa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaaa00000000000000005555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000555500000000aaaa00000000000000000000000000000000000000000000000000000000000000000000000000000000aaaa000000005555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaaa55550000000000000000000000005555aaaa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005555aaaa000000000000000000000000aaaa5555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaaa00000000555500000000000000000000000000000000000000000000000000000000000000000000000000000000555500000000aaaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaaa00000000000000005555000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055550000000000000000aaaa0000000000000000000000000000000000005555000000000000000000000000aaaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaaa0000000000000000000000005555), (56,false,0x80018001800180018001800180018001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400240024002400240024002400240020000000000000000000000000000000010081008100810081008100810081008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002004200420042004200420042004200400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004200420042004200420042004200420000000000000000000000000000000000000000000000000000000000000000008100810081008100810081008100810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400240024002400240024002400240018001800180018001800180018001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180018001800180018001800180018002400240024002400240024002400240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100810081008100810081008100810000000000000000000000000000000000000000000000000000000000000000004200420042004200420042004200420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200420042004200420042004200420040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010081008100810081008100810081008000000000000000000000000000000004002400240024002400240024002400200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080018001800180018001800180018001), (448,false,0x80010000000000000000000000004002800100000000000000000000000040028001000000000000000000000000400280010000000000000000000000004002800100000000000000000000000040028001000000000000000000000000400280010000000000000000000000004002800100000000000000000000000040020000100800000000000000002004000000001008000000000000000020040000000010080000000000000000200400000000100800000000000000002004000000001008000000000000000020040000000010080000000000000000200400000000100800000000000000002004000000001008000000000000000020040000000000000420000000000810000000000000000004200000000008100000000000000000042000000000081000000000000000000420000000000810000000000000000004200000000008100000000000000000042000000000081000000000000000000420000000000810000000000000000004200000000008100000000000000000000002400180000000000000000000000000024001800000000000000000000000000240018000000000000000000000000002400180000000000000000000000000024001800000000000000000000000000240018000000000000000000000000002400180000000000000000000000000024001800000000000000000000000000180024000000000000000000000000001800240000000000000000000000000018002400000000000000000000000000180024000000000000000000000000001800240000000000000000000000000018002400000000000000000000000000180024000000000000000000000000001800240000000000000000000000810000000000420000000000000000008100000000004200000000000000000081000000000042000000000000000000810000000000420000000000000000008100000000004200000000000000000081000000000042000000000000000000810000000000420000000000000000008100000000004200000000000002004000000000000000010080000000020040000000000000000100800000000200400000000000000001008000000002004000000000000000010080000000020040000000000000000100800000000200400000000000000001008000000002004000000000000000010080000000020040000000000000000100800004002000000000000000000000000800140020000000000000000000000008001400200000000000000000000000080014002000000000000000000000000800140020000000000000000000000008001400200000000000000000000000080014002000000000000000000000000800140020000000000000000000000008001), (3584,false,0x80010000000000000000000000004002000010080000000000000000200400000000000004200000000008100000000000000000000002400180000000000000000000000000018002400000000000000000000008100000000004200000000000002004000000000000000010080000400200000000000000000000000080018001000000000000000000000000400200001008000000000000000020040000000000000420000000000810000000000000000000000240018000000000000000000000000001800240000000000000000000000810000000000420000000000000200400000000000000001008000040020000000000000000000000008001800100000000000000000000000040020000100800000000000000002004000000000000042000000000081000000000000000000000024001800000000000000000000000000180024000000000000000000000081000000000042000000000000020040000000000000000100800004002000000000000000000000000800180010000000000000000000000004002000010080000000000000000200400000000000004200000000008100000000000000000000002400180000000000000000000000000018002400000000000000000000008100000000004200000000000002004000000000000000010080000400200000000000000000000000080018001000000000000000000000000400200001008000000000000000020040000000000000420000000000810000000000000000000000240018000000000000000000000000001800240000000000000000000000810000000000420000000000000200400000000000000001008000040020000000000000000000000008001800100000000000000000000000040020000100800000000000000002004000000000000042000000000081000000000000000000000024001800000000000000000000000000180024000000000000000000000081000000000042000000000000020040000000000000000100800004002000000000000000000000000800180010000000000000000000000004002000010080000000000000000200400000000000004200000000008100000000000000000000002400180000000000000000000000000018002400000000000000000000008100000000004200000000000002004000000000000000010080000400200000000000000000000000080018001000000000000000000000000400200001008000000000000000020040000000000000420000000000810000000000000000000000240018000000000000000000000000001800240000000000000000000000810000000000420000000000000200400000000000000001008000040020000000000000000000000008001), (9,true,0x66669999666699996666999966669999666699996666999966669999666699990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099996666999966669999666699996666999966669999666699996666999966666666999966669999666699996666999966669999666699996666999966669999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009999666699996666999966669999666699996666999966669999666699996666000000000000000000000000000000000000000000000000000000000000000099996666999966669999666699996666999966669999666699996666999966666666999966669999666699996666999966669999666699996666999966669999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009999666699996666999966669999666699996666999966669999666699996666666699996666999966669999666699996666999966669999666699996666999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000666699996666999966669999666699996666999966669999666699996666999999996666999966669999666699996666999966669999666699996666999966660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066669999666699996666999966669999666699996666999966669999666699999999666699996666999966669999666699996666999966669999666699996666000000000000000000000000000000000000000000000000000000000000000099996666999966669999666699996666999966669999666699996666999966660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066669999666699996666999966669999666699996666999966669999666699999999666699996666999966669999666699996666999966669999666699996666000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006666999966669999666699996666999966669999666699996666999966669999), (65,true,0x66666666000000000000000099999999999999990000000000000000666666666666666600000000000000009999999999999999000000000000000066666666666666660000000000000000999999999999999900000000000000006666666666666666000000000000000099999999999999990000000000000000666666666666666600000000000000009999999999999999000000000000000066666666666666660000000000000000999999999999999900000000000000006666666666666666000000000000000099999999999999990000000000000000666666666666666600000000000000009999999999999999000000000000000066666666000000009999999966666666000000000000000066666666999999990000000000000000999999996666666600000000000000006666666699999999000000000000000099999999666666660000000000000000666666669999999900000000000000009999999966666666000000000000000066666666999999990000000000000000999999996666666600000000000000006666666699999999000000000000000099999999666666660000000000000000666666669999999900000000000000009999999966666666000000000000000066666666999999990000000000000000999999996666666600000000000000006666666699999999000000000000000066666666999999990000000000000000999999996666666600000000000000006666666699999999000000000000000099999999666666660000000000000000666666669999999900000000000000009999999966666666000000000000000066666666999999990000000000000000999999996666666600000000000000006666666699999999000000000000000099999999666666660000000000000000666666669999999900000000000000009999999966666666000000000000000066666666999999990000000000000000999999996666666600000000000000006666666699999999000000000000000099999999666666660000000099999999000000000000000066666666666666660000000000000000999999999999999900000000000000006666666666666666000000000000000099999999999999990000000000000000666666666666666600000000000000009999999999999999000000000000000066666666666666660000000000000000999999999999999900000000000000006666666666666666000000000000000099999999999999990000000000000000666666666666666600000000000000009999999999999999000000000000000066666666666666660000000000000000999999999999999900000000000000006666666666666666000000000000000099999999), (72,true,0x500aa005500aa005500aa005500aa005a005500aa005500aa005500aa005500a500aa005500aa005500aa005500aa005a005500aa005500aa005500aa005500a500aa005500aa005500aa005500aa005a005500aa005500aa005500aa005500a500aa005500aa005500aa005500aa005a005500aa005500aa005500aa005500a500aa005500aa005500aa005500aa005a005500aa005500aa005500aa005500a500aa005500aa005500aa005500aa005a005500aa005500aa005500aa005500a500aa005500aa005500aa005500aa005a005500aa005500aa005500aa005500a500aa005500aa005500aa005500aa005a005500aa005500aa005500aa005500a0a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a0a005500aa005500aa005500aa005500a500aa005500aa005500aa005500aa005a005500aa005500aa005500aa005500a500aa005500aa005500aa005500aa005a005500aa005500aa005500aa005500a500aa005500aa005500aa005500aa005a005500aa005500aa005500aa005500a500aa005500aa005500aa005500aa005a005500aa005500aa005500aa005500a500aa005500aa005500aa005500aa005a005500aa005500aa005500aa005500a500aa005500aa005500aa005500aa005a005500aa005500aa005500aa005500a500aa005500aa005500aa005500aa005a005500aa005500aa005500aa005500a500aa005500aa005500aa005500aa005), (513,true,0x66666666000000000000000099999999666666660000000000000000999999990000000099999999666666660000000000000000999999996666666600000000000000006666666699999999000000000000000066666666999999990000000099999999000000000000000066666666999999990000000000000000666666669999999900000000000000006666666699999999000000000000000066666666000000006666666699999999000000000000000066666666999999990000000000000000999999996666666600000000000000009999999966666666000000006666666600000000000000009999999966666666000000000000000099999999666666660000000000000000999999996666666600000000000000009999999900000000999999996666666600000000000000009999999966666666000000000000000066666666999999990000000000000000666666669999999900000000999999990000000000000000666666669999999900000000000000006666666699999999000000000000000066666666999999990000000000000000666666660000000066666666999999990000000000000000666666669999999900000000000000009999999966666666000000000000000099999999666666660000000066666666000000000000000099999999666666660000000000000000999999996666666600000000000000009999999966666666000000000000000099999999000000009999999966666666000000000000000099999999666666660000000000000000666666669999999900000000000000006666666699999999000000009999999900000000000000006666666699999999000000000000000066666666999999990000000000000000666666669999999900000000000000006666666600000000666666669999999900000000000000006666666699999999000000000000000099999999666666660000000000000000999999996666666600000000666666660000000000000000999999996666666600000000000000009999999966666666000000000000000099999999666666660000000000000000999999990000000099999999666666660000000000000000999999996666666600000000000000006666666699999999000000000000000066666666999999990000000099999999000000000000000066666666999999990000000000000000666666669999999900000000000000006666666699999999000000000000000066666666000000006666666699999999000000000000000066666666999999990000000000000000999999996666666600000000000000009999999966666666000000006666666600000000000000009999999966666666000000000000000099999999), (520,true,0x500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa0050a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a50a005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500a05a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a0500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa0050a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a50a005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500a05a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a0500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa0050a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a50a005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500a05a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a0500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa0050a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a50a005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005500a05a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a500a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a00a5005a0500aa005500aa005500aa005500aa005500aa005500aa005500aa005500aa005), (576,true,0x500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500aa005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500aa005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500aa005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500aa005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005a005a00505a005a00a500a50500a500a500a500a0a500a5005a005a0a005a005), (18,true,0x5a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5000000000000000000000000000000005a5a5a5aa5a5a5a55a5a5a5aa5a5a5a50000000000000000000000000000000000000000000000000000000000000000a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a00000000000000000000000000000000a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a00000000000000000000000000000000a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a00000000000000000000000000000000a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a5a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5000000000000000000000000000000005a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5000000000000000000000000000000005a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5000000000000000000000000000000005a5a5a5aa5a5a5a55a5a5a5aa5a5a5a50000000000000000000000000000000000000000000000000000000000000000a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a00000000000000000000000000000000a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a00000000000000000000000000000000a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a00000000000000000000000000000000a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a5a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5000000000000000000000000000000005a5a5a5aa5a5a5a55a5a5a5aa5a5a5a500000000000000000000000000000000000000000000000000000000000000005a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5000000000000000000000000000000005a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a00000000000000000000000000000000a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a00000000000000000000000000000000a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a00000000000000000000000000000000a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a00000000000000000000000000000000000000000000000000000000000000005a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5000000000000000000000000000000005a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5000000000000000000000000000000005a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5000000000000000000000000000000005a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a00000000000000000000000000000000a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a00000000000000000000000000000000a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a00000000000000000000000000000000a5a5a5a55a5a5a5aa5a5a5a55a5a5a5a00000000000000000000000000000000000000000000000000000000000000005a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5000000000000000000000000000000005a5a5a5aa5a5a5a55a5a5a5aa5a5a5a5), (130,true,0x5a5a00005a5a00000000a5a50000a5a55a5a00005a5a00000000a5a50000a5a5a5a50000a5a5000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5a5a5a00005a5a00000000a5a50000a5a55a5a00005a5a00000000a5a50000a5a5a5a50000a5a5000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5a0000a5a50000a5a55a5a00005a5a00000000a5a50000a5a55a5a00005a5a000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5aa5a50000a5a500000000a5a50000a5a55a5a00005a5a00000000a5a50000a5a55a5a00005a5a000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5aa5a50000a5a500005a5a00005a5a00000000a5a50000a5a55a5a00005a5a00000000a5a50000a5a5a5a50000a5a5000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5a5a5a00005a5a00000000a5a50000a5a55a5a00005a5a00000000a5a50000a5a5a5a50000a5a5000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5a0000a5a50000a5a55a5a00005a5a00000000a5a50000a5a55a5a00005a5a000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5aa5a50000a5a500000000a5a50000a5a55a5a00005a5a00000000a5a50000a5a55a5a00005a5a000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5aa5a50000a5a500000000a5a50000a5a55a5a00005a5a00000000a5a50000a5a55a5a00005a5a000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5aa5a50000a5a500000000a5a50000a5a55a5a00005a5a00000000a5a50000a5a55a5a00005a5a0000a5a50000a5a5000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5a5a5a00005a5a00000000a5a50000a5a55a5a00005a5a00000000a5a50000a5a5a5a50000a5a5000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5a5a5a00005a5a00000000a5a50000a5a55a5a00005a5a00000000a5a50000a5a500005a5a00005a5aa5a50000a5a5000000005a5a00005a5aa5a50000a5a500000000a5a50000a5a55a5a00005a5a00000000a5a50000a5a55a5a00005a5a000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5aa5a50000a5a500000000a5a50000a5a55a5a00005a5a00000000a5a50000a5a55a5a00005a5a0000a5a50000a5a5000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5a5a5a00005a5a00000000a5a50000a5a55a5a00005a5a00000000a5a50000a5a5a5a50000a5a5000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5a5a5a00005a5a00000000a5a50000a5a55a5a00005a5a00000000a5a50000a5a5), (144,true,0x44224422881188114422442288118811442244228811881144224422881188118811881144224422881188114422442288118811442244228811881144224422442244228811881144224422881188114422442288118811442244228811881188118811442244228811881144224422881188114422442288118811442244222244224411881188224422441188118822442244118811882244224411881188118811882244224411881188224422441188118822442244118811882244224422442244118811882244224411881188224422441188118822442244118811881188118822442244118811882244224411881188224422441188118822442244442244228811881144224422881188114422442288118811442244228811881188118811442244228811881144224422881188114422442288118811442244224422442288118811442244228811881144224422881188114422442288118811881188114422442288118811442244228811881144224422881188114422442222442244118811882244224411881188224422441188118822442244118811881188118822442244118811882244224411881188224422441188118822442244224422441188118822442244118811882244224411881188224422441188118811881188224422441188118822442244118811882244224411881188224422441188118822442244118811882244224411881188224422441188118822442244224422441188118822442244118811882244224411881188224422441188118811881188224422441188118822442244118811882244224411881188224422442244224411881188224422441188118822442244118811882244224411881188881188114422442288118811442244228811881144224422881188114422442244224422881188114422442288118811442244228811881144224422881188118811881144224422881188114422442288118811442244228811881144224422442244228811881144224422881188114422442288118811442244228811881111881188224422441188118822442244118811882244224411881188224422442244224411881188224422441188118822442244118811882244224411881188118811882244224411881188224422441188118822442244118811882244224422442244118811882244224411881188224422441188118822442244118811888811881144224422881188114422442288118811442244228811881144224422442244228811881144224422881188114422442288118811442244228811881188118811442244228811881144224422881188114422442288118811442244224422442288118811442244228811881144224422881188114422442288118811), (1026,true,0x5a5a00005a5a00000000a5a50000a5a50000a5a50000a5a55a5a00005a5a00005a5a00005a5a00000000a5a50000a5a50000a5a50000a5a55a5a00005a5a000000005a5a00005a5aa5a50000a5a50000a5a50000a5a5000000005a5a00005a5a00005a5a00005a5aa5a50000a5a50000a5a50000a5a5000000005a5a00005a5a5a5a00005a5a00000000a5a50000a5a50000a5a50000a5a55a5a00005a5a00005a5a00005a5a00000000a5a50000a5a50000a5a50000a5a55a5a00005a5a000000005a5a00005a5aa5a50000a5a50000a5a50000a5a5000000005a5a00005a5a00005a5a00005a5aa5a50000a5a50000a5a50000a5a5000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5a00005a5a00005a5aa5a50000a5a50000a5a50000a5a5000000005a5a00005a5a00005a5a00005a5aa5a50000a5a500000000a5a50000a5a55a5a00005a5a00005a5a00005a5a00000000a5a50000a5a50000a5a50000a5a55a5a00005a5a00005a5a00005a5a00000000a5a50000a5a5a5a50000a5a5000000005a5a00005a5a00005a5a00005a5aa5a50000a5a50000a5a50000a5a5000000005a5a00005a5a00005a5a00005a5aa5a50000a5a500000000a5a50000a5a55a5a00005a5a00005a5a00005a5a00000000a5a50000a5a50000a5a50000a5a55a5a00005a5a00005a5a00005a5a00000000a5a50000a5a55a5a00005a5a00000000a5a50000a5a50000a5a50000a5a55a5a00005a5a00005a5a00005a5a00000000a5a50000a5a50000a5a50000a5a55a5a00005a5a000000005a5a00005a5aa5a50000a5a50000a5a50000a5a5000000005a5a00005a5a00005a5a00005a5aa5a50000a5a50000a5a50000a5a5000000005a5a00005a5a5a5a00005a5a00000000a5a50000a5a50000a5a50000a5a55a5a00005a5a00005a5a00005a5a00000000a5a50000a5a50000a5a50000a5a55a5a00005a5a000000005a5a00005a5aa5a50000a5a50000a5a50000a5a5000000005a5a00005a5a00005a5a00005a5aa5a50000a5a50000a5a50000a5a5000000005a5a00005a5aa5a50000a5a5000000005a5a00005a5a00005a5a00005a5aa5a50000a5a50000a5a50000a5a5000000005a5a00005a5a00005a5a00005a5aa5a50000a5a500000000a5a50000a5a55a5a00005a5a00005a5a00005a5a00000000a5a50000a5a50000a5a50000a5a55a5a00005a5a00005a5a00005a5a00000000a5a50000a5a5a5a50000a5a5000000005a5a00005a5a00005a5a00005a5aa5a50000a5a50000a5a50000a5a5000000005a5a00005a5a00005a5a00005a5aa5a50000a5a500000000a5a50000a5a55a5a00005a5a00005a5a00005a5a00000000a5a50000a5a50000a5a50000a5a55a5a00005a5a00005a5a00005a5a00000000a5a50000a5a5), (1040,true,0x44224422881188114422442288118811224422441188118822442244118811884422442288118811442244228811881122442244118811882244224411881188118811882244224411881188224422448811881144224422881188114422442211881188224422441188118822442244881188114422442288118811442244224422442288118811442244228811881122442244118811882244224411881188442244228811881144224422881188112244224411881188224422441188118811881188224422441188118822442244881188114422442288118811442244221188118822442244118811882244224488118811442244228811881144224422881188114422442288118811442244221188118822442244118811882244224488118811442244228811881144224422118811882244224411881188224422442244224411881188224422441188118844224422881188114422442288118811224422441188118822442244118811884422442288118811442244228811881188118811442244228811881144224422118811882244224411881188224422448811881144224422881188114422442211881188224422441188118822442244224422441188118822442244118811884422442288118811442244228811881122442244118811882244224411881188442244228811881144224422881188114422442288118811442244228811881122442244118811882244224411881188442244228811881144224422881188112244224411881188224422441188118811881188224422441188118822442244881188114422442288118811442244221188118822442244118811882244224488118811442244228811881144224422442244228811881144224422881188112244224411881188224422441188118844224422881188114422442288118811224422441188118822442244118811881188118822442244118811882244224488118811442244228811881144224422118811882244224411881188224422448811881144224422881188114422442288118811442244228811881144224422118811882244224411881188224422448811881144224422881188114422442211881188224422441188118822442244224422441188118822442244118811884422442288118811442244228811881122442244118811882244224411881188442244228811881144224422881188118811881144224422881188114422442211881188224422441188118822442244881188114422442288118811442244221188118822442244118811882244224422442244118811882244224411881188442244228811881144224422881188112244224411881188224422441188118844224422881188114422442288118811), (1152,true,0x44222244442222441188881111888811442222444422224411888811118888118811118888111188224444222244442288111188881111882244442222444422442222444422224411888811118888114422224444222244118888111188881188111188881111882244442222444422881111888811118822444422224444224422224444222244118888111188881144222244442222441188881111888811881111888811118822444422224444228811118888111188224444222244442244222244442222441188881111888811442222444422224411888811118888118811118888111188224444222244442288111188881111882244442222444422881111888811118822444422224444228811118888111188224444222244442244222244442222441188881111888811442222444422224411888811118888118811118888111188224444222244442288111188881111882244442222444422442222444422224411888811118888114422224444222244118888111188881188111188881111882244442222444422881111888811118822444422224444224422224444222244118888111188881144222244442222441188881111888811881111888811118822444422224444228811118888111188224444222244442244222244442222441188881111888811442222444422224411888811118888114422224444222244118888111188881144222244442222441188881111888811881111888811118822444422224444228811118888111188224444222244442244222244442222441188881111888811442222444422224411888811118888118811118888111188224444222244442288111188881111882244442222444422442222444422224411888811118888114422224444222244118888111188881188111188881111882244442222444422881111888811118822444422224444224422224444222244118888111188881144222244442222441188881111888811881111888811118822444422224444228811118888111188224444222244442288111188881111882244442222444422881111888811118822444422224444224422224444222244118888111188881144222244442222441188881111888811881111888811118822444422224444228811118888111188224444222244442244222244442222441188881111888811442222444422224411888811118888118811118888111188224444222244442288111188881111882244442222444422442222444422224411888811118888114422224444222244118888111188881188111188881111882244442222444422881111888811118822444422224444224422224444222244118888111188881144222244442222441188881111888811), (36,true,0x55aa55aa55aa55aaaa55aa55aa55aa550000000000000000000000000000000000000000000000000000000000000000aa55aa55aa55aa5555aa55aa55aa55aa55aa55aa55aa55aaaa55aa55aa55aa550000000000000000000000000000000000000000000000000000000000000000aa55aa55aa55aa5555aa55aa55aa55aa00000000000000000000000000000000aa55aa55aa55aa5555aa55aa55aa55aa55aa55aa55aa55aaaa55aa55aa55aa550000000000000000000000000000000000000000000000000000000000000000aa55aa55aa55aa5555aa55aa55aa55aa55aa55aa55aa55aaaa55aa55aa55aa55000000000000000000000000000000000000000000000000000000000000000055aa55aa55aa55aaaa55aa55aa55aa55aa55aa55aa55aa5555aa55aa55aa55aa000000000000000000000000000000000000000000000000000000000000000055aa55aa55aa55aaaa55aa55aa55aa55aa55aa55aa55aa5555aa55aa55aa55aa00000000000000000000000000000000aa55aa55aa55aa5555aa55aa55aa55aa000000000000000000000000000000000000000000000000000000000000000055aa55aa55aa55aaaa55aa55aa55aa55aa55aa55aa55aa5555aa55aa55aa55aa000000000000000000000000000000000000000000000000000000000000000055aa55aa55aa55aaaa55aa55aa55aa5555aa55aa55aa55aaaa55aa55aa55aa550000000000000000000000000000000000000000000000000000000000000000aa55aa55aa55aa5555aa55aa55aa55aa55aa55aa55aa55aaaa55aa55aa55aa550000000000000000000000000000000000000000000000000000000000000000aa55aa55aa55aa5555aa55aa55aa55aa00000000000000000000000000000000aa55aa55aa55aa5555aa55aa55aa55aa55aa55aa55aa55aaaa55aa55aa55aa550000000000000000000000000000000000000000000000000000000000000000aa55aa55aa55aa5555aa55aa55aa55aa55aa55aa55aa55aaaa55aa55aa55aa55000000000000000000000000000000000000000000000000000000000000000055aa55aa55aa55aaaa55aa55aa55aa55aa55aa55aa55aa5555aa55aa55aa55aa000000000000000000000000000000000000000000000000000000000000000055aa55aa55aa55aaaa55aa55aa55aa55aa55aa55aa55aa5555aa55aa55aa55aa00000000000000000000000000000000aa55aa55aa55aa5555aa55aa55aa55aa000000000000000000000000000000000000000000000000000000000000000055aa55aa55aa55aaaa55aa55aa55aa55aa55aa55aa55aa5555aa55aa55aa55aa000000000000000000000000000000000000000000000000000000000000000055aa55aa55aa55aaaa55aa55aa55aa55), (260,true,0x55aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa55aa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aa0000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa0000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa5500000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa0000aa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aa55aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa55aa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aa0000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa0000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa5500000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa0000aa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aa55aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa5555aa00000000aa55), (288,true,0x42424242424242428181818181818181424242424242424281818181818181814242424242424242818181818181818142424242424242428181818181818181818181818181818142424242424242428181818181818181424242424242424281818181818181814242424242424242818181818181818142424242424242422424242424242424181818181818181824242424242424241818181818181818242424242424242418181818181818182424242424242424181818181818181818181818181818182424242424242424181818181818181824242424242424241818181818181818242424242424242418181818181818182424242424242424181818181818181824242424242424241818181818181818242424242424242418181818181818182424242424242424181818181818181824242424242424242424242424242424181818181818181824242424242424241818181818181818242424242424242418181818181818182424242424242424181818181818181881818181818181814242424242424242818181818181818142424242424242428181818181818181424242424242424281818181818181814242424242424242424242424242424281818181818181814242424242424242818181818181818142424242424242428181818181818181424242424242424281818181818181814242424242424242818181818181818142424242424242428181818181818181424242424242424281818181818181814242424242424242818181818181818181818181818181814242424242424242818181818181818142424242424242428181818181818181424242424242424281818181818181814242424242424242242424242424242418181818181818182424242424242424181818181818181824242424242424241818181818181818242424242424242418181818181818181818181818181818242424242424242418181818181818182424242424242424181818181818181824242424242424241818181818181818242424242424242418181818181818182424242424242424181818181818181824242424242424241818181818181818242424242424242418181818181818182424242424242424242424242424242418181818181818182424242424242424181818181818181824242424242424241818181818181818242424242424242418181818181818188181818181818181424242424242424281818181818181814242424242424242818181818181818142424242424242428181818181818181424242424242424242424242424242428181818181818181424242424242424281818181818181814242424242424242818181818181818142424242424242428181818181818181), (2052,true,0x55aa00000000aa5555aa00000000aa550000aa5555aa00000000aa5555aa0000000055aaaa550000000055aaaa550000aa550000000055aaaa550000000055aa55aa00000000aa5555aa00000000aa550000aa5555aa00000000aa5555aa0000000055aaaa550000000055aaaa550000aa550000000055aaaa550000000055aa55aa00000000aa5555aa00000000aa550000aa5555aa00000000aa5555aa0000000055aaaa550000000055aaaa550000aa550000000055aaaa550000000055aa55aa00000000aa5555aa00000000aa550000aa5555aa00000000aa5555aa0000000055aaaa550000000055aaaa550000aa550000000055aaaa550000000055aa55aa00000000aa5555aa00000000aa550000aa5555aa00000000aa5555aa0000000055aaaa550000000055aaaa550000aa550000000055aaaa550000000055aa55aa00000000aa5555aa00000000aa550000aa5555aa00000000aa5555aa0000000055aaaa550000000055aaaa550000aa550000000055aaaa550000000055aa55aa00000000aa5555aa00000000aa550000aa5555aa00000000aa5555aa0000000055aaaa550000000055aaaa550000aa550000000055aaaa550000000055aa55aa00000000aa5555aa00000000aa550000aa5555aa00000000aa5555aa0000000055aaaa550000000055aaaa550000aa550000000055aaaa550000000055aaaa550000000055aaaa550000000055aa000055aaaa550000000055aaaa5500000000aa5555aa00000000aa5555aa000055aa00000000aa5555aa00000000aa55aa550000000055aaaa550000000055aa000055aaaa550000000055aaaa5500000000aa5555aa00000000aa5555aa000055aa00000000aa5555aa00000000aa55aa550000000055aaaa550000000055aa000055aaaa550000000055aaaa5500000000aa5555aa00000000aa5555aa000055aa00000000aa5555aa00000000aa55aa550000000055aaaa550000000055aa000055aaaa550000000055aaaa5500000000aa5555aa00000000aa5555aa000055aa00000000aa5555aa00000000aa55aa550000000055aaaa550000000055aa000055aaaa550000000055aaaa5500000000aa5555aa00000000aa5555aa000055aa00000000aa5555aa00000000aa55aa550000000055aaaa550000000055aa000055aaaa550000000055aaaa5500000000aa5555aa00000000aa5555aa000055aa00000000aa5555aa00000000aa55aa550000000055aaaa550000000055aa000055aaaa550000000055aaaa5500000000aa5555aa00000000aa5555aa000055aa00000000aa5555aa00000000aa55aa550000000055aaaa550000000055aa000055aaaa550000000055aaaa5500000000aa5555aa00000000aa5555aa000055aa00000000aa5555aa00000000aa55), (2080,true,0x42424242424242428181818181818181242424242424242418181818181818181818181818181818242424242424242481818181818181814242424242424242424242424242424281818181818181812424242424242424181818181818181818181818181818182424242424242424818181818181818142424242424242424242424242424242818181818181818124242424242424241818181818181818181818181818181824242424242424248181818181818181424242424242424242424242424242428181818181818181242424242424242418181818181818181818181818181818242424242424242481818181818181814242424242424242424242424242424281818181818181812424242424242424181818181818181818181818181818182424242424242424818181818181818142424242424242424242424242424242818181818181818124242424242424241818181818181818181818181818181824242424242424248181818181818181424242424242424242424242424242428181818181818181242424242424242418181818181818181818181818181818242424242424242481818181818181814242424242424242424242424242424281818181818181812424242424242424181818181818181818181818181818182424242424242424818181818181818142424242424242428181818181818181424242424242424218181818181818182424242424242424242424242424242418181818181818184242424242424242818181818181818181818181818181814242424242424242181818181818181824242424242424242424242424242424181818181818181842424242424242428181818181818181818181818181818142424242424242421818181818181818242424242424242424242424242424241818181818181818424242424242424281818181818181818181818181818181424242424242424218181818181818182424242424242424242424242424242418181818181818184242424242424242818181818181818181818181818181814242424242424242181818181818181824242424242424242424242424242424181818181818181842424242424242428181818181818181818181818181818142424242424242421818181818181818242424242424242424242424242424241818181818181818424242424242424281818181818181818181818181818181424242424242424218181818181818182424242424242424242424242424242418181818181818184242424242424242818181818181818181818181818181814242424242424242181818181818181824242424242424242424242424242424181818181818181842424242424242428181818181818181), (2304,true,0x42422424181881814242242418188181424224241818818142422424181881814242242418188181424224241818818142422424181881814242242418188181818118182424424281811818242442428181181824244242818118182424424281811818242442428181181824244242818118182424424281811818242442424242242418188181424224241818818142422424181881814242242418188181424224241818818142422424181881814242242418188181424224241818818181811818242442428181181824244242818118182424424281811818242442428181181824244242818118182424424281811818242442428181181824244242424224241818818142422424181881814242242418188181424224241818818142422424181881814242242418188181424224241818818142422424181881818181181824244242818118182424424281811818242442428181181824244242818118182424424281811818242442428181181824244242818118182424424242422424181881814242242418188181424224241818818142422424181881814242242418188181424224241818818142422424181881814242242418188181818118182424424281811818242442428181181824244242818118182424424281811818242442428181181824244242818118182424424281811818242442428181181824244242818118182424424281811818242442428181181824244242818118182424424281811818242442428181181824244242818118182424424242422424181881814242242418188181424224241818818142422424181881814242242418188181424224241818818142422424181881814242242418188181818118182424424281811818242442428181181824244242818118182424424281811818242442428181181824244242818118182424424281811818242442424242242418188181424224241818818142422424181881814242242418188181424224241818818142422424181881814242242418188181424224241818818181811818242442428181181824244242818118182424424281811818242442428181181824244242818118182424424281811818242442428181181824244242424224241818818142422424181881814242242418188181424224241818818142422424181881814242242418188181424224241818818142422424181881818181181824244242818118182424424281811818242442428181181824244242818118182424424281811818242442428181181824244242818118182424424242422424181881814242242418188181424224241818818142422424181881814242242418188181424224241818818142422424181881814242242418188181)]
theorem bank_checked : bank = prebank := by decide +kernel
def quick (x : Nat) := face x &&& applicable x prebank
theorem cell_eq (x : Nat) : cell x = quick x := by rw [cell,quick,bank_checked]
def inRoot (f x : Nat) := (quick x).testBit (2*f) || (quick x).testBit (2*f+1)
def priceLeaf (f a b : Nat) := emptyEnd a b ||
  (f == 7 && [113,897,7169].any (fun p =>
    (a == 2^p && b == 2^(p+13)) || (b == 2^p && a == 2^(p+13))))
end PhaseCut.Literal
namespace PhaseCut.Literal
private theorem inter_bit {i : Nat} (hi : i<8192) (xs : List Nat)
    (each : ∀ x∈xs, x.testBit i=true) : (intersect xs).testBit i=true := by
  induction xs with
  | nil => simp [intersect,Nat.testBit_two_pow_sub_one,hi]
  | cons h xs ih =>
    change ((h &&& intersect xs).testBit i)=true
    rw [Nat.testBit_and,each h (by simp),ih (fun x hx => each x (by simp [hx]))]
    rfl
private theorem applicable_bit {x m z i : Nat} {b : Bool} (l : List (Nat×Bool×Nat))
    (member : (m,b,z)∈l) (bad : fault x m b = true) (good : z.testBit i=true) :
    (applicable x l).testBit i=true := by
  induction l with
  | nil => simp at member
  | cons head tail ih =>
    obtain ⟨u,h,w⟩ := head
    rcases List.mem_cons.mp member with eq|rest
    · cases eq; simp [applicable,bad,Nat.testBit_or,good]
    · simp only [applicable,Nat.testBit_or,ih rest,Bool.or_true]
def recAt (i : Fin 22) := privatePoints.getD i.val (0,false,[])
def axisList := privatePoints.map (fun (m,b,_) => (m,b))
def litLabels (x : Nat) :=
  ((List.range 22).filter (fun i => fault x (axisList.getD i (0,false)).1
    (axisList.getD i (0,false)).2)).map (fun i => i+1)
def isUnique (i : Fin 22) (x : Nat) := ∀ k ∈ litLabels x, k=i.val+1
theorem recordChecks : ∀ i : Fin 22, recAt i ∈ privatePoints ∧
    ((recAt i).1,(recAt i).2.1)=axisList.getD i.val (0,false) ∧
    ((recAt i).2.2).all (fun x => (litLabels x).all (fun k => k == i.val+1))=true := by decide +kernel

theorem allow_cell (par : Nat → Nat → Bool) (code : Nat → Bool → Nat)
    (bit : ∀ x m b, m<4096 → (face x).testBit (code m b) = decide (par x m=b))
    (size : ∀ m b, m<4096 → code m b<8192) {x m : Nat} {b : Bool} {i : Fin 22}
    (hm : m<4096) (faulted : i.val+1∈litLabels x) (point : par x m=b)
    (privateSide : ∀ y, isUnique i y → par y m=b) :
    (quick x).testBit (code m b)=true := by
  obtain ⟨mem,ax,pr⟩ := recordChecks i
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp faulted
  change j+1=i.val+1 at eq
  have ji : j=i.val := by omega
  subst j
  have bad := (List.mem_filter.mp hj).2
  rw [← ax] at bad
  have each (y : Nat) (hy : y∈(recAt i).2.2) : (face y).testBit (code m b)=true := by
    rw [bit _ _ _ hm]
    apply decide_eq_true
    apply privateSide y
    intro k hk
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp pr y hy) k hk)
  rw [←cell_eq,cell,Nat.testBit_and,bit _ _ _ hm]
  have px : decide (par x m=b)=true := decide_eq_true point
  rw [px,Bool.true_and]
  have reached : ((recAt i).1,(recAt i).2.1,intersect ((recAt i).2.2.map face)) ∈ bank := by
    exact List.mem_map.mpr ⟨recAt i,mem,by cases recAt i with | mk a tail => cases tail; rfl⟩
  apply applicable_bit bank reached bad
  apply inter_bit (size _ _ hm)
  intro v hv
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
  exact each y hy
end PhaseCut.Literal

namespace PhaseCut.Literal
structure Options (par : Nat → Nat → Bool) (f m n : Nat) (s t : Bool) (owner : Fin 22→Nat) : Prop where
  routed : ∀ x, ∃ i : Fin 22, i.val+1∈litLabels x ∧
    ((owner i=0 ∧ ∀ y, isUnique i y → par x f=par y f) ∨
     (owner i=1 ∧ par x m=s ∧ ∀ y,isUnique i y → par y m=s) ∨
     (owner i=2 ∧ par x n=t ∧ ∀ y,isUnique i y → par y n=t))


open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_120.Oldest PEqualNP.Outside.L_pcx_118.Linear
theorem physical_axis : axisList = PEqualNP.Outside.L_pcx_120.Oldest.axis := by decide +kernel
theorem physical_labels (x : Nat) : litLabels x = labels x := by
  simp only [litLabels,physical_axis,labels,violates,fault]
theorem physicalOptions (π : List (LinClause (Fin 4 × Fin 3))) (refute : IsLinRefutation (PHP 4 3) π)
    (short : π.length ≤ 48) :
    ∃ f m n : Nat, ∃ s t : Bool, ∃ owner : Fin 22 → Nat,
       0<f ∧ f<4096 ∧ 0<m ∧ m<4096 ∧ 0<n ∧ n<4096 ∧ Options parity f m n s t owner := by
  obtain ⟨f,m,n,s,t,own,fl,fh,ml,mh,nl,nh,H⟩ := physical_pair π refute short
  refine ⟨f,m,n,s,t,own,fl,fh,ml,mh,nl,nh,⟨?_⟩⟩
  intro x
  simpa only [physical_labels,isUnique,onlyRaw] using H.covered x
end PhaseCut.Literal

namespace PhaseCut
def dbl (w z : Nat) := z ||| (z <<< w)
theorem dbl_bit {m x i : Nat} (hx : x < 2 ^ m) (hi : i < 2 * m) :
    (dbl m x).testBit i = x.testBit (i % m) := by
  change (x ||| x <<< m).testBit i = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : i < m
  · rw [Nat.mod_eq_of_lt h]; simp [show ¬ m ≤ i by omega]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (show i - m < m by omega),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp [show m ≤ i by omega]
theorem dbl_lt {m x : Nat} (hx : x < 2 ^ m) : dbl m x < 2 ^ (2 * m) := by
  change x ||| x <<< m < _
  refine Nat.or_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))) ?_
  rw [Nat.shiftLeft_eq, two_mul, pow_add]
  exact Nat.mul_lt_mul_of_pos_right hx (by positivity)
def stripe : Nat → Nat → Nat
  | 0, _ => 0
  | n+1,k => let w:=2^n
             if k=n then (2^w-1) <<< w else dbl w (stripe n k)
theorem stripe_lt (d k : Nat) : stripe d k < 2^(2^d) := by
  induction d with
  | zero => simp [stripe]
  | succ d ih =>
    simp only [stripe,pow_succ]
    split
    · rw [Nat.shiftLeft_eq, Nat.mul_two, pow_add]
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      have h : 0 < 2^(2^d) := by positivity
      omega
    · simpa only [Nat.mul_comm 2] using dbl_lt ih
theorem stripe_bit {d k i : Nat} (hk : k<d) (hi : i<2^d) :
    (stripe d k).testBit i = i.testBit k := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    have top : i < 2 * 2^d := by simpa [pow_succ,Nat.mul_comm] using hi
    by_cases eq : k=d
    · subst k
      simp only [stripe,if_pos rfl,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      by_cases high : 2^d ≤ i
      · let lo:=i-2^d
        have hlo : lo < 2^d := by dsimp [lo]; omega
        have rep : i=2^d+lo := by dsimp [lo]; omega
        have bit : i.testBit d = true := by
          rw [rep,Nat.testBit_eq_decide_div_mod_eq]
          have hd : (2^d+lo)/2^d=1 := by
            rw [add_comm,Nat.add_div_right _ (by positivity),Nat.div_eq_of_lt hlo]
          simp [hd]
        simp [high,show i-2^d<2^d by omega,bit]
      · simp [high,Nat.testBit_lt_two_pow (show i<2^d by omega)]
    · have kd : k<d := by omega
      simp only [stripe,if_neg eq]
      rw [dbl_bit (stripe_lt _ _) top,ih kd (Nat.mod_lt _ (by positivity)),Nat.testBit_mod_two_pow]
      simp [kd]
end PhaseCut


namespace PhaseCut.Literal
set_option maxRecDepth 60000
set_option maxHeartbeats 0
def code (m : Nat) (b : Bool) := Nat.bit b m
theorem code_bound {m : Nat} (hm : m<4096) (b : Bool) : code m b<8192 := by
  cases b <;> simp [code,Nat.bit] <;> omega
theorem seed_spec : seed = (2^8192-1) ^^^ stripe 13 0 := by decide +kernel
theorem axis_spec : axes.all (fun q => q.1<12 && q.2 == stripe 13 (q.1+1))=true := by decide +kernel
def rebuild (m : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i,_)::l => (if m.testBit i then 2^i else 0) ^^^ rebuild m l
def rebuildSmall (m : Nat) : List Nat → Nat
  | [] => 0
  | i::l => (if m.testBit i then 2^i else 0) ^^^ rebuildSmall m l
theorem rebuild_map (m : Nat) (l : List (Nat×Nat)) :
    rebuild m l = rebuildSmall m (l.map Prod.fst) := by
  induction l with
  | nil => rfl
  | cons e t ih => cases e; simp only [rebuild,List.map_cons,rebuildSmall,ih]
theorem rawAxes : axes.map Prod.fst=List.range 12 := by decide +kernel
theorem reconstruct : ∀ m : Fin 4096, rebuildSmall m.val (List.range 12) = m.val := by decide +kernel
theorem read_seed (m : Nat) (b : Bool) (hm : m<4096) :
    seed.testBit (code m b) = !b := by
  have sm := code_bound hm b
  rw [seed_spec,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    stripe_bit (by decide : 0<13) (by exact sm)]
  change Nat.bit b m < 8192 at sm
  simp [code,sm,Nat.testBit_bit_zero]
theorem read_code (par : Nat → Nat → Bool)
    (zero : ∀ x, par x 0=false) (linear : ∀ x m n, par x (m ^^^ n) = (par x m ^^ par x n))
    (unit : ∀ x j, j<12 → par x (2^j) = x.testBit j)
    (m x : Nat) (b : Bool) (hm : m<4096) : (face x).testBit (code m b) = decide (par x m=b) := by
  have aux (l : List (Nat×Nat)) (h : ∀ e ∈ l, e.1 < 12 ∧ e.2 = stripe 13 (e.1+1)) :
      (toggles x l).testBit (code m b) = (par x (rebuild m l) ^^ !b) := by
    induction l with
    | nil => simp [toggles,rebuild,zero,read_seed _ _ hm]
    | cons e l ih =>
      obtain ⟨i,p⟩ := e
      obtain ⟨hi,eq⟩ := h (i,p) (by simp)
      have ii := ih (fun e he => h e (by simp [he]))
      have coord : p.testBit (code m b) = m.testBit i := by
        change p = stripe 13 (i+1) at eq
        have hh : i+1<13 := by change i<12 at hi; omega
        rw [eq,stripe_bit hh (code_bound hm b)]
        simp [code,Nat.testBit_bit_succ]
      simp only [toggles,rebuild,Nat.testBit_xor,ii,linear]
      cases xx : x.testBit i <;> cases mm : m.testBit i <;>
        simp [xx,mm,coord,unit _ _ hi,zero] <;> cases b <;> simp_all
  have ax : ∀ e ∈ axes, e.1<12 ∧ e.2=stripe 13 (e.1+1) := by
    intro e he; simpa using List.all_eq_true.mp axis_spec e he
  have restored : rebuild m axes=m := by simpa [rebuild_map,rawAxes] using reconstruct ⟨m,hm⟩
  have e := aux axes ax
  rw [restored] at e
  change (toggles x axes).testBit (code m b) = _
  rw [e]
  cases par x m <;> cases b <;> decide
end PhaseCut.Literal

namespace PhaseCut.Literal
theorem universe_bit {j : Nat} (lo : 2≤j) (hi : j<8192) : universeWord.testBit j=true := by
  have eq : universeWord=(2^8192-1)^^^3 := by decide +kernel
  have zeros : (3:Nat).testBit j=false := Nat.testBit_lt_two_pow
    (lt_of_lt_of_le (by decide : 3 < 2^2) (Nat.pow_le_pow_right (by decide) lo))
  simp [eq,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hi,zeros]

end PhaseCut.Literal

namespace CartLedger
def cup (cell : Nat → Nat) (ls : List Nat) := ls.foldr (fun x a => cell x ||| a) 0
def cap (cell : Nat → Nat) (all : Nat) (ls : List Nat) := ls.foldr (fun x a => cell x &&& a) all
def wide (w : Nat) := w ||| (w >>> 1)
theorem cupHit (cell : Nat → Nat) (ls : List Nat) (i : Nat) :
    (cup cell ls).testBit i=true ↔ ∃ x∈ls, (cell x).testBit i=true := by
  induction ls with
  | nil => simp [cup]
  | cons a as ih =>
    change ((cell a) ||| cup cell as).testBit i=true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    simp
theorem capHit (cell : Nat → Nat) (all : Nat) (ls : List Nat) (j : Nat) (hj : all.testBit j=true)
    (h : ∀ x∈ls, (cell x).testBit j=true) : (cap cell all ls).testBit j=true := by
  induction ls with
  | nil => exact hj
  | cons a as ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun x hx => h x (by simp [hx]))
    change ((cell a) &&& cap cell all as).testBit j=true
    simp [Nat.testBit_and,h₁,h₂]
theorem tariff {cell : Nat → Nat} {all f i j : Nat} (ls : List Nat)
    (hj : all.testBit j=true) (paid : cap cell all ls=0)
    (cover : ∀ x,(cell x).testBit f=true ∨ (cell x).testBit (f+1)=true ∨
      (cell x).testBit i=true ∨ (cell x).testBit j=true) :
    (wide (cup cell ls)).testBit f=true ∨ (cup cell ls).testBit i=true := by
  by_cases root : (wide (cup cell ls)).testBit f=true
  · exact Or.inl root
  right
  by_contra missed
  have last : ∀ x∈ls, (cell x).testBit j=true := by
    intro x hx
    rcases cover x with e|e|e|e
    · have bad := (cupHit cell ls f).mpr ⟨x,hx,e⟩
      exact False.elim (root (by simp [wide,Nat.testBit_or,bad]))
    · have bad := (cupHit cell ls (f+1)).mpr ⟨x,hx,e⟩
      have also : (cup cell ls).testBit (1+f)=true := by simpa only [Nat.add_comm 1 f] using bad
      exact False.elim (root (by simp [wide,Nat.testBit_or,Nat.testBit_shiftRight,bad,also]))
    · have bad := (cupHit cell ls i).mpr ⟨x,hx,e⟩
      exact False.elim (missed bad)
    · exact e
  have bad := capHit cell all ls j hj last
  simp [paid] at bad
inductive Tree where
  | done
  | branch (boards : List Nat) (l r : Tree)
def audit (cell : Nat → Nat) (all : Nat) (leaf : Nat → Nat → Bool) : Tree → Nat → Nat → Bool
  | .done, roots, signed => leaf roots signed
  | .branch ls l r, roots, signed =>
    let w := cup cell ls
    let yes := roots &&& wide w
    (cap cell all ls == 0) && audit cell all leaf l yes signed &&
      audit cell all leaf r (roots ^^^ yes) (signed &&& w)
theorem verified {cell : Nat → Nat} {all f i j : Nat} {leaf : Nat → Nat → Bool}
    {K : Nat → Nat → Prop} (finish : ∀ a b, leaf a b=true → a.testBit f=true →
      b.testBit i=true → K f i) (hj : all.testBit j=true)
    (cover : ∀ x,(cell x).testBit f=true ∨ (cell x).testBit (f+1)=true ∨
      (cell x).testBit i=true ∨ (cell x).testBit j=true) (tree : Tree) :
    ∀ a b, audit cell all leaf tree a b=true → a.testBit f=true → b.testBit i=true → K f i := by
  induction tree with
  | done => exact finish
  | branch ls l r ihl ihr =>
    intro a b ok ra sb
    simp only [audit,Bool.and_eq_true,beq_iff_eq] at ok
    by_cases h : (wide (cup cell ls)).testBit f=true
    · apply ihl _ _ ok.1.2 _ sb
      simp [Nat.testBit_and,ra,h]
    · have h₂ := (tariff ls hj ok.1.1 cover).resolve_left h
      apply ihr _ _ ok.2
      · simp [Nat.testBit_xor,Nat.testBit_and,ra,h]
      · simp [Nat.testBit_and,sb,h₂]
end CartLedger

namespace PhaseCut.Literal
open CartLedger
def roots : Array Nat := #[7,56,448,3584]
def headOf (r : Fin 4) := roots[r.val]?.getD 0
def normals : Array Nat := #[113,897,7169,126,910,7182,15,897,7169,126,1008,7280,15,113,7169,910,1008,8064,15,113,897,7182,7280,8064]
def dirOf (r : Fin 4) (i : Fin 6) := normals[6*r.val+i.val]?.getD 0
def dirMask (r : Fin 4) := (List.finRange 6).foldr (fun i w => 2^(dirOf r i) ||| w) 0
def terminal (a b : Nat) := (a==0 || b==0) || (List.finRange 4).any fun r =>
  a==2^(2*headOf r) && ((b &&& dirMask r)==b)
def rootWord := universeWord &&& seed
def bdList : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,z => z%4096 :: bdList n (z>>>12)
def blocks : Nat → Nat → Array Tree → Array Tree
  | 0,_,arr => arr
  | n+1,z,arr =>
    let t:=z%2^104
    let row:=bdList (t%8) (t>>>3)
    let l:=(arr[(t>>>87)%256]?).getD .done
    let r:=(arr[(t>>>95)%256]?).getD .done
    blocks n (z>>>104) (arr.push (.branch row l r))
def load (n w : Nat) : Tree := ((blocks n w #[.done])[n]?).getD .done
abbrev valid (t : Tree) (a b : Nat) := audit quick universeWord terminal t a b=true
theorem splice {xs : List Nat} {a b : Nat} {l r : Tree}
    (empty : cap quick universeWord xs=0)
    (L : valid l (a &&& wide (cup quick xs)) b)
    (R : valid r (a ^^^ (a &&& wide (cup quick xs))) (b &&& cup quick xs)) :
    valid (.branch xs l r) a b := by
  simp only [valid,audit,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨empty,L⟩,R⟩
set_option maxRecDepth 100000
set_option maxHeartbeats 0
end PhaseCut.Literal

namespace PhaseCut.Literal
open PEqualNP.Outside.L_pcx_118.Linear
abbrev Claim := Fin 22 × Nat
def home (i : Fin 22) := PEqualNP.Outside.L_pcx_120.Oldest.privatePoints.getD i.val 0
private theorem uniqueHome : ∀ i : Fin 22, (litLabels (home i)).all (fun k => k==i.val+1)=true := by decide +kernel
theorem home_only (i : Fin 22) : isUnique i (home i) := by
  intro k hk
  exact beq_iff_eq.mp (List.all_eq_true.mp (uniqueHome i) k hk)
def offer (f m n : Nat) (s t : Bool) (x : Nat) := (List.finRange 22).flatMap fun i =>
  if i.val+1 ∈ litLabels x then
    (if parity x f=parity (home i) f then [((i,0) : Claim)] else []) ++
    (if parity x m=s ∧ parity (home i) m=s then [((i,1) : Claim)] else []) ++
    (if parity x n=t ∧ parity (home i) n=t then [((i,2) : Claim)] else [])
  else []
theorem offer_real {f m n : Nat} {s t : Bool} {own : Fin 22→Nat} (real : Options parity f m n s t own)
    (x : Nat) : ∃ u ∈ offer f m n s t x, own u.1=u.2 := by
  obtain ⟨i,fail,fees⟩ := real.routed x
  have make (k : Nat) (fee : own i=k)
      (mem : (i,k) ∈ (if parity x f=parity (home i) f then [((i,0) : Claim)] else []) ++
      (if parity x m=s ∧ parity (home i) m=s then [((i,1) : Claim)] else []) ++
      (if parity x n=t ∧ parity (home i) n=t then [((i,2) : Claim)] else [])) :
      ∃ u ∈ offer f m n s t x, own u.1=u.2 := by
    refine ⟨(i,k),List.mem_flatMap.mpr ⟨i,by simp,?_⟩,fee⟩
    simpa only [if_pos fail] using mem
  rcases fees with ⟨fee,stable⟩ | ⟨fee,here,stable⟩ | ⟨fee,here,stable⟩
  · apply make 0 fee
    simp [stable _ (home_only i)]
  · apply make 1 fee
    simp [here,stable _ (home_only i)]
  · apply make 2 fee
    simp [here,stable _ (home_only i)]
def compatible (u v : Claim) := decide (u.1=v.1 → u.2=v.2)
def coherent (A B C : List Claim) :=
  A.any fun a => B.any fun b => C.any fun c => compatible a b && compatible a c && compatible b c
theorem retain {f m n : Nat} {s t : Bool} {own : Fin 22→Nat} (real : Options parity f m n s t own)
    (x y z : Nat) : coherent (offer f m n s t x) (offer f m n s t y) (offer f m n s t z)=true := by
  obtain ⟨a,ha,pa⟩ := offer_real real x
  obtain ⟨b,hb,pb⟩ := offer_real real y
  obtain ⟨c,hc,pc⟩ := offer_real real z
  have pair (u v : Claim) (p : own u.1=u.2) (q : own v.1=v.2) :
      compatible u v=true := decide_eq_true (fun e => p.symm.trans ((congrArg own e).trans q))
  exact List.any_eq_true.mpr ⟨a,ha,List.any_eq_true.mpr ⟨b,hb,List.any_eq_true.mpr
    ⟨c,hc,by simp [pair a b pa pb,pair a c pa pc,pair b c pb pc]⟩⟩⟩
def triples : Array (Nat×Nat×Nat) := #[(3,3,3),(3,3,3),(3,3,3),(70,518,14),(67,67,67),(515,515,515),(3,3,3),(3,3,3),(3,3,3),(11,11,11),(14,518,70),(515,515,515),(3,3,3),(3,3,3),(3,3,3),(11,11,11),(67,67,67),(14,70,518),(70,518,14),(11,11,11),(11,11,11),(11,11,11),(75,75,75),(523,523,523),(67,67,67),(14,518,70),(67,67,67),(75,75,75),(67,67,67),(579,579,579),(515,515,515),(515,515,515),(14,70,518),(523,523,523),(579,579,579),(515,515,515),(24,24,24),(24,24,24),(24,24,24),(112,560,14),(88,88,88),(536,536,536),(24,24,24),(24,24,24),(24,24,24),(25,25,25),(28,560,112),(536,536,536),(24,24,24),(24,24,24),(24,24,24),(25,25,25),(88,88,88),(28,112,560),(112,560,14),(25,25,25),(25,25,25),(25,25,25),(89,89,89),(537,537,537),(88,88,88),(28,560,112),(88,88,88),(89,89,89),(88,88,88),(600,600,600),(536,536,536),(536,536,536),(28,112,560),(537,537,537),(600,600,600),(536,536,536),(192,192,192),(192,192,192),(192,192,192),(224,896,70),(200,200,200),(704,704,704),(192,192,192),(192,192,192),(192,192,192),(193,193,193),(196,896,112),(704,704,704),(192,192,192),(192,192,192),(192,192,192),(193,193,193),(200,200,200),(196,224,896),(224,896,70),(193,193,193),(193,193,193),(193,193,193),(201,201,201),(705,705,705),(200,200,200),(196,896,112),(200,200,200),(201,201,201),(200,200,200),(712,712,712),(704,704,704),(704,704,704),(196,224,896),(705,705,705),(712,712,712),(704,704,704),(1536,1536,1536),(1536,1536,1536),(1536,1536,1536),(1568,1792,518),(1544,1544,1544),(1600,1600,1600),(1536,1536,1536),(1536,1536,1536),(1536,1536,1536),(1537,1537,1537),(1540,1792,560),(1600,1600,1600),(1536,1536,1536),(1536,1536,1536),(1536,1536,1536),(1537,1537,1537),(1544,1544,1544),(1540,1568,896),(1568,1792,518),(1537,1537,1537),(1537,1537,1537),(1537,1537,1537),(1545,1545,1545),(1601,1601,1601),(1544,1544,1544),(1540,1792,560),(1544,1544,1544),(1545,1545,1545),(1544,1544,1544),(1608,1608,1608),(1600,1600,1600),(1600,1600,1600),(1540,1568,896),(1601,1601,1601),(1608,1608,1608),(1600,1600,1600)]
def pointsOf (r : Fin 4) (i j : Fin 6) := triples[36*r.val+6*i.val+j.val]?.getD (0,0,0)
def badTable (r : Fin 4) (i j : Fin 6) :=
  let p:=pointsOf r i j
  let a:=dirOf r i
  let b:=dirOf r j
  let test:=offer (headOf r) (a/2) (b/2) (a%2==1) (b%2==1)
  coherent (test p.1) (test p.2.1) (test p.2.2)
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
private theorem rows : ∀ r : Fin 4,∀ i j : Fin 6,badTable r i j=false := by decide +kernel
theorem last144 (r : Fin 4) (i j : Fin 6) (own : Fin 22→Nat) :
    ¬ Options parity (headOf r) (dirOf r i/2) (dirOf r j/2)
      (dirOf r i%2==1) (dirOf r j%2==1) own := by
  intro real
  have h := retain real (pointsOf r i j).1 (pointsOf r i j).2.1 (pointsOf r i j).2.2
  change badTable r i j=true at h
  rw [rows] at h
  contradiction
end PhaseCut.Literal

namespace PhaseCut.Literal
open CartLedger PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_118.Linear
def Paid (root k : Nat) := ∃ r : Fin 4,∃ j : Fin 6, root=2*headOf r ∧ k=dirOf r j
theorem mask_some {r : Fin 4} {k : Nat} (h : (dirMask r).testBit k=true) : ∃ j : Fin 6,k=dirOf r j := by
  have aux (xs : List (Fin 6)) :
      (xs.foldr (fun i w => 2^(dirOf r i) ||| w) 0).testBit k=true → ∃ j : Fin 6,k=dirOf r j := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
      rintro (h|h)
      · exact ⟨i,by omega⟩
      · exact ih h
  exact aux _ h
theorem read_terminal {a b root k : Nat} (h : terminal a b=true) (h₁ : a.testBit root=true)
    (h₂ : b.testBit k=true) : Paid root k := by
  simp only [terminal,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at h
  rcases h with (rfl|rfl)|⟨r,_,ar,br⟩
  · simp at h₁
  · simp at h₂
  · rw [ar,Nat.testBit_two_pow,decide_eq_true_eq] at h₁
    have h₃ := congrArg (fun n : Nat => n.testBit k) br
    simp only [Nat.testBit_and,h₂,Bool.true_and] at h₃
    obtain ⟨j,e⟩ := mask_some h₃
    exact ⟨r,j,by omega,e⟩
theorem parity_bit (x m : Nat) (b : Bool) (hm : m<4096) :
    (face x).testBit (Nat.bit b m)=decide (parity x m=b) :=
  read_code parity (fun x => by simp [parity,smear]) (fun x m n => parity_right m n x) parity_unit m x b hm
theorem option_bits {f m n : Nat} {s t : Bool} {own : Fin 22→Nat}
    (fh : f<4096) (mh : m<4096) (nh : n<4096) (R : Options parity f m n s t own) (x : Nat) :
    (quick x).testBit (2*f)=true ∨ (quick x).testBit (2*f+1)=true ∨
      (quick x).testBit (Nat.bit s m)=true ∨ (quick x).testBit (Nat.bit t n)=true := by
  obtain ⟨i,lose,o⟩ := R.routed x
  have size (a : Nat) (b : Bool) (ha : a<4096) : Nat.bit b a<8192 := code_bound ha b
  rcases o with ⟨_,old⟩ | ⟨_,v,old⟩ | ⟨_,v,old⟩
  · have h := allow_cell parity (fun m b => Nat.bit b m) parity_bit size fh lose
        (rfl : parity x f=parity x f) (fun y hy => (old y hy).symm)
    cases phase : parity x f <;> simp_all [Nat.bit,Nat.mul_comm]
  · exact Or.inr (Or.inr (Or.inl (allow_cell parity (fun m b => Nat.bit b m) parity_bit size mh lose v old)))
  · exact Or.inr (Or.inr (Or.inr (allow_cell parity (fun m b => Nat.bit b m) parity_bit size nh lose v old)))
private theorem head_inj : ∀ r s : Fin 4,headOf r=headOf s → r=s := by decide +kernel
theorem decodeDir (m : Nat) (b : Bool) : Nat.bit b m /2=m ∧ ((Nat.bit b m)%2==1)=b := by
  cases b <;> simp [Nat.bit,Nat.add_mod] <;> omega
theorem physical49 {tree : CartLedger.Tree} (all : valid tree rootWord universeWord) :
    ¬ ∃ π : List (LinClause (Fin 4 × Fin 3)), IsLinRefutation (PHP 4 3) π ∧ π.length≤48 := by
  rintro ⟨π,refute,short⟩
  obtain ⟨f,m,n,s,t,own,fl,fh,ml,mh,nl,nh,R⟩ := physicalOptions π refute short
  have marked (p : Nat) (b : Bool) (lo : 0<p) (hi : p<4096) :
      universeWord.testBit (Nat.bit b p)=true := by
    have low : 2 ≤ Nat.bit b p := by cases b <;> simp [Nat.bit] <;> omega
    exact universe_bit low (code_bound hi b)
  have fi : (Nat.bit false f)=2*f := by simp [Nat.bit,Nat.mul_comm]
  have rf : rootWord.testBit (2*f)=true := by
    have uf := marked f false fl fh
    have seedF := read_seed f false fh
    change seed.testBit (Nat.bit false f)=true at seedF
    rw [fi] at uf seedF
    simp only [rootWord,Nat.testBit_and,uf,seedF,Bool.and_self]
  have sys := option_bits fh mh nh R
  have left : Paid (2*f) (Nat.bit s m) := CartLedger.verified
    (K:=Paid) (fun a b e x y => read_terminal e x y) (marked n t nl nh) sys tree _ _ all rf (marked m s ml mh)
  have inv (x : Nat) := (sys x).imp_right (fun h => h.imp_right Or.symm)
  have right : Paid (2*f) (Nat.bit t n) := CartLedger.verified
    (K:=Paid) (fun a b e x y => read_terminal e x y) (marked m s ml mh) inv tree _ _ all rf (marked n t nl nh)
  obtain ⟨r,i,fr,mi⟩ := left
  obtain ⟨q,j,fq,nj⟩ := right
  have hr : r=q := head_inj _ _ (by omega)
  subst q
  have fm : f=headOf r := by omega
  have ma := decodeDir m s
  have nb := decodeDir n t
  rw [mi] at ma
  rw [nj] at nb
  apply last144 r i j own
  simpa only [←fm,ma.1,ma.2,nb.1,nb.2] using R
end PhaseCut.Literal
namespace PhaseCut.Literal
open CartLedger
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s0 : List Nat := [10, 12, 14, 28, 160, 2058]
def w0 := cup quick s0
def rL0 := rootWord &&& wide w0
def rR0 := rootWord ^^^ rL0
def mR0 := universeWord &&& w0
def s1 : List Nat := [392, 640, 768, 1092, 1280, 1792]
def w1 := cup quick s1
def rL1 := rL0 &&& wide w1
def rR1 := rL0 ^^^ rL1
def mR1 := universeWord &&& w1
def s2 : List Nat := [514, 516, 518, 1540, 2058, 2176]
def w2 := cup quick s2
def rL2 := rL1 &&& wide w2
def rR2 := rL1 ^^^ rL2
def mR2 := universeWord &&& w2
def s3 : List Nat := [12, 14, 20, 28, 66, 546]
def w3 := cup quick s3
def rL3 := rL2 &&& wide w3
def rR3 := rL2 ^^^ rL3
def mR3 := universeWord &&& w3
def s4 : List Nat := [14, 170, 1792, 2324]
def w4 := cup quick s4
def rL4 := rL3 &&& wide w4
def rR4 := rL3 ^^^ rL4
def mR4 := universeWord &&& w4
def s5 : List Nat := [70, 338, 1568, 2212]
def w5 := cup quick s5
def rL5 := rL4 &&& wide w5
def rR5 := rL4 ^^^ rL5
def mR5 := universeWord &&& w5
def s6 : List Nat := [518, 2578, 224, 1316]
def w6 := cup quick s6
def rL6 := rL5 &&& wide w6
def rR6 := rL5 ^^^ rL6
def mR6 := universeWord &&& w6
def s7 : List Nat := [112, 338, 1540, 2212]
def w7 := cup quick s7
def rL7 := rL6 &&& wide w7
def rR7 := rL6 ^^^ rL7
def mR7 := universeWord &&& w7
def s8 : List Nat := [560, 2578, 196, 1316]
def w8 := cup quick s8
def rL8 := rL7 &&& wide w8
def rR8 := rL7 ^^^ rL8
def mR8 := universeWord &&& w8
def s9 : List Nat := [20, 896, 1792, 2852]
def w9 := cup quick s9
def rL9 := rL8 &&& wide w9
def rR9 := rL8 ^^^ rL9
def mR9 := universeWord &&& w9
def s10 : List Nat := [132, 1056, 2340, 3072]
def w10 := cup quick s10
def rL10 := rL9 &&& wide w10
def rR10 := rL9 ^^^ rL10
def mR10 := universeWord &&& w10
def s11 : List Nat := [68, 544, 2340, 2560]
def w11 := cup quick s11
def rL11 := rL10 &&& wide w11
def rR11 := rL10 ^^^ rL11
def mR11 := universeWord &&& w11
def s12 : List Nat := [514, 624, 904, 2706]
def w12 := cup quick s12
def rL12 := rL11 &&& wide w12
def rR12 := rL11 ^^^ rL12
def mR12 := universeWord &&& w12
def s13 : List Nat := [17, 897, 3137, 1173]
def w13 := cup quick s13
def rL13 := rL12 &&& wide w13
def rR13 := rL12 ^^^ rL13
def mR13 := universeWord &&& w13
def s14 : List Nat := [78, 113, 640, 1236]
def w14 := cup quick s14
def rL14 := rL13 &&& wide w14
def rR14 := rL13 ^^^ rL14
def mR14 := universeWord &&& w14
def s15 : List Nat := [526, 3081, 80, 1180]
def w15 := cup quick s15
def rL15 := rL14 &&& wide w15
def rR15 := rL14 ^^^ rL15
def mR15 := universeWord &&& w15
def s16 : List Nat := [12, 1236, 1280, 2212]
def w16 := cup quick s16
def rL16 := rL15 &&& wide w16
def rR16 := rL15 ^^^ rL16
def mR16 := universeWord &&& w16
def s17 : List Nat := [544, 640, 768, 1187, 1612]
def w17 := cup quick s17
def rL17 := rL16 &&& wide w17
def rR17 := rL16 ^^^ rL17
def mR17 := universeWord &&& w17
def s18 : List Nat := [68, 528, 560, 1056, 1568]
def w18 := cup quick s18
def rL18 := rL17 &&& wide w18
def rR18 := rL17 ^^^ rL18
def mR18 := universeWord &&& w18
def s19 : List Nat := [1, 2, 3, 66, 528]
def w19 := cup quick s19
def rL19 := rL18 &&& wide w19
def rR19 := rL18 ^^^ rL19
def mR19 := universeWord &&& w19
def s20 : List Nat := [169, 1032, 618, 2148]
def w20 := cup quick s20
def rL20 := rL19 &&& wide w20
def rR20 := rL19 ^^^ rL20
def mR20 := universeWord &&& w20
def s21 : List Nat := [281, 2056, 604, 1106]
def w21 := cup quick s21
def rL21 := rL20 &&& wide w21
def rR21 := rL20 ^^^ rL21
def mR21 := universeWord &&& w21
def s22 : List Nat := [1068, 160, 2346, 2121]
def w22 := cup quick s22
def rL22 := rL21 &&& wide w22
def rR22 := rL21 ^^^ rL22
def mR22 := universeWord &&& w22
def s23 : List Nat := [898, 136, 1425, 1316]
def w23 := cup quick s23
def rL23 := rL22 &&& wide w23
def rR23 := rL22 ^^^ rL23
def mR23 := universeWord &&& w23
def s24 : List Nat := [1348, 272, 2402, 2121]
def w24 := cup quick s24
def rL24 := rL23 &&& wide w24
def rR24 := rL23 ^^^ rL24
def mR24 := universeWord &&& w24
def s25 : List Nat := [2241, 96, 716, 658]
def w25 := cup quick s25
def rL25 := rL24 &&& wide w25
def rR25 := rL24 ^^^ rL25
def mR25 := universeWord &&& w25
def s26 : List Nat := [3082, 1088, 3217, 2324]
def w26 := cup quick s26
def rL26 := rL25 &&& wide w26
def rR26 := rL25 ^^^ rL26
def mR26 := universeWord &&& w26
def s27 : List Nat := [1569, 768, 1612, 1162]
def w27 := cup quick s27
def rL27 := rL26 &&& wide w27
def rR27 := rL26 ^^^ rL27
def mR27 := universeWord &&& w27
def s28 : List Nat := [1360, 593, 2049, 1250, 35]
def w28 := cup quick s28
def rL28 := rL27 &&& wide w28
def rR28 := rL27 ^^^ rL28
def mR28 := universeWord &&& w28
def s29 : List Nat := [560, 1090, 1094, 132, 196]
def w29 := cup quick s29
def rL29 := rL28 &&& wide w29
def rR29 := rL28 ^^^ rL29
def mR29 := universeWord &&& w29
def s30 : List Nat := [68, 560, 1568, 2161]
def w30 := cup quick s30
def rL30 := rL29 &&& wide w30
def rR30 := rL29 ^^^ rL30
def mR30 := universeWord &&& w30
def s31 : List Nat := [70, 196, 544, 2147]
def w31 := cup quick s31
def rL31 := rL30 &&& wide w31
def rR31 := rL30 ^^^ rL31
def mR31 := universeWord &&& w31
def s32 : List Nat := [96, 518, 782, 1540]
def w32 := cup quick s32
def rL32 := rL31 &&& wide w32
def rR32 := rL31 ^^^ rL32
def mR32 := universeWord &&& w32
def s33 : List Nat := [516, 112, 224, 817]
def w33 := cup quick s33
def rL33 := rL32 &&& wide w33
def rR33 := rL32 ^^^ rL33
def mR33 := universeWord &&& w33
def s34 : List Nat := [14, 28, 768, 810]
def w34 := cup quick s34
def rL34 := rL33 &&& wide w34
def rR34 := rL33 ^^^ rL34
def mR34 := universeWord &&& w34
def s35 : List Nat := [2, 30, 132, 518, 624]
def w35 := cup quick s35
def rL35 := rL34 &&& wide w35
def rR35 := rL34 ^^^ rL35
def mR35 := universeWord &&& w35
def s36 : List Nat := [1, 29, 68, 1029, 1192]
def w36 := cup quick s36
def rL36 := rL35 &&& wide w36
def rR36 := rL35 ^^^ rL36
def mR36 := universeWord &&& w36
def s37 : List Nat := [1, 43, 66, 2051, 2328]
def w37 := cup quick s37
def rL37 := rL36 &&& wide w37
def rR37 := rL36 ^^^ rL37
def mR37 := universeWord &&& w37
def s38 : List Nat := [1024, 3075, 2064, 3136, 78]
def w38 := cup quick s38
def rL38 := rL37 &&& wide w38
def rR38 := rL37 ^^^ rL38
def mR38 := universeWord &&& w38
def s39 : List Nat := [680, 608, 2384, 35, 2051]
def w39 := cup quick s39
def rL39 := rL38 &&& wide w39
def rR39 := rL38 ^^^ rL39
def mR39 := universeWord &&& w39
def s40 : List Nat := [5, 14, 645, 1125, 2563]
def w40 := cup quick s40
def rL40 := rL39 &&& wide w40
def rR40 := rL39 ^^^ rL40
def mR40 := universeWord &&& w40
def s41 : List Nat := [40, 49, 680, 1132, 2584]
def w41 := cup quick s41
def rL41 := rL40 &&& wide w41
def rR41 := rL40 ^^^ rL41
def mR41 := universeWord &&& w41
def t42 := load 96 0x2f980000005602a61a80c08a052f000004c02c09c31c00c40c0e2e800000004a8aa11d01c40c0d2e0000000046a1711c006a0c4d2d800000004609c187206e0c452d000000004a82712b00c08c052c80000000470ad09b80730c452c000000001c21c007086e0a1d2b800000002c41a89c806206052b000000002641c00b50c60c2d2a800000004c52a19c30b90c0d2a000000005a89d416a1c19c0529800000006df2c4a621d10c4529000000006a04c09c41c30c452880000669da896a0cc0a98c4628000000006621ca0728c70c0d27800000004c41709d00a10a0527000006bcad0aa8ac4aa31c0626800000004a12c41d81a50c0d260000000046da661d40c58c4525800004684c51c11c00b08c8e25000000006b2ab0a6b1a10c4524800002a22a09c00b50c40a0e24000000004c52b00d88a50c0d23800004b34c42d09b11c2060623000000004c5bc8ab01c08c0d22800004c0aa29680c60c50c4622000000004b14652d29a80c0d21800002a8aa09d81c00718a5621000000002a12c01c00d88c6520800000004c01c21c00d88715200000000066c4711701c00c0d1f800004c0aa61d01610c40a261f000001cc1c21c00b10aa86361e800000004612a186e0c406451e000004a02c4ac09d10c50c461d8000000037c9aa1c10c88a051d000005a8ab08b18c88c48c0e1c80000000460ac21b11a40c451c000004682712d08710ca0a061b800004641b11a507086e0c061b000000005d64a01c00c40c0d1a800006622b41a81c08c48c0e1a000000002a11aa1c80d48c0d19800000004c5ac49d01a90c0d19000000006b42b42a11700c0d18800000006b42b09a91620c4500000007b9660560472ca51c0617800000003a0546528600d0051700000680640e23620604600e1680000000588d41630624600d160000000038a33162030a604d1580000000380e21b1230e60451500000000588351550600e0051480000000390e50d3831360451400000000622620310b0e501d1380000000644528e2830230051300000000344620515606602d1280000000685541e23519600d12000000005a8e3432a621e20511800000006df644b42631604511000000005c0680e24623604510800003c9da8b2a60c509e04610000000003c262a312e07600d0f80000000684330e3050150050f000005dce50d48e44d4362060e80000000581644638525600d0e0000000038db46634605e0450d80000388685621620510e08e0d000000005d2d50b4b52160450c80000542540e20515604500e0c00000000685550618d05600d0b80000593684650d3162230060b00000000685e68d50620e00d0a80000680d42b2860660560460a00000000591385652d28600d0980000548d40e38620311d0560900000000541640620618e0650880000000680622620618b11508000000003cc391330620600d0780000680d466303216045026070000062c62262051150ab0360680000000381541b0e60430450600000580644e40e316056046058000000037cd2a621608d00505000005a8d50d11e08e04e00e0480000000380e4253152460450400000388351650b1160a50060380000384531525310b0e600603000000006b6580620604600d02800003c2554528620e04e00e020000000054152a628614e00d0180000000685e44e30529600d01000000005d4554541330600d00800000005d4550d29322604500000005f93c03a0392d856206
private theorem p42 : valid t42 rL41 universeWord := by decide +kernel
def t43 := load 47 0x170000041821891b118038018e1680000000454a15198138018d160000000044e18d11804e038d158000000040c91988e06e0385150000000045428d2940188185148000000048ca989d408f0385140000000011a11808c86e015d138000000023815495800e00c5130000000022c1180b503a01ad128000000043921591b0d5018d12000000005549b814e119918511800000006fb238a0e1990385110000000061441893811b0385108000064dd5494e0780558386100000000060e15a08e83b018d0f8000000043818c99801501450f000006f4a98a54a38a1711860e800000004152381d8135018d0e0000000046da2e1b803983850d8000044c439119118094858e0d00000000696a94a4f11503850c800002162149180b5038014e0c000000004392940d8835018d0b8000049743829899511a00c60b00000000439b58a94118818d0a80000418a1694c03a03903860a0000000049542d29a954018d0980000254a149d811808d835609000000002152181180d883a5088000000041811a1180d888d5080000000066c48d18c118018d0780000418a3619810d0380166070000017811a11809505680f6068000000040d21586e03802c50600000414238a18999039038605800000003ec95611905881450500000554a94895858838818e048000000040ca1a1951340385040000044c28d29888d05a0146038000042c19513508c86e018603000000005ba414118038018d028000060e2b4154118838818e02000000002151561580b8818d0180000000439a38998155018d01000000006b42b421518c018d00800000006b429495510e038500000007d560c50c48ec351186
private theorem p43 : valid t43 rR41 mR41 := by decide +kernel
def t41 := Tree.branch s41 t42 t43
private theorem p41 : valid t41 rL40 universeWord := splice (by decide +kernel) p42 p43
def t44 := load 46 0x168000040320711b10302300761600000409c05903071823005e158000000042318598300a802d1500000000442a89a828070035148000000045198990305182751400000000485a871c2899823513800000002219030aa8330175130000000060a98b04e83b0075128000000040590f091871823512000006e6a87246a2721a9036118000000048ac29a97142807511000000006a2a8694a91182351080000000409a0e871823021d100000064dd4695186304e82360f800000002334418c703180750f0000000011310308587180ed0e8000000046da319a302f02350e000000005469a315190f10350d8000000042f22718314a80750d0000000020aa031030c703350c80000611aa294290702700760c0000049ac2328718a913001e0b80000000602c0712311b02350b00000441c2b10b10308684760a8000000023742714319180750a0000000042b2828c702a8075098000000061195309583b0075090000040721694183302b02360880000402a2720718b02b023608000000004031131030c7089d0780000407232983109823012e070000016311310308a856819e0680000000661c8998190300750600000000696a86a5990a82350580000000405a1318a92282350500000246a069c310308d82ae048000000036b201903023007504000000003e595290b047002d0380000441a89a87089853002e030000042198a92a88587180360280000546a8688e8470270076020000000042b20e91b0ca8075018000000042f347282907007501000000006a2aa2a0a981807500800000006fb22721198b023500000007cae01d01c95c2a9036
private theorem p44 : valid t44 rR40 mR40 := by decide +kernel
def t40 := Tree.branch s40 t41 t44
private theorem p40 : valid t40 rL39 universeWord := splice (by decide +kernel) p41 p44
def t45 := load 29 0xe00000000011c0114122900550d8000000042619201182100550d00000000000384c4100545440c8000000000008948417090140c0000000000020542419a08140b80000000692a89a51a0210150b000000000002c984229458840a800000000004322348051d040a0000000016694b24704088150980000000000296081d289094090000000049ac49a8980a0055088000000048616601138423450800000000401e014a843042c50780000000011970c012451c450700000000000141184632011406800000001aa2348290214545060000058a92e484c24984811605800000002514b1008d5019850500000000401c0145602b005504800000002a49010610051c4504000000002b2011984c4142450380000000000330c090216844030000000030304a544811550502800000004412009a8d281845020000000024223482101929450180000002992240848c494246010000000019a438805484438500800000004011410814c443850000000000426449a51881a115
private theorem p45 : valid t45 rR39 mR39 := by decide +kernel
def t39 := Tree.branch s39 t40 t45
private theorem p39 : valid t39 rL38 universeWord := splice (by decide +kernel) p40 p45
def t46 := load 31 0xf000000006a0044838e00d0050e8000000000041148a648c4040e00000000000184d9140854240d800000000a5550028e08c0150d0000000029035162051150a50c80000000135154944b5121050c00000000166170930d5244050b80000000000685030e2020a40b00000000389066031825600d0a80000000185d5024221260450a0000000000025028968620240980000000000044928e28600c09000006c8c9148948802520060880000000084a503426314085080000000028a63212ae06600d0780000000389684440408600d07000000004d30c4966604600d06800004c1084b59126208500606000000000c4c51031c0a600d0580000000491359452610c085050000000068445002ae08e00d04800000006d292e12ae204085040000000006645024a044e205038000000049140a3803102505030000000048820203082a844d028000000012a946944b4a2025020000000048a411380302242501800000001a51a8928b8928050100000000659c4003892e4015008000000038944a24a02e408500000000000a54912886846205
private theorem p46 : valid t46 rR38 mR38 := by decide +kernel
def t38 := Tree.branch s38 t39 t46
private theorem p38 : valid t38 rL37 universeWord := splice (by decide +kernel) p39 p46
def t47 := load 30 0xe8000000060199047001180350e0000000000048a45020082940d8000000000020514913182140d00000000000190432421811c0c80000000240946c0184702b50c0000000068414343003180550b800000001409984a8484081d0b00000000128b4b144911a00d0a80000000000108a24a51840c0a00000000228c49c3a089811d0980000000000285c50401828c090000000014290145404a851d0880000000226d88454484011d080000000020710143204682ad0780000000296143108848881d070000000029014090ac458215068000000024512940186102950600000331a45225221484000e0580000000226a81901021011d0500000000220d884aa430401d0480000000128a6b224831840d040000000034d39058a081811d0380000000190111c3849100550300000000359caa43a40182150280000305290166c8a02080360200000000000140992438005401800000001759014704aa00550100000000245166949051821500800000001454704aa401851d0000000000684245220a81c01d
private theorem p47 : valid t47 rR37 mR37 := by decide +kernel
def t37 := Tree.branch s37 t38 t47
private theorem p37 : valid t37 rL36 universeWord := splice (by decide +kernel) p38 p47
def t48 := load 34 0x10800000006029482a800a80351000000000193142c0088080ad0f8000000000040619212a82240f00000000000245228102084c0e80000000425b5028c24400ad0e00000000480985a0288703350d80000000424c97184a06810d0d000000001c8288244022042d0c80000000130d9318490ac00d0c0000000064418322802a80650b80000000430a92a3905280ad0b00000000448180911a8682250a8000000040725991302201350a00000000000446a88202830c098000000044d183110890842d09000000004861322028a20325088000000042a902052846890d080000000000018094923800640780000000425932130a7002250700000000644486420c42a02d068000052ac86426422244000e060000000059654835104280ad0580000000425c4290202200ad050000000044d122292a3900650480000000180958270244042d040000000018190228c09188ad03800005064481a5a510208036030000000014810aa3824a006502800000001ae9022a8271006502000000004861a599208a8225018000000059aa7123920282250100000000407102229085831d00800000001862a827120288ad0000000000420b50271228202d
private theorem p48 : valid t48 rR36 mR36 := by decide +kernel
def t36 := Tree.branch s36 t37 t48
private theorem p36 : valid t36 rL35 universeWord := splice (by decide +kernel) p37 p48
def t49 := load 29 0xe000000005032241c4007002d0d80000000292a2340108100750d0000000000028122495400a40c8000000000042418498300740c000000002514891030c108950b800000002a418412804202350b00000000292259c5211300a50a80000000281a0218c09188750a0000000040aa02144889851d098000000052828294404700a50900000000449b3018c128007508800000002514d2c49047081508000000004413301709441035078000000000042b18410305140700000000449c232020420075068000000048a2521030c2052506000006872512912811300026058000000048a2c9a920870425050000000069a6243308230075048000000022420715412600a5040000000042ca82a1109102350380000000281234170128023503000000006971709549030425028000000042428121198b042502000000003302822512241035018000064748a44a442128001601000000002cf2021c417080a5008000000028a1c41709030875000000000052848a4414231035
private theorem p49 : valid t49 rR35 mR35 := by decide +kernel
def t35 := Tree.branch s35 t36 t49
private theorem p35 : valid t35 rL34 universeWord := splice (by decide +kernel) p36 p49
def t50 := load 28 0xd800000004401c014004e051d0d0000000028062022020e211d0c80000000411a0a9c010700e50c0000000028718b185c2d01550b8000000000018715a14000740b00000000431a80231915031d0a8000000000049a38022b00740a0000000044062042041540ad0980000000298c58952a3480e5090000000000056c98003300e408800000000006ce28000d007408000000002801c018009508ad078000000020e180153151851d07000000000003cb38002e0074068000000042aa2b11a08c8075060000000040aa3618c86700e5058000000000040732c94009540500000000405a2b15500e005d04800000000003a6a800470074040000000000044e1c018c80e403800000001d7940058847045d030000000038028018714e10ad02800000004202a022002e031d02000000000006b2980159007401800000000005da38002700e401000000000005269c010b00e4008000000042aa32a2b15a00e500000000000001e69c004e0474
private theorem p50 : valid t50 rR34 mR34 := by decide +kernel
def t34 := Tree.branch s34 t35 t50
private theorem p34 : valid t34 rL33 universeWord := splice (by decide +kernel) p35 p50
def t51 := load 30 0xe80000000302170154102200d0e000000002020c408d05605450d800000000001ca234a0285440d00000000454a94a589d107050c800000002021031020aa05650c000000002704640a819a10150b8000000027010219918d08d50b000000000005d330203887040a800000005014a843840110250a0000000000028e1c410303840980000000000535839038101409000000000005a58c50c4101408800000004542b096603987050800000000458a020958c4838d0780000000470170070238103507000000004c52c62949a507050680000000454a589d006603850600000000302270238202101505800000000002721381030c4405000000000004d2302258838404800000001bf1010c503902d504000000000004383649010aa403800000000001391014aa0a84030000000048ca0228c9a808cd02800000002022389021980c4d0200000000000256202170870401800000000002b0c4d40188c401000000000001c9470854102400800000001010700548390385000000000042c2589a907002c5
private theorem p51 : valid t51 rR33 mR33 := by decide +kernel
def t33 := Tree.branch s33 t34 t51
private theorem p33 : valid t33 rL32 universeWord := splice (by decide +kernel) p34 p51
def t52 := load 27 0xd00000000050038030511212d0c8000000002830220690b10350c0000000007005013332a222d0b80000000286c46a4762a30250b0000000038230214312303850a8000000058558118307003050a000000000006920702471034098000000034203042b429c09d0900000000282d4633090f302508800000000002d9828222a02c0800000000688e50c46d28b025078000000028705040ee04907507000000000005f242b0283024068000000030220a9131070c450600000000050147030423604d0580000000485850445d21405d050000000056fe5095314703850480000000181a47529302101d0400000000286a476223109035038000000000038a038330b02403000000000001b582810b10340280000000050600c09a12a02d0200000000000644a8288c5014018000000053b82860890b109d01000000000001833648285114008000000030221290b1070c4500000000000005514058c43024
private theorem p52 : valid t52 rR32 mR32 := by decide +kernel
def t32 := Tree.branch s32 t33 t52
private theorem p32 : valid t32 rL31 universeWord := splice (by decide +kernel) p33 p52
def t53 := load 28 0xd800000002101181100b1052d0d000000002a10a142312311850c8000000010806204682b02350c0000000031021013316a142d0b80000000446a86a471ca06250b000000004a54a142331011050a800000000004d231024702340a0000000026211018b189889d098000000000035b31006602340900000000421a471a9062021d08800000000007b218b108062408000000002102271101830c4d0780000000000659a04046842c0700000000000291a100620234068000000000046a1181708624060000000044721008e8c4827505800000003afad0a3322711850500000000446a471c207082350480000000000252918162023404000000004c8ad0a869a8862503800000000005da31002706240300000000485a102859a1085d02800000001bb9080c882b029d02000000000004233649080b1401800000000007691531100a1401000000002100c0889852842d0080000000062442a2312311850000000000442aa617082f0625
private theorem p53 : valid t53 rR31 mR31 := by decide +kernel
def t31 := Tree.branch s31 t32 t53
private theorem p31 : valid t31 rL30 universeWord := splice (by decide +kernel) p32 p53
def t54 := load 32 0xf80000000062330234022040d0f0000000004260440d21621450e8000000000029428ce0402340e00000000000632548c0c02140d8000000004202302250a21650d00000000685646454d2531050c800000003123101191188c0d0c0000000035002243942d40d50b8000000000038543a02311840b0000000035038450843a02150a800000000a158819808102250a00000000298842415e04918d098000000000013902158a50840900000000000692062258918408800000000001378233111194080000000018c258d2931010c507800000000001b591911802140700000000062350158042021506800000003903303101580235060000000068462831015484250580000000000629390a140224050000000000013a02235131040480000000294550b26119b105040000000048c84244cd2840cd03800000000006c7551118042403000000000002d9a14a14040c02800000000006446045a582140200000000294a58e3030611850180000000294c54a58e3131050100000000042158822438604d008000000053f02160511910d5000000000000019836482150a4
private theorem p54 : valid t54 rR30 mR30 := by decide +kernel
def t30 := Tree.branch s30 t31 t54
private theorem p30 : valid t30 rL29 universeWord := splice (by decide +kernel) p31 p54
def t55 := load 28 0xd8000000000013211006202340d0000000000024219882150840c8000000000024898cc0402b40c00000000564c98910432490d0b800000000004490a131211840b000000000002a939048c08140a8000000006204094924515450a00000000000240889430910409800000000006b2d0804a0814090000000019a02302140610e508800000000001909355523104080000000029423424aa14042d0780000000000251821604918c0700000000000048d8508140c40680000000593271042449251506000000000001122894040234058000019518c42493084210e605000000000002489109100214048000028933024a60640c910604000000000005084848a9023403800000000002a9624138021403000000004d6326110184926502800000000004baa7106211040200000124924040949245104601800000000004321100428424010000000000049226202111840080000000000062236242a1440000000000000438a6a2140624
private theorem p55 : valid t55 rR29 mR29 := by decide +kernel
def t29 := Tree.branch s29 t30 t55
private theorem p29 : valid t29 rL28 universeWord := splice (by decide +kernel) p30 p55
def t56 := load 60 0x1d8000000048a26a010b8815851d0f800000000122008c5019841c80000000011c00a20944808d1c00000000000404c88351040c1b800000004b3425931822040d1b0000000000035028948810141a80000000000108c48296080c1a00000000302826629010e305198000000034b14692a901400d1900000000401811cc425023851880000000000452159008ab04180000000000019a081e45204c1780000000202a00a39085810d17000000002c6159044840c3851680000000401d00cc445044c51600000000424c97184a06810d15800000001cb349200944928d150000068724e489449289010e14800000000002922c50409c841400000000000389420808c3841380000003292121025424c486130000000026b22692a821080d1280000000400a20880ca845451200000000000351404840d8841180000000497425985806008d1100000000685239200a5019851080000000122159040814998510000000001c9200860808aa85000000000044a425931881910d0f0000000010310218c85280a50e8000000020280aa7012818c50e0000000000040622415904240d8000000022514900a82200650d000000000004b3080c2c33040c8000000000023481114428c40c00000000525c33487400a0250b800000001a599348708084250b000000000000321282c520240a800000004649020a20061c450a0000000000044d042b3091240980000000259a92c52811006509000000000004d288144c35040880000000452649c8a4232025080000000018240127135022850780000000000544a8200628c40700000000000528a120226444068000000050309138480a3885060000000000aa021824320065058000000000022942c8061c84050000000000008614423920240480000000282400970b301445040000000048616601138423450380000000011970c012451c45030000000048142c82201a44c5028000000046900a944a8222450200000001949480890a9222460180000000159238806244238501000000002021820422c423850080000351935244a2494480a60000000000225292c8a842c0a5
private theorem p56 : valid t56 rR28 mR28 := by decide +kernel
def t28 := Tree.branch s28 t29 t56
private theorem p28 : valid t28 rL27 universeWord := splice (by decide +kernel) p29 p56
def t57 := load 65 0x2000000000000248b3098030641f91000000000450080a05409c1f000000000a1280190486080d1e80000000000128c49881214c1e00000000000525282084608c1d80000000000224a4e08840d41d000000004b112aa8018008851c800000002a00a120e105111d1c0000000000014912e08440cc1b8000000000024542588091941b0000000046cd24980486490d1a80000000000190645042108c1a0000000014b4aa32a08090ad19800000000004ba050409b0a41900000000000528a90080a11c1880000000248954881508c05d18000000002b20a8135109108d1780000060149430032292204e1700000000000505128a08c20416800000000001d044d0a1330c1600000000450425884083409d15800000005c0052330881311515000000002a02802518c6080d148000000029042012e306108d140000000006212e440248918d1380000000231935084119108d130000000042c980094080918d12800000002a068020e205206d1200000000280190088218a075118000036a146a28a2492888160000000000244ab24b10a84815108000000004ad40404501900510000000005c002905550160050f80000000000289690c0462240f00000000000484432528c00c0e8000000026a27125163242050e00000000184922604600c10d0d800000000c8e30045505400d0d00000000258a3922933091050c8000000000002924554450140c0000000000058885154010640b8000000018655224750a50150b00000000000122184d9111040a8000000038486a051848d0150a0000000006a43012602954050980000000484102051047029509000000004b28a926a50850150880000000384d8842040450150800000000289e3012211250850780000000490c2231038018450700000000490b34c3251140450680000000089130322550c04506000005a5490c84c84048900605800004a0889334a4a104600605000000005b324e2475404045048000000024722b22932610250400000000000251690c2060640380000000486410b80302122503000000002c8ac524538498050280000000588430047505501502000000000a9430851c0650150180000000289c24552247400d0100000000535c2005524e400d0080000000384c2612604e404500000000000c8c909845885405
private theorem p57 : valid t57 rR27 mR27 := by decide +kernel
def t27 := Tree.branch s27 t28 t57
private theorem p27 : valid t27 rL26 universeWord := splice (by decide +kernel) p28 p57
def t58 := load 61 0x1e0e800000091b8020430290051d800000003c003208e30260051d00000000000240a2932620441c8000000000003248638430241c00000000052128521388a0451b8000000048743343252510151b00000000000105128b4a14041a8000000049545645264520451a000000004d0cc6486544940519800000002698724b131030251900000000128944600e20221518800000005448b108a890b025180000000022810105203308651780000000544b50220204302517000000000d0e28086306200d168000000000035088a38010541600000366248a44a4409090061580000000145389487311302515000000000b122812503238051480000000452e2812110931051400000000248a2150854014451380000000000244229330a00c130000026085252cc9110460061280000000248d2ca2930a2045120000000036b49548738020451180000000245208d40501121511000000003502280873063025108000000007222888aa0530251000000000452a24389487200d0f8000000032ea2008e495200d0f00000000544a25125095204500000000000d0a4894435038050e0000000000018402140a11340d8000000006242022412882150d00000000460062418a0a20750c8000000000044949883011a40c0000000000025119302240d40b80000000000491159028212c0b000000005d217096618022050a800000002a402202151140a50a0000000000024a686420610c09800000003a0084e450226065090000000046487024e2122115088000000048929206202802150800000000292970e50821211d078000000015922002c02121550700000000460520418c0a409d0680000000166251c20220030506000000001d93492201289255058000000000048a14b02121640500000000000351424021407404800000000002a419a0626454040000000044724e0282162115038000000006224e4201252155030000000000034a4208285114028000000049128d02231110b5020000000018414b028022913501800000c0292144044c24c096010000000042022403041540ad00800006d0a89c51449251022600000000004894649660701225
private theorem p58 : valid t58 rR26 mR26 := by decide +kernel
def t26 := Tree.branch s26 t27 t58
private theorem p26 : valid t26 rL25 universeWord := splice (by decide +kernel) p27 p58
def t59 := load 59 0x1d0e80000020aaa00840a182051c800000006a01092150a10c051c000000000002514d09800c641b800000000004841921a8880c1b000000000001092452a40a141a80000000000026130cb142041a000000006089d02050a5080d198000000024e44d4494c60845190000000046498612620e08451880000000490982070460424518000000000004a8a112a0026417800000004262b22470aa0a151700000000464b0a211a088a15168000000030a1901261092a051600000000464ca81800840a1515800000004499d01220320a8515000005a5490c84c8420882061480000580c09174a4a0240c061400000000592d0934a0a80a15138000000042430a24e2052a0513000000004091301622b0884512800000004909862a0094086512000000005b324e2472a0084511800000004840222112071095110000000024714b14916602251080000000486090c60062122510000000004a81902070a50a150f800000001b598021524e080d0f000000004909749920b108450000000000608c90c244a82a050e000000002101900502c0a2350d8000000011811018585601150d00000000000488010a21441c0c80000000214015262121181d0c00000000000525212030640c0b80000000000229326110380c0b000000000004d6088441b4240a8000034e12aa44a2494481160a000000000002294258109c140980000000000198469015384c09000000004649100b00109c0d088000000046cd24910432490d08000000002960541a5141140d0780000000000144b4a210381407000000002489a8811540c21d06800000000151a52104909c0d0600000000228949015030010d05800000000004ba084421b2240500000000495146a101100505048000000014b456346010942d0400000000000544a90010a81c038000000051808a38481138150300000000000521144a40c0440280000000488425830013441d02000000002859a50301c1140d018000000c149484086292220e0100000000214610262221222d0080000000015210190432010d0000000000228a964950544115
private theorem p59 : valid t59 rR25 mR25 := by decide +kernel
def t25 := Tree.branch s25 t26 t59
private theorem p25 : valid t25 rL24 universeWord := splice (by decide +kernel) p26 p59
def t60 := load 59 0x1d0d8000001071c00880c184051c80000000250081108911c04d1c0000000000009148a2c8a8041b800000000002049289c80c0c1b000000004502711c00b10aa51a800000005052b01088c888151a00000000135234a24a71050519800000000004c51109c004a419000000004693061119050c0d18800000000001264aa2800b1418000000005c02049188c08a0517800000000002424494d08504170000000044a1d212a8c60c0d168000000030629024a2049c05160000000024a4410a82a029051580000000131c25c24cb108151500000000693604b260c40c0d14800000004694c42800880c0d1400000000404a502621d108851380000681404a791260480a0613000000004912792920d08885128000000049128a1c009808a512000006c8c91489488105040611800000004c429010a8c88c0d1100000000425ab02420520c4510800000006d292e12a9c00885100000000044830612e1089c050f8000000049108a46007025050f0000000048a09146006224250e800000002d9a8011892e08150e0000000046928a24a10e088500000000005054914484c41c050d00000000000250008c22282c0c8000000000e408148229008d0c0000000040c00e4a1122142d0b80000000000432525108540c0b000000000001921a50282a0c0a8000000049744d28d011008d0a0000000031805154480a5425098000000024e185c0810808850900000000000184d9140854240880000000000193005422142c08000000002b4b24908229248d078000000040c408452839008d07000000000002cd050282d8140680000000430c4d24e08c20a5060000000011810814688d00a5058000000049097080a380a22d050000000000e1664082489c0d0480000000000326409028680c0400000595131c84c2498480a6038000000025022682800b282d03000000002a49080680089c0d02800000000004322268089c240200000014192244045449420e018000000000029288c525109401000000004469660281c2180d0080000000000384c48008c42c00000000004081480884c0c235
private theorem p60 : valid t60 rR24 mR24 := by decide +kernel
def t24 := Tree.branch s24 t25 t60
private theorem p24 : valid t24 rL23 universeWord := splice (by decide +kernel) p25 p60
def t61 := load 62 0x1e8f000000411c6004406282051e00000000128040c0640aa1251d80000000000048a4516614041d0000000000011248646406241c800000002281a8c600c88c551c000000006109c8406066040d1b8000000049899a1921a882851b00000000000270c0a46002541a800000002a4d1140ac1086251a000000000004912c51400c8c198000000066011240e0620c051900000000000121224a6a0284188000000022546948707106251800000000511148125112460517800000001252208c41c01485170000000048aa92a922c8840d1680000000349b12591070062516000000002a4a70140044062515800000002121281a146884451500000340a121acc910240c0614800000002489ac94906a0445140000000024894546004c045513800000002c0cb31c10440c151300000366248a44a4441082061280000000270148407066062512000000002929c81210290705118000000022451149540646051100000000245048aa00a11215108000000016e94040e495040d100000000036b49548746004450f800000002a494512541504450000000000610a48a2427046050e8000000023400600558144250e0000000021420422b08c80650d8000000040c40443305480550d0000000000034228948110840c8000000000013000544218340c000000000002341d200e62940b8000000000045214b0052a240b0000000059a18c92e11020450a8000000000034a40484458140a000000000004494d08841c240980000000314030e2900662250900000000491271006381143508800000001d93492041449255080000000042b26a0442a2281507800000000003894240054234070000000040c00e4c0a422235068000000000e26a4041252a150600000018292128028c24c416058000000012e289c042040845050000000040c5044c0c42441d048000000013014b04400698350400000000688a2b2042421835038000000029298ce88805281d030000000042c88c26a282281502800000001c92040640052a1502000000004042240844a1442d018000000000e40422414480550100000698a51c894492890066008000000045142c92e08c1065000000000000019308c648a04c
private theorem p61 : valid t61 rR23 mR23 := by decide +kernel
def t23 := Tree.branch s23 t24 t61
private theorem p23 : valid t23 rL22 universeWord := splice (by decide +kernel) p24 p61
def t62 := load 62 0x1e8f80000012311805001980851e00000000288011140981c20d1d80000000000091452258a1041d00000000000220944958018c1c8000000048828d11809505651c0000000052129414085881151b8000000000043918091804a41b000000002a098092105003851a8000000044d322181921018d1a00000000425a9420a08a0385198000000044d438210050018d190000000032229024a220918518800000004912521180d005251800000000185c25c24c9501151780000000000184c9521005641700000000420a8820e19905051680000611420acd12604801461600000000693620b26038018d158000000044a19a14683a018d1500000000438290142858818d1480000000288222962121038514000000004912cd2920988505138000000052149144843811851300000658c914514501210086128000000069a9661469180505120000000049105240c08c28851180000000000288224942811411000000002d9a101c09660115108000000044d25224a162050510000000002911c0966118098d000000000044832216614091850f00000000000288040c06212c0e80000000062440148245040d0e0000000046006241510610ad0d80000000000486525140508c0d00000000000130a9284240cc0c80000000000490a3484411340c000000006b227126a28014050b800000000001c8296062528c0b0000000046907012e112110d0a80000000000330c48040c0ac0a00000000193271531040911d09800000002b4b24940245248d0900000000000148686081110c088000000000012658a4405114080000000000048622684091a407800000003c008952884250a50700000000484992062044040d068000000026a131c4014005050600000000000306130c10a204058000000000019302140610ac0500000000460640415406405d0480000000000326441044610c040000000049098c842310a06d0380000000288226844043212d030000000042a92e04411a110d028000000023494004c040918d020000000006212e440248918d01800000a0192228029449404e0100000000440148050418c07500800005b1185c30c2493084260000000000484c6926a0702425
private theorem p62 : valid t62 rR22 mR22 := by decide +kernel
def t22 := Tree.branch s22 t23 t62
private theorem p22 : valid t22 rL21 universeWord := splice (by decide +kernel) p23 p62
def t63 := load 59 0x1d0d800000242a1403001580451c800000006141412a101501851c0000000049083240c08c18451b80000000289c49c49498810d1b0000000000041099213503041a800000001c128124083005451a0000000048418ca1409883a51980000000000026184c9540441900000000640998221035010d18800000000001412292340154180000000042629622b05601551780000000000454a812140264170000000042434226a2212145168000000019a1544040840155160000000042cb42281a408155158000000044118410e29483051500000000000248a21110084c148000000042cc5411003001551400000000449998106086054513800000004909322140b003251300000535490c30c3024080461280000000592d4134a0540155120000000045419022303501551180000000184143262240854511000000004909ac9920950305108000000034219012614121451000000000418a4f11a03001a50f80000510c411aca4a02401860f000000001b59102a126a010d0e8000000042c93212626203050e00000000190aa126a21409550000000000640c90c2445421450d0000000044043040805884750c80000000000290400845089c0c0000000054050104e025031d0b80000000501440430486400d0b00000000000245166420070c0a8000000000012528d408046c0a00000000000146a02028851c098000000022b58a16a40082ad090000000059112ac4042040850880000000000245185c008394080000000038c9a4c20486490d0780000000244d52591508481507000000000001a8c50400851c06800000000001a54424040c8c060000000045018012e066028d0580000000290185c04403089d0500000300229190112452044e0480000000248a34c010a8885d0400000000501135440490838d03800000005404c004e045046d030000000000063028d501170c0280000000552508135029028d0200000000151935404039028d018000000018cc20414400838d01000000006a0212170c0107150080000000244a29501404400d000000036a226948944928c016
private theorem p63 : valid t63 rR21 mR21 := by decide +kernel
def t21 := Tree.branch s21 t22 t63
private theorem p21 : valid t21 rL20 universeWord := splice (by decide +kernel) p22 p63
def t64 := load 61 0x1e0e800000481c0c02800e80451d8000000060c18246200e01851d0000000024882921405414451c80000000452a92a92258808d1c0000000000020894912e02841b800000001c244248082808c51b00000000244154c0c05883951a80000000000025144a4e20441a0000000068095842202e008d198000000000018243242c00e41900000000000491442204029418800000002349291254a10285180000000058114812518240c51780000000234d81442c8080e5170000000028214411544c82851680000000234a8c10802800e5160000000022544d43308d00e5158000000029295810504508c5150000032e248a28a284808046148000000029292844d433008d1400000000349b8259108c00e51380000308a82174c91024018613000000001441834a148088c5128000000034f4b143340c0285120000000000028cc4240c0254118000000024892940c068029511000000002245814b142240c5108000000028c14842302e00e5100000000016e9084624b1008d0f8000000024897494904e02850f00000000148c624b140c04e50000000000680a48a2428c40c50e000000006282022008d088650d80000000302280228245200d0d00000000000448200886052c0c800000000004909a8a200a540c00000000000126456210085c0b80000000000130cb12800aa40b0000000038030209502602ad0a80000000000130c52a0208cc0a000000005d235134a44022050980000000484c32302204200d090000000043a198a04086098d08800000000002284c6401030c0800000000000170a8820088ac0780000000433187200890887507000000000003594080528b140680000000484b8934a3102425060000000030212e280248838d05800000006604091a8a020aa505000000003802c0095086085d04800005b1425990984930a026040000000024a2961010aa03350380000000280228210098887503000000000001662812040d0c02800000000006284563021a8c0200000000490c2ca02070846d0180000000448146a04203052d0100000000154a2020c200838d0080000000456302130a88084d0000000500432148109289084e
private theorem p64 : valid t64 rR20 mR20 := by decide +kernel
def t20 := Tree.branch s20 t21 t64
private theorem p20 : valid t20 rL19 universeWord := splice (by decide +kernel) p21 p64
def t65 := load 33 0x10000001d21924d0c9549102860f8000000000014494002900540f00149220204a04200b0020070e8024510802882800880c00870e0024890102502100500180170d8022914004484404086004070d00000000193224240a0404450c8000000012de8620443a498d0c00000305249245229101009e0b8000000048a14010100900850b0000000024d2249d248a80550a800000002209d214510800550a0000024d2492489689490286098000000012810110082800c50900000200140c5200800100060880000000000244940005001c08000000002289404b10288255078000034c94492892192090160700000000632140048825005506800002441924320200080056060000000000016c9014d08284058000024924110814492504160500000000101028001801000d048000000029614114010500550400000000200591105028000d038000000014112810048a000d030000000024d993108028001d02800001681004908488200046020000000034d300552021005501800000002b21659010600055010000000029616c94002100c5008000000024dd8a10845649550000000000300a44a291081015
private theorem p65 : valid t65 rR19 mR19 := by decide +kernel
def t19 := Tree.branch s19 t20 t65
private theorem p19 : valid t19 rL18 universeWord := splice (by decide +kernel) p20 p65
def t66 := load 24 0xb800000000004849a8a92842c0b000000000002295080c4881c0a800000004ba34a21028924a50a0000000000042612aab2062409800000002929481080a50a15090000042ac21984926210031e088000000000034a2041c092340800000000490c3221420402ad0780000000210062033023022507000004491622510d0885822606800000000a142312302211850600000000152a042690360d0d05800000000004272442100c0c0500000000000446b50042a14404800000000006b60a12111084040000000000052e90802302240380000000000490c26408023403000001492cd28c24508482260280000000448480c42b102045020000000000059734a31002240180000000185c0c40802608750100000000548118123032023500800000000004323100c4842c0000000000310204229248a22d
private theorem p66 : valid t66 rR18 mR18 := by decide +kernel
def t18 := Tree.branch s18 t19 t66
private theorem p18 : valid t18 rL17 universeWord := splice (by decide +kernel) p19 p66
def t67 := load 53 0x1a0000000052548a9401801085198d800000000298a80005001c190000000068610204200a0035188000000000042e21002201841800000000650c589d11530885178000000000038a14e1010304170000000024e185c08108088516800000004b112aa801800885160000000000021012582100641580000000000294a85a800064150000000000074d26918000641480000000000485aaa10802241400000000000126e32401044413800000004c8c29b84a9880a513000000000005462101c502241280000487451c2a98010803061200000000600470c29a8000a5118000000045490210104201451100000000000492b2910102841080000000688a989ca18b0505100000000042738491000c00550f800000002a8a9898001400650f000000001b11101080a000a50e8000000058550005003002150e000000000004871519020214000000000034616a15194e14050d0000000038030209884a04750c8000000048945230210810150c0000000000042410108a03340b800000000004912c514008ac0b0000000000028949891003a40a8000000000026a1809080b140a0000000000025143310208d40980000000384b1024e0520515090000000000048a22b1010564088000000030224e1801250555080000000000027118410108740780000000560404ac51020c6507000000006392691401289255068000000049144d10207102b50600000000452b30ad0901051d05800006004522242049848896050000000000054443a3022c5404800000003801a009888a089d040000000028724e10805605150380000000501140184130902503000000002d0a4714004a0335028000000042422b108102833502000000000004522589080394018000000023914010c1010555010000000018014411009508ad00800006d0c49a9128925110260000000000489384b263101225
private theorem p67 : valid t67 rR17 mR17 := by decide +kernel
def t17 := Tree.branch s17 t18 t67
private theorem p17 : valid t17 rL16 universeWord := splice (by decide +kernel) p18 p67
def t68 := load 53 0x1a0c80000000e10a8060051c0519800000003802882801c00055190000000000012738246200641880000000000282130c4000ac180000000000000e62a027620417800000004d634a28025124a5170000000000e005224944ac451680000130b8812654246128061600000000000138b90470010c15800000000002521c01a5818c1500000000000425c892a000ac1480000128d25c059254412806140000000069626a44025124a513800000000001275412a1005413000002d0a70449289006262612800000002cd59144048a4915120000000000025262052c807411800000001d01c81271c00075110000000069298c806424984d10800000000002a028027b006410000000003902c0c70028808d0f8000000000054044035b00640f0000000064d4b128048a49150e8000000000000e1ca1071c040e00000000000138d482a8008c0d80000000000252620525818c0d000000001c21c11389c0018d0000000249248005224944a4060c0000000000054521008a02240b8000000000043028590205040b0000000000049128010200a40a8000000000035091008604240a00000000258a392293309105098000000024714b149166022509000000000002101a484200140880000000000090c861a51804080000000012a946944b4a20250780000000135234a24a7105050700000000665e48e45420224d0680000000000411292258850406000000000005292291800064058000000000040619212a822405000002a4a021c911000a00860480000000669c222449c900a5040000000049138db26100030503800000003a99a51a8a802295030000000024498012a891000d028000054534a05002200600460200000282245224a1208a00460180000280234a02159042000e01000000000002101899448224008000022698014b11010003060000000000000270a101250424
private theorem p68 : valid t68 rR16 mR16 := by decide +kernel
def t16 := Tree.branch s16 t17 t68
private theorem p16 : valid t16 rL15 universeWord := splice (by decide +kernel) p17 p68
def t69 := load 51 0x190d00000000042a9020a80384188000000050118312310203851800000000000490b02050044417800000000004490a831210341700000000000484d28c52a02c168000000059a26a05044924a5160000000000018612ad523024158000018a981c24926050111e1500000124920844149248900e148000000000025143310208d41400000000000286a7020285441380000000000176c0182904441300000000425870050122423512800000005011131071020c451200000289322251610c05902611800000000005d65010510284110000000000018244940088841080000000000490986088103410000000001930c4044480981d0f8000000000017690310205040f00000000000125e0085105040e80000000193038028410911d0e0000000000024408942610240d800000002a803812311210350000000000070044149248942d0c8000000046004202120e118d0c0000000007042022041190750b80000000211c8ac0988102150b000000005d235134a44022050a8000000006232603002850950a00000000440429c2051140e5098000000039238628702111950900000000294b4605020690e50880000000070610a1621320750800000000000287460326310c07800000001a5993487080842507000000000704403262388285068000000000028694b02210ac060000000068518582111310b5058000000046004250a30a214d0500000000154c0d2a02950c0d048000000044722012ce0a4155040000000013882250a508a075038000000048d294a86822508d030000000003030621620e206d028000000043a2149c01588625020000000020712a90b0210815018000000028d022405b10909d010000000043932a022509207500800000000004ba050409b0a40000000000646042220138c05d
private theorem p69 : valid t69 rR15 mR15 := by decide +kernel
def t15 := Tree.branch s15 t16 t69
private theorem p15 : valid t15 rL14 universeWord := splice (by decide +kernel) p16 p69
def t70 := load 48 0x178c0000005401c01400308065170000000040e1109072a000e5168000000000025154008e00741600000000000426146a9600e41580000000448410c0ab80220515000000000005ba28000e00641480000000000430954a9280ac1400000000380220245248a06d1380000000146a8009888480e5130000044910e289098831806612800000004d634a28025124a51200000000490c862a0220046d1180000446c05930926280085e11000000000003a6aa822000ac10800000005481c010708600751000000124904a20245248804e0f8000000000022844113200640f0000000000048638003880ac0e80000000000124a8024200e40e0000000000034a22011890740d800000000001c115614000740d0000000038003a01200600ad0c800001492792702290308066000000000000043538026200e40b800000003802020aa06a054d0b0000000031018014009182750a8000000023a1a91081020c550a0000000059a18c92e1102045098000000038020210104e038d0900000000692a89a51a02101508800000002801899800b108e5080000000047246644710103950780000000310280166158908507000000002202c60660d08c8d0680000000525c33487400a0250600000000454a6621004682e505800000000002875401a50a8c050000000034b14692a901400d04800000003100d08560530475040000000044d102085870829d038000000028714012c8ca095503000000003022d0a6623a1105028000000048d454c469020a8d020000000026615194e14002e5018000000059a18a9020aa033501000000001389020aa0a88475008000000019916a1020a9047500000000003021661101080a95
private theorem p70 : valid t70 rR14 mR14 := by decide +kernel
def t14 := Tree.branch s14 t15 t70
private theorem p14 : valid t14 rL13 universeWord := splice (by decide +kernel) p15 p70
def t71 := load 53 0x1a0d8000006204304202a000a5198000000000e00a2072051c05190000000000024a4c6180051c18800000004ba3261801309265180000000000e0089492291a85178000000000000e54604ad404170000025138424a62246098061680000000000255390470011416000000000001322a02cd00ac158000000052ccd0980486490d15000000000002088514849804148000000059328d00a449289514000000002b02a424aaa000ad13800001b117042498480a162613000000001ace90c20486490d128000000000013254064d00ac1200000000000182251420007411800000000001c018017680a4110000000059a166420130926510800000002a22a0a552a00155100000000000062042033680a40f8000012492400894922912060f000000000002556241c400540e8000000000000e2a620aaa040e0000000000028d484e20018c000000000000024ab8246200a40d0000000008c40420448192350c8000000040c00a5423422a0d0c0000000022314694300501150b8000000000012738246200640b0000000013599343301080a50a8000000000023340c326380c0a000000000843222a2262222d098000000049ac49a8980a00550900000000408445c04581462508800000001c4806542540a235080000000008c4083262c4844507800000003923322330051c15070000000008c680aa2283223506800000004712b0a32806540d06000000001a8c612142b1018d058000000010862a322680e40d050000000042b204164e424a1504800000004c62a09181c880e504000000002b0b2a0882229625038000000000e3260840445415030000000000034a2041c092340280000000271006421b80941d020000000000023294b006142c018000000040c00a0052621c0d01000000004c5346006541223500800000000004d6088441b424000000000062a00a2041c4c21d
private theorem p71 : valid t71 rR13 mR13 := by decide +kernel
def t13 := Tree.branch s13 t14 t71
private theorem p13 : valid t13 rL12 universeWord := splice (by decide +kernel) p14 p71
def t72 := load 58 0x1c8e8000000003022a610303041c00000000000302294a2305441b800000000002424389010a841b00000000000248c2c88410b41a800000003a4c98830192490d1a00000000000124e40c0108c419800000004b3351202289251519000000000002895010720384188000043542c184930a0202e618000000000004309352b20704178000000000020aa00cd20c4417000000000000324490841034168000000018cc01c01030898d1600000124924200a292450246158000000000020a1b11010384150000000045415424a854202d14800000006961660304249265140000044917024a0c608c8306138000000000020aa0216487041300000000000248830830101412800000006b212e08442492651200000000000240c09190830411800000000003021562428544110000000000024098e4010a84108000000000054947048c4014100000000000059ab5130203040f8000000043a10310108602e50f00000000000198b4a05430240000000000302200a2924523450e000000004018115503502a450d80000000081c00a00c8c13850d0000000028c45644c00a008d0c80000000401811008a701c450c00000000011b30880840d4850b80000000000138b90470010c0b0000000000047262413802240a800000000003922a825420240a000000000002a939048c0814098000000040144cc00d8847050900000000081c01330ac4840d088000000039233223a0089c85080000000046a2a6236010d445078000000000023a401b30b844070000000043818c9980108115068000000049744d28d011008d06000000006310112009c4c2c50580000000439200964e504a8505000000004d0aa41031c5011d04800000000001c4d48254040c040000000026a010c2c38414c503800000004c8b50810d482385030000000023815495800880a50280000000000236159010954402000000002a633108123417050180000000081e842b0298238501000000001c4810d5054423850080000000400b88d883503305000000000052a156011a00880d
private theorem p72 : valid t72 rR12 mR12 := by decide +kernel
def t12 := Tree.branch s12 t13 t72
private theorem p12 : valid t12 rL11 universeWord := splice (by decide +kernel) p13 p72
def t73 := load 57 0x1c0d000000180014010006000d1b800001c91492c8a4e24a03061b0000000000042498610203041a8000000062918009082600651a00192420404c04400d00400719804909020260220060028027190048611003083001081401071880000000239182122110022518004321800848840808a008071780000506492486432102012e1700000000136e45404239258d16800000004964249c9251806516000004964924909b099203061580000000500c84c321101025150000059498493092292090261480000400180a890100020006140000000043098026a030826513800003891801002c52c8a8961300000000000592980006002c1280000000449990122110030512000000004691a69020a0006511800000000001b49022c88304110000000040034a106030000d1080000000182130100251000d100000000049694b110030002d0f800001b010024889082000460f0000048414922902001000660e8000000059650038902200650e000000004209c918611000650d8000000044d1b498002201450000000000496b5111028d24e50c800000004c510104002800c50c0000000000018014480600540b8000000000029512211002140b0000000048ac52c52648a00d0a80000000000025128a6a22040a0000000024e44d4494c60845098000000000026910890202840900000000000026184c9540440880000000000287126102030408000000004952962922c504450780000000251a89a89690c00d070000000024d2249d248a80550680000000000108a24a51840c0600000000300921144910a0450580000449a20292a042000446050000000000024998001000640480000420c8a449404830808604000000005d3140c892b2010d03800000000006ca980140805403000000006ab4b14aa22028950280000000000592140040005402000000000003491800800064018000042044d400a960808016010000038a69088404080880860080000469400ab22040108106000000000012663b648a000445
private theorem p73 : valid t73 rR11 mR11 := by decide +kernel
def t11 := Tree.branch s11 t12 t73
private theorem p11 : valid t11 rL10 universeWord := splice (by decide +kernel) p12 p73
def t74 := load 57 0x1c0c80000028001801000a00151b800002a4a249a512e12605061b0000000000028024a08a00a41a8000000000048a48920205041a0000000020214492a92884a51980292440409408401600400719004522800890880810c00807188048a2100510500110180107180000061124925128940100b6178024a4010910810110030017170000049a4924912d129205061680000000000693210042003416000000004412a4a8a21000a5158000025924924a4ca4490886150000060a49248a45220201361480000544c40400170966144e140000000042cad9280042018513800000000002d92021a505041300000400281184810002000612800002d02001250910400086120000000060148945221020251180000000000449210042001411000000002822502001308015108000000049b226a100500035100000000069a60038484200a50f80000000464acb2020c000a50f0000000049a4492a493180a50e8000000000069a28013500a40e0000000021013188a08904250d8000000064b28021013184250d0000000000064b624a020504000000069928925124324120260c0000000000042628000a00540b8000000000058540805102140b0000000000019098490108840a80000000000048a4516614040a0000000000020a251690a8040980000000433193192135005509000000004d0cc64865449405088000000000020a1b11080424080000000000004a289498c0840780000000131985984d914015070000000012e42cc24caa08850680000000000205149131821406000000006b2a214849d20115058000000000028020a12580a405000001411309921090450106048000044042cc0119a081000e04000000000003324321400054038000038659108802100500460300000000166170930d524405028000000000028024880a0054020000000049a4492a493180a5018000000048494013184a000d0100000464c011d2108011010600800004259401931081000286000000000024a556d251000285
private theorem p74 : valid t74 rR10 mR10 := by decide +kernel
def t10 := Tree.branch s10 t11 t74
private theorem p10 : valid t10 rL9 universeWord := splice (by decide +kernel) p11 p74
def t75 := load 62 0x1e800000000006923802a000641e000000000004b246062000a41d8f80000000026614001500741d0000000000014962001080a41c8000000001501099243217051c0000000027952514012892551b80000000000491e209c0810c1b000000000001294604d6011c1a8000048a5444916212a094061a0000000000048e5482a800a419800000000002962449c0018c190000016a1a82249448111a1618800000003591a52201289255180000000000041088a24494041780000000000015385091b8041700000000000292a449c000741680000000000491d412a101141600000000000129380696011c1580000000000015465411c6041500000124924010992432120614800000000001c01401ad8114140000000000062022052d81141380000000468464491c60011d1300000000000144a202c8810c1280000000174e48a20245248d1200000000334ac8940245248d118000000000048e6241c40064110000000000014148a22000741080000000000456244e20018c1000000000461460c8e46000e5000000000034b45601129245250f0000000000e3842a4006008d0e80000000011b80aa081080550e0000000000062852a460011c0d8000000000016a690818e2040d000000000002d0aa4c6000540c8000000063162a4a8d2538050c000000003880064c546546150b800000000003314c60071c040b000000000155501d001100650a80000000000650d44b8000540a00000000382380b801c1018d098000000000ad421c200a010d09000000002b0ca8ac8e853805088000000047080a468d44460d08000000000002b0270e20007407800000000001c81c01b5805407000000001702c8d45380160506800000000004a54691c000a4060000000000e3881c800a00550580000000011b811c1011008d0500000000000384269540006404800000000002662b21c0011404000000000004c8c64aa00064038000000000058538962000a4030000000000063062032e806402800000003903843801c8007502000000000005423461c0018c018000000000032a4d08189c0401000000002b0ac8e843221c0500800000002b0588b261c1b80500000000000001d032c8055424
private theorem p75 : valid t75 rR9 mR9 := by decide +kernel
def t9 := Tree.branch s9 t10 t75
private theorem p9 : valid t9 rL8 universeWord := splice (by decide +kernel) p10 p75
def t76 := load 55 0x1b0d80000006214282202111851a80000000000125211210040c1a00000000000291258e3231041980000000000452210023022419000000000001c4b9048c080c1880000000000122295040e0441800000298a8c44925102220e61780000184b5012650a40d21061700000000062021224928a38516800000004ba34a21028924a51600000000296042840c0a20e51580000000198158127118023515000000000000626460276044148000000000062b130c0c080c1400000249248021224928a0861380000000692970822424930d13000000000006044890c4842c1280000144d25c2192540921061200000000000349118026022411800000000002491a1080c0c41100000000000455166118062410800000000004d71708622104100000000044d081880a1141550f80000000000298931842a1040f00000000000492162040a1440e800000000001c4d48254040c0e0000000066949521045249150000000000000212184c08042c0d000000000a108142342211850c800000000000a138502310840c0000000000048115882231040b8000000000014892e38950840b0000000000047254825404240a8000000000048a822604918c0a00000000000669b10091042409800000000002054521080234090000014e1542249288811156088000000000048704250921540800000452528491605214908607800001249240809924861046070000000044c42c491c0c081d068000000000064940c090880c0600000000000472624138022405800000002cd525108144925505000000000004808522289084048000000000049090890802240400000000000279caa0a1108403800000000006920622589184030000000000031024487202340280000000000090b46042214402000000000000a142d481c0c401800000003a4a58908229248d0100000000000109452204023400800000000a108099248618c5000000000034b4aa08129248a5
private theorem p76 : valid t76 rR8 mR8 := by decide +kernel
def t8 := Tree.branch s8 t9 t76
private theorem p8 : valid t8 rL7 universeWord := splice (by decide +kernel) p9 p76
def t77 := load 57 0x1c0d80000030222290210103851b800000000001251014008a841b00000000000126296050405c1a800000005d224e08844924a51a00000000000624aa8254200c1980000000000624c7048c400c190000000028d401c00851095518800000000004c8a26a0285441800000458c4c28925110204e617800000000001224552008c441700000249248101144928848616800000000004512589d20704160000000000008a424850202c15800000003c9495050292491515000000004d2b30902184930d148000000000024952140088c414000000004382381270381035138000000000026910205003841300000424a701260aa08d050612800000000003021ca202850412000000000001071022690704118000000059a26a05044924a51100000000000295326038302410800002249a59819250890506100000000000049232220085440f8000000000012128e4008c440f00000000000052424888202c0e80000000000697330b0205040e00000000456202a0088a04e5000000000030210114492895850d0000000050140118318203850c8000000000050146510302840c0000000000048123890207040b8000000000022892e4690a840b000000000003922a825420240a8000000000048a9020c4838c0a000000000003c9870411202409800000000000452920281034090000022e234144928c01035608800000000004872020a9055408000002921a84910c505482860780000124924400c324860246070000000028c18c49188c401d068000000000041116a102038406000000000003921c41381024058000000064d1a502822492550500000000000480a121488284048000000000049082882810240400000000000359d8a50102840380000000000410a66202054403000000000004809552020704028000000000050118d48188c4020000000000002929204410340180000000564a58828149248d0100000000000158d9108c50140080000000501400c3248642c5000000000026b58a40145248a5
private theorem p77 : valid t77 rR7 mR7 := by decide +kernel
def t7 := Tree.branch s7 t8 t77
private theorem p7 : valid t7 rL6 universeWord := splice (by decide +kernel) p8 p77
def t78 := load 49 0x180c8000006215011819010385178000000000022ac88084501417000000000004322028300504168000000000049503060490741600000000000145131b89501415800000003c949505029249151500000000000244b30a89c01c1480000151942a2492508810ae1400000000334cd0884192490d13800000004c61010a808a08651300000000289c300303063025128000045252148a608a06901612000000000002cd90305208841180000000470038123109103511000000002268a8088121223510800000000003acb0208605041000000124920884192490900e0f8000043269629448620490160f00000000000492b8490105040e8000000030210b1071010c450e00000000000445ca840188c40d80000000000126e0088a08840d0000000014b03803020890ad000000000014b0c4084240942d0c0000000054230222320205450b8000000000024a50102803040b00000000000130c52a0208cc0a8000000049129203802820750a000000000700282249252235098000000000028a24763230240900000000000249a1120283040880000000000126e3240104440800000000000489645433103407800000000004bb2028848304070000000069616603042492650680000144d2cc2c128c09202606000000002928a8028481281d0580000287281c4924a030211e0500000184b42130d11409a02604800000000006ba6008308444040000000000018b170103038403800000000004519300283024030000000000049128a084202c028000000044988c08420a40ad0200000000449870030242442d018000024924102822492520160100000000000249d01030830400800000000004da9660702024000000000003842ce222231035
private theorem p78 : valid t78 rR6 mR6 := by decide +kernel
def t6 := Tree.branch s6 t7 t78
private theorem p6 : valid t6 rL5 universeWord := splice (by decide +kernel) p7 p78
def t79 := load 48 0x178c00000050840811811002151700000000000225131c690a141680000000174e90c04432490d1600000000000244970c49881c1580000000248a2940c404031d15000000004080a102b0230215148000000044999011006606251400000231a2294492540802ae13800000002c092302302111851300000000669495210452491512800002921a148a0c884682161200000000290240a81d08404511800000000002274844080c0c1100000000000285d88081c0c410800001924d645448604482161000000000189c044b202d0c8d0f8000000000033591002302140f00000000000248a2521002340e8000000000034f59150802140e00000000146a1421002504750d8000000000066d06240a11040d0000000039011812302902350c800000000002295080c4881c0000000000508185921404441d0b8000000031011021420404250b0000000000044a2471d206240a800000005d212e40418492650a000000000004892c5193023409800000002cd52510814492550900000447441a8924a110051e08800000001080a10898818815080000000000044a9281100a140780000000000130a9284240cc0700000000491452118108047506800000004244814233101085060000000011818c9c21430235058000000014b4244040d08c0d0500000424a621308b10898426048000000000024a291204081c040000000023310816485a0b15038000000000064f204042842403000000000005da0c0910a044028000000000069ab263100424020000000000049144a404042c01800000000006fb424404042c0100000000289c0c40404a08ad00800002249ac98c1288890426000000000031022b2421081835
private theorem p79 : valid t79 rR5 mR5 := by decide +kernel
def t5 := Tree.branch s5 t6 t79
private theorem p5 : valid t5 rL4 universeWord := splice (by decide +kernel) p6 p79
def t80 := load 50 0x188b8000003801c0180028805518000000000003901c0129007417800000000004c4445a80018c1700000000000225185c4d01541680000000248a45460420085d160000000052ccd0980486490d158000000000022898cc49811c15000000000003aca8000e008c148000029211545205882a805614000000002cd59144048a491513800000000001c019210500541300000000151c20496065058d128000000000022e5404a101541200000285a06928925440046e11800001924ba4a843202880561100000000000565c70420011c10800000000004b118003882741000000000540131905420409d0f80000000000245540038811c0f000000004604aa40d405811d0e8000000000037944001500540e000000000001c218d18000740d80000000540039009005011d0d00000124904c20486490804e0c80000000185c4005884481550c00000000000124c4048101540000000000290208a11d4042050b000000000003802989c000a40a8000000038005601200a00750a0000000038014012892510b5098000000000044a22b19a00e4090000000040e21120a9c000e508800000004ba326180130926508000000000004512391930074078000000049148a1c014002b507000000000006d618000e00a40680000424a0e18489505180a6060000000024a2511c01800335058000000000024918012200e4050000024920914012892500960480000000000458b8016200e4040000042b409a5124a180089e03800000000006241c019900740300000000464c4ab80a47140502800000001c017091a10b007502000000000003cb1c41400074018000022497497014485100a601000000000002521c01ac8074008000000038024720a140113500000000004244114073801405
private theorem p80 : valid t80 rR4 mR4 := by decide +kernel
def t4 := Tree.branch s4 t5 t80
private theorem p4 : valid t4 rL3 universeWord := splice (by decide +kernel) p5 p80
def s81 : List Nat := [12, 66, 70, 132, 196, 770]
def w81 := cup quick s81
def rL81 := rR3 &&& wide w81
def rR81 := rR3 ^^^ rL81
def mR81 := mR3 &&& w81
def t82 := load 0 0x0
private theorem p82 : valid t82 rL81 mR3 := by decide +kernel
def s83 : List Nat := [514, 518, 546, 1028, 1540, 2112]
def w83 := cup quick s83
def rL83 := rR81 &&& wide w83
def rR83 := rR81 ^^^ rL83
def mR83 := mR81 &&& w83
def s84 : List Nat := [514, 896, 544, 1056, 1568]
def w84 := cup quick s84
def rL84 := rL83 &&& wide w84
def rR84 := rL83 ^^^ rL84
def mR84 := mR81 &&& w84
def s85 : List Nat := [516, 518, 1028, 1281, 1540, 1032]
def w85 := cup quick s85
def rL85 := rL84 &&& wide w85
def rR85 := rL84 ^^^ rL85
def mR85 := mR81 &&& w85
def s86 : List Nat := [20, 66, 68, 70, 196, 770]
def w86 := cup quick s86
def rL86 := rL85 &&& wide w86
def rR86 := rL85 ^^^ rL86
def mR86 := mR81 &&& w86
def t87 := load 0 0x0
private theorem p87 : valid t87 rL86 mR81 := by decide +kernel
def s88 : List Nat := [10, 14, 34, 42, 68, 532]
def w88 := cup quick s88
def rL88 := rR86 &&& wide w88
def rR88 := rR86 ^^^ rL88
def mR88 := mR86 &&& w88
def t89 := load 0 0x0
private theorem p89 : valid t89 rL88 mR86 := by decide +kernel
def s90 : List Nat := [132, 516, 518, 546, 2338]
def w90 := cup quick s90
def rL90 := rR88 &&& wide w90
def rR90 := rR88 ^^^ rL90
def mR90 := mR88 &&& w90
def t91 := load 51 0x190ca82a12d01449c40c08c0171880000000251a0208a85280e5180000042192223186602984261780000000442a89a8280700351700000503431c07402981101616800000000002661030620054160000000046da85987066006515800000004072599130220135150000000030213191110202151480000000409a3184e042001d140000000034618112100e00351380000429bc984882e00a0066130000000049190105184200a5128000000042318598300a802d12000004859830a308283102161180000000281a4a10202300551100000000611a4598303300551080000000421a3196a02602151000000441a4215186a04582260f80000302285a6a20e11310160f0000000013191104200200150e80000000000535b0202300640e00000531c51a91a5983500660d80000000661c8998190300750d0000000018114e10310100e50000000000231901089885848d0c00222a06d0114b14210a10170b8022b1469420a102a021081f0b0024712a90a015046005011f0a80000000326a2b247200c0150a0000014e14a22aa2b248810e09800000000002661030620054090000000026b22692a821080d088000000018114e10310100e5080000000000032ed010230054078000000016694b24704088150700000000223146943011801d068000000022b1474008488475060000000034b14692a901400d058000022e226147146925011605000003021111010420070066048000000012611102100e00750400000000202062022005001d038000000032a90103100e0025030000000034618112100e0035028000018510103100e0070066020000000024a4211010110035018000000016a9010a1031002501002489010250210050018017008000000022b222942848810d0000000000240946c0184702b5
private theorem p91 : valid t91 rL90 mR88 := by decide +kernel
def t92 := load 92 0x2d97441c09b02292a80a10a0272d00000000292c4a805481442d2c80000000281c52c4180700352c000000000004d290206200a42b80000488c52c09b0220210262b218000002c9a92c8a88102252a80000000251a0208a85280e52a00000000458a0210306200e52980000458c48a8aa89a4a00662900282a12d01449c40c08c0172880000000000692b020420064280049120204a04200a00300272780452a89a8086205084202372700000000442a89a8280700352680000452a92a5181980a00662600000000692a89a51a0210152580000000281a4a10202300552500000000409ad0a1082100a52480000000202062022005001d2400495251a4e21085080a00672380000000280a4a2488898065230000000000049110302200e42280000452c48a518620420236220000000048128990308a852d0000000000452a8a90109108ad21000000002b6c469470a500552080000000222c2a9b10250225200000000012a90a08100100251f8000024694306304182a02261f0000000050112a90a10102251e80000000000692b0204200641e0000000024ac0082a82100551d8000000012a90104702b01551d00000232dd289083501100561c8000000014219510310201551c00000212a069030aa823006e1b800000000004a51030a100641b0000032aa8ac4ac9a82e00561a80000000292c4a82141140ad1a0000000060ac8694302b00651980000000292a23401081007519000000002264811428260115188000000024a90208a88101151800000282c8118a8b10868216178000000042a902052846890d000000030322aa0720194210261680421c05b021931811111027160000000043318720089088751580000000111c87405880840d1500000000181c33421810808d1480000000000490a0284200e414000000000004b32020620064138b433185981062031022042f130048713191100e08500600af1280000000525c33487400a025120000043542518718592600a61180000131185913600c00a00e110000000013599343301080a51080000000000535b020230064100000000042318598300a802d0f80000000181926202042808d0f00000433425131862022042e0e8049090202602200600280270e000004c0993185898890842e0d8000000020612710104200650d0000000053190202a01500150c800000000004a51030a100640c0000000014219510310201550b8000000059310a02200e00a50000000000480985a0288703350a8000000022b14740084884750a0000062b18b08f02a84a80ae098000012b2228628218460426090000000000059330202200a4088000030294710a901a22202608000000001434472d0848842507800001536b3091058810808e0700000000458a0210306200e5068000000010ac97206840806d060000000022b222942848810d058000034718742749704e008e0500000000000153405842018c0480000000202062022005001d040049120204a04200a003002703800003021111010420070066030000000042f22718314a807502800004408a1081023005000e02000000002374271431918075018000000000019322aa1084240100000485433405b0210220260080000183480a870d088b040e000000000044720203302b0915
private theorem p92 : valid t92 rR90 mR90 := by decide +kernel
def t90 := Tree.branch s90 t91 t92
private theorem p90 : valid t90 rR88 mR88 := splice (by decide +kernel) p91 p92
def t88 := Tree.branch s88 t89 t90
private theorem p88 : valid t88 rR86 mR86 := splice (by decide +kernel) p89 p90
def t86 := Tree.branch s86 t87 t88
private theorem p86 : valid t86 rL85 mR81 := splice (by decide +kernel) p87 p88
def t93 := load 63 0x1f0000014006205084202302261e8000020602800e00a00700661e0d0001d21924d0c9549102861d8000000000022894000e00741d000000001d0450484021081d1c8000000000063090804202941c0000000000014012500500641b8000000000030214882800741b00000000458a0210306200e51a80000000000108c32204042c1a1100000000063094004a80a4198000000030202802300a0065190000000048a14010100900851893a4a40109108101100300171816000000442a89a828070035178000030211110104200700661700000000480c48a81a4a006516800000000004d290206200a40000000000251a0208a85280e5158000000000022b10810702241500000302111101042007006614800000000001d29091080624140000000036b2019030230075000000000014a480a2304a010d1300000000193224240a0404451280000000000226842108a11c12000000000004d290206200a4118000000000053590802b02340d80000000226481142826011510800000000001a59080810044100000000048142518192600a50f8000000030202802300a00650f0000000000045514012200640e8000000000014894010300e40e000000005014700a101100650d80000201c274071530330236000049090202602200600280270c8000024d24924896894902860c00000000000144a202c8810c0b80000000000048a2912e10840b0000024924810114492884860a8580000024714b14916602250a0000000000014012e8220154098000000020214492a92884a5090000000000022a9080a102340880000000202062022005001d08000000000002661030620054078000000030202802300a0065070000000030220e2072021405068000000036b201903023007506004909020260220060028027000000000024512940186102950500000000000450080a05409c0480000000000445b02028023404000000001d0450484021081d038000000014013586203102250300000000000525d0102800440280000441a89a87089853002e0200000000202062022005001d018049120204a04200a0030027010000000000026610306200540080000000449c232020420075000000000018114e10310100e5
private theorem p93 : valid t93 rR85 mR85 := by decide +kernel
def t85 := Tree.branch s85 t86 t93
private theorem p85 : valid t85 rL84 mR81 := splice (by decide +kernel) p86 p93
def t94 := load 54 0x1a800000818810310808409c061a0000000007040e11891000e51980000000000465410a10022419000000003123101191188c0d1887800000000270c0a460025418000000000001251014008a84178000000011002300e00a005517000000000006089c00aa00a41680000000000270a101250424160b8000000001261020700054158000021013103100e006005615000000000003101c016a0214148f4909020260220060028027141200000014008102302201551380000000101028001801000d130000000031002200e00a005512800000003021c01280450055080000020602800e00a0070066118000000010807002700e00651100000000461481135118081510800000001089080210018005100000000031002200e00a0055000f800000501a32942807002d0000000212a069030aa823006e0e8000000010807002700e00650e000000002a224212e11804250d8024890102502100500180170d000000001101060a0022000d0c8000000031002200e00a0055000c000000429a42981807001d0000000409c05903071823005e0b0000000000019214000500140a8000000000024219882150840a0000020602800e00a00700660980000000140081023022015509000000001101060a0022000d08800000000004b21030280034080000000031002200e00a005500000000005084081101030285070000000000000e2a620aaa04068000000000024a2021010704060000000000024a210091042405800000000003101d09c00064050000000000020a1b1108042404800000000004909089080224040000011025085080e00a008e03800004682712d08710ca0a06030000000000067a210061023402800000001089080210018005020000000031002200e00a005501800000003022a806200a00550100000000458a0210306200e50000800000442a89a828070035000000000061195309583b0075
private theorem p94 : valid t94 rR84 mR84 := by decide +kernel
def t84 := Tree.branch s84 t85 t94
private theorem p84 : valid t84 rL83 mR81 := splice (by decide +kernel) p85 p94
def t95 := load 106 0x34800001800620420310230216340000020603000e00a0070056338000000000030224a03000543316800298a8c44925102220e6328000000026224218218000e5320000000000024883083010143180000458c4c28925110204e6311c000000000266103062005430800000006291800908260065302880000000049144a404042c2f800002d0a7044928900626262f0049120204a04200a00300272eaa8000000006d618000e00a42e2d000000248a0490543a02852d8000000030203000a00700550000000000401811cc425023852c8000000059654835104280ad2c0000000012611102100e00752b800001004222290040008006002b0000005b340290302300750000000000281c52c4180700352a0000000000044e35090202842980000000208944140005001d290000000030202802300a00650017000000000566940030007428230000000002521c01ac80742780000000000310123032021427000001b117042498480a162626a5800000000129101028001c260000000030202802300a00650000000000180140604210202d2500000000108021001801000d24a400000000062b3020300014000000000020aa031030c703352380000000223146943011801d000000000000035b31006602342280000000000125148910042c2200000000424a2e18408200652180000000000251102030004421000000000002489109100214209e80000000062b3020300014200000000042524218182500a51f8000000020218193010101051f0000000000032e91003302340000000000442982148025008d1e0000000024222614292501151d8000000030203000a00700551d0000000011002300e00a00551c80000402a2720718b02b023600000001b010024889082000461b8000000000049124211804241b000000000003460a809550141a8000000040c00a0052621c0d1a000000000005920214081184198049120204a04200a0030027191880000064dc45c9a91182350000000000240a90c42c9100551817800000409a0e871823021d0000000000108021001801000d1700000000140040029005001d00000000000004499030280274160000000000019518000e00741580000000000106424c950844150f8001b117042498480a162614800000003123101191188c0d14000000003100aa027022021513800000000004911010a8030413000000003021c40620060055128000000046148113511808151200000000000130902030000c118000000031011803202602251110800000108021001801000d000000000031021010810303051000000000101028001801000d000000000031018014009182750f000000000004b634a11002240e8000000000042618002300e40e0000000000024a40640408140d88800000000490886220108c0d000000000006ba60083084440c80000000296455008c8845450c000000001b11101080a000a50b80000000000144940005000c0b000000000004b210302800340a8000000011002300e00a00550a0000048822494484001000a6098000000018004202302100e50009000000487151940028001d00000000005b3402903023007508000004964924909b099203060780000124924010992432120607038005b1425990984930a0260680000000497425985806008d060000000030203000a007005505800000005b34029030230075050000000018004202302100e504800000000004a51030a1006404000001b0100248890820004600000000004861322028a2032503000000001c8288244022042d028000000000049a98418000a40200000000000692b0204200640180000282c52c4705288b001e010000058a92e484c24984811600800000003022a806200a0055000000000018004202302100e5
private theorem p95 : valid t95 rR83 mR83 := by decide +kernel
def t83 := Tree.branch s83 t84 t95
private theorem p83 : valid t83 rR81 mR81 := splice (by decide +kernel) p84 p95
def t81 := Tree.branch s81 t82 t83
private theorem p81 : valid t81 rR3 mR3 := splice (by decide +kernel) p82 p83
def t3 := Tree.branch s3 t4 t81
private theorem p3 : valid t3 rL2 universeWord := splice (by decide +kernel) p4 p81
def s96 : List Nat := [3136, 1032, 2056, 532, 2064, 2072]
def w96 := cup quick s96
def rL96 := rR2 &&& wide w96
def rR96 := rR2 ^^^ rL96
def mR96 := mR2 &&& w96
def s97 : List Nat := [66, 68, 70, 196, 266, 1280]
def w97 := cup quick s97
def rL97 := rL96 &&& wide w97
def rR97 := rL96 ^^^ rL97
def mR97 := mR2 &&& w97
def t98 := load 0 0x0
private theorem p98 : valid t98 rL97 mR2 := by decide +kernel
def s99 : List Nat := [12, 14, 20, 28, 66, 546]
def w99 := cup quick s99
def rL99 := rR97 &&& wide w99
def rR99 := rR97 ^^^ rL99
def mR99 := mR97 &&& w99
def t100 := load 0 0x0
private theorem p100 : valid t100 rL99 mR97 := by decide +kernel
def s101 : List Nat := [10, 14, 20, 28, 96, 1036]
def w101 := cup quick s101
def rL101 := rR99 &&& wide w101
def rR101 := rR99 ^^^ rL101
def mR101 := mR99 &&& w101
def t102 := load 97 0x301680020602800e00a00700662f80000000000490a54854400c2f0000000030224e18012505552e9c00000000022e5404a101542e00000000000490a0284200e42d8000000000049113903840142d2300000000034918008000642c8000000030204203802202152c258000001c212224e21402252b80000000000298a80005001c2b0000000020211810210106252aa780000000043028212900542a28a4a4010910810110030017298000000048a10805080e00650029000000501a32942807002d0000000000281c52c4180700352800000201c274071530330236000000043542518718592600a6270000000048142518192600a5268000000044c42c491c0c081d2600000000108021001801000d000000000043530203100700252500000000000270a101250424248000000000020aa00cd20c442400000000101028001801000d2380000000000371280006000c17000000000003801920420064228000000000018012600600542200000000000090c861a51804218000000030204203802202152100000000000192128101028420800000004a528000a005000d200000000000022899210108c41f9f000000110090826022002d17800000000002101a484200141e80000000108028821004001d1e000000000005b11c011900541d8000000019018010601400651d000000000004512800c000a4001c80040320711b103023007600000000005b340290302300751b80000000000144b4a21038141b000000000001722542028a841a80000000000458b8016200e41a000000000003460a809550141980000000000180126006005419000000002a628000a005000d1880000124924200a292450246180000000021004a04200300151780000000180110900006002d17000000003021c4062006005500000000002801800700280235160000000042e2060380118145158000000044e18d11804e038d1500000000382380b801c1018d1480000000000455140122006414050000000003021562428544138980000000043918091804a4130000000000037944001500541280000000000248a1408084241200000000615494958039010d118c80000060e24c99803a008d1100000000000298a80005001c108e8000001981581271180235100000000038030209884a04750f80000000480c48a81a4a00650f000000003021c010210100a50000c9120204a04200a00300270e00000000000692b0204200640d8024a40109108101100300170d0000000029423424aa14042d0000000000411a0a9c011880650c00000000431a80231915031d0b8000000000016594003800740b0000000044c42c491c0c081d0a80000000200140005001800d0a00000000380062042022005500000000000002661030620054090000000019815812711802350880000195191431c33490808e0800000000000187143118022407800000000005b11c0119005407000000000005b82801210064068000000000032ed0102300540600000000180020006002802505800000004353020310070025000000000000040028012500a4048000000029423424aa14042d040000049743829899511a00c6038000000000014719918000740300000000446a0a983123007502800000000004a51030a1006402000000000004d2b02042006401800000000005b828012100640100000000180020006002802500800000003800620420220055000000000042524218182500a5
private theorem p102 : valid t102 rL101 mR99 := by decide +kernel
def t103 := load 97 0x300980000000024a13a03820242f9000000000043538026200e42f1580000000054a28010300e42e9d00000064092310310103852e2200000000042498610203042d8000019518c42493084210e62d0000000000025262052c80742ca7000000000121224a6a02842c0000000030202802300a00652ba880000000024a291204081c2b2a000000401811ca813015452a80000000108908021001800500000000000005b11c0119005429800000001c011a10b1050055290000000010890802100180050000000000442a89a8280700352800000000000248a2521002342780000000101028001801000d0a000000003021c4062006005526800000000002291401a501142624800000442a89a8280700352580000000000535b02023006425002489010250210050018017228000000000038024483a005424000000002374271431918075238000000000062b30203000142300000000000525a8a28000ac22802489010250210050018017000000000000026610306200542180000000000491645220608c210000000000019214000500142080000000000452a44e2000742000000000429a42981807001d1f8000000000019714000a000c1f0000000038006205483900551e8024a4010910810110030017009e000000000449110022000c1d8000000043932a022509207500000000003021c406200600551c80000000000491645220608c1c0000000000049234210103841b80000000000289c84e2000741b0000000000019214000500141a98000000000492a1010802341a00000000000449210042001419800000002a628000a005000d190000000000038035980a001c1880000000480c48a81a4a0065000000000000047121006200741780000000000449110022000c17000000000002c4c42c0c0a14168049120204a04200a0030027160000000000038035980a001c0080000000442a89a82807003515000000000003815851c0018c1480000000000295326038302414000000000001409924380054138000019518c42493084210e61300000000110090826022002d12800000000001c0184904806412000000002021181021010625118000000024a1810070060055110000000030203000a0070055001080000000028013a8100074000000000000056694003000740f800000000002665084150a140f00000000000184d9140854240e8000000000022e5404a101540e000000000004911010a803040d8000000000058507004e30240d00000000000130d9144050a40c800001b117042498480a16260c0049090202602200600280270b80000000000465410a1002240b0a8000001089080210018005000000000031021010810303050a00000000101028001801000d00000000004002802001700075090000000069626a44025124a5088000000000048a380055007408000000000004913020300284078000000000048a45020082940700000000380062054839005506800000000002489020300264060000000030204203802202150580000000000685030e2020a4050049120204a04200a0030027048000000000038035082500a4040000000000049128010200a4038200000000062b30203000140300000000442a89a82807003500028000003022a806200a005500000000000004d290206200a40180000000429a42981807001d0100000000000651a24101030400008000003021c4062006005500000000003022a806200a0055
private theorem p103 : valid t103 rR101 mR101 := by decide +kernel
def t101 := Tree.branch s101 t102 t103
private theorem p101 : valid t101 rR99 mR99 := splice (by decide +kernel) p102 p103
def t99 := Tree.branch s99 t100 t101
private theorem p99 : valid t99 rR97 mR97 := splice (by decide +kernel) p100 p101
def t97 := Tree.branch s97 t98 t99
private theorem p97 : valid t97 rL96 mR2 := splice (by decide +kernel) p98 p99
def s104 : List Nat := [3080, 1088, 2112, 644, 2176, 2240]
def w104 := cup quick s104
def rL104 := rR96 &&& wide w104
def rR104 := rR96 ^^^ rL104
def mR104 := mR96 &&& w104
def t105 := load 0 0x0
private theorem p105 : valid t105 rL104 mR96 := by decide +kernel
def s106 : List Nat := [514, 518, 546, 1028, 1540, 2112]
def w106 := cup quick s106
def rL106 := rR104 &&& wide w106
def rR106 := rR104 ^^^ rL106
def mR106 := mR104 &&& w106
def t107 := load 0 0x0
private theorem p107 : valid t107 rL106 mR104 := by decide +kernel
def s108 : List Nat := [112, 528, 544, 1036, 1056, 1568]
def w108 := cup quick s108
def rL108 := rR106 &&& wide w108
def rR108 := rR106 ^^^ rL108
def mR108 := mR106 &&& w108
def s109 : List Nat := [10, 640, 656, 1316]
def w109 := cup quick s109
def rL109 := rL108 &&& wide w109
def rR109 := rL108 ^^^ rL109
def mR109 := mR106 &&& w109
def s110 : List Nat := [160, 384, 1028, 1282, 1284]
def w110 := cup quick s110
def rL110 := rL109 &&& wide w110
def rR110 := rL109 ^^^ rL110
def mR110 := mR106 &&& w110
def s111 : List Nat := [518, 1540, 96, 612]
def w111 := cup quick s111
def rL111 := rL110 &&& wide w111
def rR111 := rL110 ^^^ rL111
def mR111 := mR106 &&& w111
def s112 : List Nat := [516, 518, 1028, 1057, 1540, 1088]
def w112 := cup quick s112
def rL112 := rL111 &&& wide w112
def rR112 := rL111 ^^^ rL112
def mR112 := mR106 &&& w112
def t113 := load 0 0x0
private theorem p113 : valid t113 rL112 mR106 := by decide +kernel
def s114 : List Nat := [640, 768, 784, 896, 1028, 1540]
def w114 := cup quick s114
def rL114 := rR112 &&& wide w114
def rR114 := rR112 ^^^ rL114
def mR114 := mR112 &&& w114
def t115 := load 0 0x0
private theorem p115 : valid t115 rL114 mR112 := by decide +kernel
def s116 : List Nat := [528, 560, 1028, 1120, 1568, 2048]
def w116 := cup quick s116
def rL116 := rR114 &&& wide w116
def rR116 := rR114 ^^^ rL116
def mR116 := mR114 &&& w116
def t117 := load 0 0x0
private theorem p117 : valid t117 rL116 mR114 := by decide +kernel
def s118 : List Nat := [2176, 644, 672, 2724, 2240, 1794, 1808]
def w118 := cup quick s118
def rL118 := rR116 &&& wide w118
def rR118 := rR116 ^^^ rL118
def mR118 := mR116 &&& w118
def t119 := load 118 0x3a9cb84380c6063223022242073a00000000686630940112610d39a9000000645628980109608d39000000001016313306846445388000000010862a322680e40d380044c40d310296284206210737800000005084081081c01025370000062a6d621210b102101636800000000006326251501024360000020050818810140c40463580000000620420220214202535000004003802842021c014063480000000646e84e28332600d3400441c09b02292a80a10a02733800000006d0e3111010228053300000000180140604210202d328000000068638433011210153200000302284210118102101631800000003022222101d11c053100000000429392980210a0053080000000648a80a04202a025300000040031015010221420462f80000000692c00a80206202d2f00000000232549940408c0052e8000000063a626942408401d2e000000006ca2102221c010052d8000040430220218110310162d004684613802b223022228072c8029244040940840160040072c00000000685e44e30529600d2b800006c5631611d0550950162b00000290e86380c6042044062a8000000063252818011050152a0000000062868895a1094085298000063019065091a61110860000000000688c4060660521252880000000636e90e32204424d2800000286a84e30b30c24c01627800000003b2b26330a80192527000000006a6e90e86220424d2680000686632326302c00c016260042c40cb1019a18810a110725800000003102101101c010152500000000684330e30501500524800000006b2330b2642014052400000290e86380c6042044062380192420404c04400d0040072300000000726b10284110101522800000005404401401181025220000019863233091311250862180000000190330d40610e0652100000000000690c24988101420800000003261421101031015200000020050842840111811061f80421c05b0219318111110271f0000000062042022021420251e8000000044042031010810351e004641d2284280d40440404f1d80000000294d0144091010351d0000040842130210310210160000000686284b2640c40450861c002a42a0d401c918818114071b80234214d0815915011110871b10000000669528d2522018051a8000000062de48e29404224d1a00000000569d25528c4014951980648a26d2522220610140171900000000000648a2495010241880000000645628980109608d18000000005084081081c010251780000000725d0844410810251700000448e45540aa02202806168000000038028018011810151600149220204a04200b0020071580000000644528e2830230051500000445c44e28d28a24a026148000020050842840111811061400000645629525501a00a026138000015862952890b10931061300000000148528b80608e055128000000052518110810310251200000000620420220214202511800000004404203101081035110000000044cb022809081035108000040842130210310210160000000645444d2521420431060f80000000408388e80b2234250f00000000000384b91444400c0e800000003c2348e30606200d0e0000000038db50e30c0cc00d0d8000000042033151130a30650d00000000680b4b62240460250c80000000000389390c2840140c000000005084081081c010250b8000000038434642d404a0450b00000000392140306404400d0a80000000725d0844410810250a00000385379109405c01400e0980000000380280180118101509000000004653101c01881015088000000034b2021401111035080000000044042031010810350780000000588351550600e0050700000000189350424109400d0680000000389684440408600d0600000460350c4d441e222206058000030221018810810310260500000000429392980210a00504800000003ca100280a10202d040000040031015010221420460380222a06d0114b14210a101703001c82a4c284213801801097028000000044cb0228090810350200000000284c48330204c015018000000039222030a4084015010000038844832a40d308c04600800000003462203113109095000000046033132ac242222206
private theorem p119 : valid t119 rL118 mR116 := by decide +kernel
def t120 := load 55 0x1b0000000058a55122021251151a800000003102101101c010151a0e8000005cb59158a1404495198000018b189551351449400e19000000003d334a3511802925188000000055b5915521084495180000058a55234a303401400e178044c40d310296284206210717000000005d235134a44022051680000000588351550600e005160000020050818810140c4046158000019158a381460440420615000000005404401401181025148029244040940840160040071400000294552351212a126046138000000029035162051150a513000000003022222101d11c051280441c09b02292a80a10a0271200000200508428401118110611800004003101501022142046110000000058b100230202a0251080000000440420310108103510004682b218818162042040970f80000000199600c21210202d0f000004043022021811031016000000058a18934a40c40860460e00000000544585236204c0450d80000000210550e40d2158150d0000000000062559140115040c800000005c1590e28605400d0c0000040031015010221420460b800005465ba112206a02200e0b000000005b1550a1020218050a8000019158a38146044042060a00000000552644280210600d098000020050818810140c40460900464460b801d2150142180708800005a8d50d11e08e04e00e0800000000640d9362120460150780000000380280180118101507000000004404203101081035068042c40cb1019a18810a11070600000000444a90528404a0250580000000544280210102101505000000005312021c0110108504800000005404401401181025040000000059340118010a10350380421c05b0219318111110270300000000232549940408c005028000000028022050811010350200000000294d01440910103501800000005d454a528620600d010000000054942051121020250080000550290531216510a046000000000058542050a5089125
private theorem p120 : valid t120 rR118 mR118 := by decide +kernel
def t118 := Tree.branch s118 t119 t120
private theorem p118 : valid t118 rR116 mR116 := splice (by decide +kernel) p119 p120
def t116 := Tree.branch s116 t117 t118
private theorem p116 : valid t116 rR114 mR114 := splice (by decide +kernel) p117 p118
def t114 := Tree.branch s114 t115 t116
private theorem p114 : valid t114 rR112 mR112 := splice (by decide +kernel) p115 p116
def t112 := Tree.branch s112 t113 t114
private theorem p112 : valid t112 rL111 mR106 := splice (by decide +kernel) p113 p114
def t121 := load 51 0x1900000000112110910022002d188b8001c91492c8a4e24a0306180000000000043021014a8224178000000000045514012200641700000000239158c04045058d1680000000245129401861029516000000001c891811110803051580000200540150101460420615000000000005494261c00064148000000000042b2801180224140000000015a90110202b006513800000004061c010b10600651300000400180a8901000200061280000000182130100251000d120000010042222900400080061180000000620420220214202511000000002c51c8c200290c8d1080000000280a4a24888980651000000000000424b1020002240f8000000031021010810303050f000000000a9430851c0650150e8d00000060038231004702250e0d80000048610a2100300145000000000015226a44007108950c0000000044cc0632622683050c8000000052590a03001400450c0000000000060a3800488064000000000043098026a03082650b004321800848840808a008070a8000000048610a21003001450a00000000490942202006002d0980000000490aa029429008650900000000000624b8011300640880000000508404432490c21d0800000000000424940103030407800004964924909b099203060700000000130906620600c80d068000022698014b11010003060600000000000220992101030405800000003102101c010100650500000000000424b10200022404800000004862202008048045040000000038028018011810150380000000000501186118022403000000004861322028a2032502818005b1425990984930a026020000000054439038002b006500003885524284211c018008970100000286a84e30b30c24c0160080000000000326b02030004400000000003302a0222a200265
private theorem p121 : valid t121 rR111 mR111 := by decide +kernel
def t111 := Tree.branch s111 t112 t121
private theorem p111 : valid t111 rL110 mR106 := splice (by decide +kernel) p112 p121
def t122 := load 116 0x398f800000454a6621004682e5390000000010210104203180a5389a000000000469470988081438000000000001c01101010664378000000000048cc4d1110504372580000011210610203001453680000000000600c46c01884436000000000001c014910600643580149220204a04200b002007350000000000031014902200a434aa000000000270c0a4600254342e00000000048405222510143380000000000431b021180224333080000054050104e025031d3280000280234a02159042000e32000000002061271010420065318000022698014b11010003063100000000000410992135030400000000001800a50880810205300000000068610204200a00352f80000280234a02159042000e2f00000000000692b0204200642e800000004b3a06118050006507800000006909400a008a03052d8000000000018998014800a42d0000000023920610803000a52c8000000038028018011810152c0000000000062b30203000142b8000000044e18110300a00652b0000000000035891810802242a80000000451989903051827500000000004212c51400a5029529800000002929481211080285290000000000018714311802242880000000000424b8000a005428000000003802801801181015278000000028094b00a0060055270000000023920605003000552680000000310042027022021526000000000004499030280274000000000000028a9c01a50c54250000000024a21241118c8885248000000024a1c01581480515240000000025140510808801852380000000000446a88202830c2300000000461481135118081522800000002894211400500c05220000000010110208102a811521800000000004512800c000a4210000000000044a3021c000a42080149220204a04200b002007201e00000000051138035100a41f800000003101411010a504251f0000000000034b10810305041e80000000645c00188103101500000004c840012604a08001061d800000003101411010a504251d0000000038028018011810151c800004c840012604a08001061c1b8000000003a6d080488214000000042198a92a88587180361b0000000040032620a05000151a8000000000050638002500a4000000000025b425c080880035198000000049140920a154850519000000000002b22a895004241880000000000270c0a4600254180000000048a20611005001851780000000000446a88202830c1700000000000600c25c89050416800000002a224212e118042516000000004412a4a8a21000a51580192420404c04400d00400715000002d02001250910400086148000000000050038029200a4140000000048a2521030c20525138000000049b226a10050003513000000003021c010210100a5129180000000069631004a0424120000000045128016605104a50000000000000254a9610a0884110000000040032620a0500015108000000000038a38004680a41000000000000254a9610a08840000000000232166420070884d0f0000000048a20611005001850e800000004522221800880c050e0000000049111110310204250d800000004911c019819008a50d000000000003101d11c000a40c8000000000054938021280a40c0000000000018244940088840b8000000004260440d21621450b0000000000049124211804240a8700000049144d10207102b50a0000000000024b5010860844098000044042cc0119a081000e09000001b01002488908200046088000000044e18110300a0065080000000023920610803000a507800000006003823100470225000000022698014b110100030606800000000006004922100424060000000048a14010100900850580000000251180102012010505000000002514051080880185048000000025120a5405014815040000000049b226a100500035038000000042cad9280042018503000000003021181101080425028000000048a2521030c2052502000000002862021581010525018100000000034b3020500084000000000000051148a20a1804008000000000038035082500a400000006d0c49a912892511026
private theorem p122 : valid t122 rR110 mR110 := by decide +kernel
def t110 := Tree.branch s110 t111 t122
private theorem p110 : valid t110 rL109 mR106 := splice (by decide +kernel) p111 p122
def s123 : List Nat := [277, 298, 768, 896, 1280]
def w123 := cup quick s123
def rL123 := rR109 &&& wide w123
def rR123 := rR109 ^^^ rL123
def mR123 := mR109 &&& w123
def t124 := load 29 0xe0000000000050146510302840d80000000128a10c0404400c50d00000000669528d2522018050c80000445c44e28d28a24a0260c00000000000110269025040c0b8000000000042094910202840b00000000000549620206808c0a8000000000044cb0211802140a0000000031010814492514350980464460b801d21501421807090580044744529528d251010e0880000000000210189944822408000000004061c010b106006507800000000002a4aaa444040c0700000000000569380021006406800000000004a9140105006406000000000002929471110224000000022698014b11010003060500000305249245229101009e0480000000248a0554050812850400000000302101144928958503800000003022101c01100055030000042594019310810002860280000124904a20245248804e02002489010250210050018017018000000024542040080480450100000000000525d010280044008000000024511140802800c500006285449881814604200297
private theorem p124 : valid t124 rL123 mR109 := by decide +kernel
def t125 := load 124 0x3d800000002101181100b1052d3d0900000000028718012800543c800000002021031020aa05653c00000000193224240a0404453b8f00000000047212110202843b000000000002b140810502143a9f00000000044931003302143a240000000001c91c6428021439ab80000000044949883011a43900000000000192180122006438af800000452a8a90109108ad38000004003102302021181086378000000062042022021420253700000000000110a9044d040c36b300000049144d10207102b536000000002051c011310500553580000000600382310047022535000000003102101081030305348000000044749511008d08a5340000000022006a030022040500338000006014894522102025000000060a49248a4522020136328000022698014b110100030632000000000003b2380006005431800000002051c0113105005531000002d02001250910400086308000000000044998710a02143000000000000495408926030400000000003302a0222a2002652f0000000048e10804e05001152e80000441a89a87089853002e2e00000000600470c29a8000a52d800000001b11101080a000a52d000000003100d085605304752c800000001c212224e21402252c00000000409a3184e042001d00000000002a6231a2e14002152b0000000024892940c06802952a8000000043318720089088752a0029244040940840160040072980000000000449286180005429000001b010024889082000462880000000620420220214202528000000001c011a10b1050055278000000038021011911802152700441c09b02292a80a10a0272680000000600541508087021526000000005084081101030285258000000024511140802800c525004684613802b223022228070024800280234a02159042000e0000000282245224a1208a00462380000000470a8ca02152870d230000000010802e08800a004522800000001400660500420205220000000000050038029200a421800000002a224212e1180425210000000012aa872800500035208000000023518102100a003520000000002051c011310500551f8000000038030209502602ad0000192420404c04400d0040071e99800000470a8ca02152870d1e00000000000624c4721404241d8000000000022e48e40502841d0000000047204242802202151c800000000003802b102e00a41c0000000046da8598706600651b800000003021c010210100a51b000000002a224212e11804251a80000000487151940028001d1a00000000180110900006002d000000000031004202702202151900000000284cd09800c60325188000000045629510808a09551800000000230c9891003a086517800000001999021010330055170000000000038024483a00541680000000125109208c5604451600000000000210125902021415800000000001b59101030284150000000062042022021420251492800286a84e30b30c24c01614000000002051c01131050055138000000000030214511802141300000000500620e0408a840d0f80000168100490848820004612000000005448b108a890b02511800000002051c0113105005511000002d0200125091040008610800000000003021451180214100000018212894911208600860f80000124904c20486490804e00000000002289404b102882550e8000000024a2511c018003350e00000000000144a4e40808d40d8000000035915190107102b50d00000000000121224a6a02840c80000458c48a8aa89a4a00660c0000000000031025103302140b800000003102101c011000550b0000000000056c10104a03040a8000000000053138002b00640a000002d0200125091040008609800000002219030aa8330175000000000000044cb0211802140880000000554964a20245248d08000000000005014651030284078000036a226948944928c016070000000038434642d404a0450680000000639269140128925506000000003741800450288055058000000000044931003302140500000000000549620206808c04800000003022101c0110005504000000000004213ed993005403800000000003021451180214030000020050842840111811060280000388351650b1160a50060200000000091b802043029005018000000000044cb0211802140100441c09b02292a80a10a027008000000034b21084400c008500002489010250210050018017
private theorem p125 : valid t125 rR123 mR123 := by decide +kernel
def t123 := Tree.branch s123 t124 t125
private theorem p123 : valid t123 rR109 mR109 := splice (by decide +kernel) p124 p125
def t109 := Tree.branch s109 t110 t123
private theorem p109 : valid t109 rL108 mR106 := splice (by decide +kernel) p110 p123
def s126 : List Nat := [560, 582, 1094, 2118, 196]
def w126 := cup quick s126
def rL126 := rR108 &&& wide w126
def rR126 := rR108 ^^^ rL126
def mR126 := mR108 &&& w126
def t127 := load 0 0x0
private theorem p127 : valid t127 rL126 mR108 := by decide +kernel
def s128 : List Nat := [112, 196, 514, 768, 1280]
def w128 := cup quick s128
def rL128 := rR126 &&& wide w128
def rR128 := rR126 ^^^ rL128
def mR128 := mR126 &&& w128
def t129 := load 0 0x0
private theorem p129 : valid t129 rL128 mR126 := by decide +kernel
def s130 : List Nat := [516, 518, 1028, 1057, 1540, 1088]
def w130 := cup quick s130
def rL130 := rR128 &&& wide w130
def rR130 := rR128 ^^^ rL130
def mR130 := mR128 &&& w130
def t131 := load 0 0x0
private theorem p131 : valid t131 rL130 mR128 := by decide +kernel
def s132 : List Nat := [112, 322, 516, 640, 2176]
def w132 := cup quick s132
def rL132 := rR130 &&& wide w132
def rR132 := rR130 ^^^ rL132
def mR132 := mR130 &&& w132
def t133 := load 0 0x0
private theorem p133 : valid t133 rL132 mR130 := by decide +kernel
def s134 : List Nat := [168, 385, 1028, 1088, 2112]
def w134 := cup quick s134
def rL134 := rR132 &&& wide w134
def rR134 := rR132 ^^^ rL134
def mR134 := mR132 &&& w134
def t135 := load 0 0x0
private theorem p135 : valid t135 rL134 mR132 := by decide +kernel
def s136 : List Nat := [112, 514, 516, 1093, 1540]
def w136 := cup quick s136
def rL136 := rR134 &&& wide w136
def rR136 := rR134 ^^^ rL136
def mR136 := mR134 &&& w136
def t137 := load 0 0x0
private theorem p137 : valid t137 rL136 mR134 := by decide +kernel
def s138 : List Nat := [385, 561, 562, 564, 1568]
def w138 := cup quick s138
def rL138 := rR136 &&& wide w138
def rR138 := rR136 ^^^ rL138
def mR138 := mR136 &&& w138
def t139 := load 0 0x0
private theorem p139 : valid t139 rL138 mR136 := by decide +kernel
def s140 : List Nat := [70, 688, 1568, 1632, 1824]
def w140 := cup quick s140
def rL140 := rR138 &&& wide w140
def rR140 := rR138 ^^^ rL140
def mR140 := mR138 &&& w140
def t141 := load 110 0x369300000054852850819802353626800000431a80231915031d35ab80000020619310202300a53500464460b801d2150142180734ae00000000019242032600a4340000000000026619310303843380192420404c04400d00400733310000002a028022003802253280000000431a1082300e002d3200000000000630b1002200e4003180000000019214000500140000000000108044821001800d30800000004469810620230065300000000062238004682b00652faf000062444050030023021600000000000004b210802100042e800000004b1150084088042d000000000000019214000500142d8000000020e180153151851d2d000000004c8ad0a869a886252c80000000442aa617082f06252c000000003002241411400055000000000030202802300a00652b00000000000225131c690a142a80000000000244970c49881c2a0000000038014012892510b52980000000000684c4185430242900149220204a04200b002007288000000022ac08823015001d28000000004291a52200a8844d27800000000006446045a582140027000000000449110022000c0000000000500190180106006526000000001c01801400540425259e800445c44e28d28a24a026250000000000022e5404a10154248000000046518114112300e524220000000005494261c00064238000000020e180153151851d2300000000644528e283023005228000000000044ac0522684240000149220204a04200b002007218000000000044e1c018c80e42100149220204a04200b0020072080000000644528e283023005200000000018114e10310100e51f80000000000458b8016200e41f0000000026224218218000e5000000000023918212211002251e0000000000042d2129c000e41d80421c05b0219318111110271d1980043542c184930a0202e61c8000000000069631004a04241c1b000000292c4a805481442d1b80000280862042023006000e0000000000000130902030000c1a8000000000014910203083041a00000181062042023021006600000000002241080600210045191680022e234144928c0103561880000000452a8a90109108ad1800000000000628b800330054178000000000038028c8620054170000000018114e10310100e500000000001100a00800320225160000049743829899511a00c61580000000000158d9108c50141500000000298842415e04918d148000000042511302202100e51400000000302042038022021513800000005001ce1221100225000000000060040021020004251280000000390350310234042d120780000019916a1020a9047511800000000002341d200e629411004684613802b22302222807108b800000489a51a0602300a510000000000004d238002b00640f8029244040940840160040070f0000000020619310202300a50e80000000464c4ab80a4714050e0d0000000004b210802100040d8000000031005002100e006500000004a1292a8989509102360c8000000000019214000500140c00000000000628b80033005400000000002a4a91d40c8718050b000000000004892c519302340a8000000000044a2471d206240a000000000003801920420064098000000000060049221004240900000000000445a929810064088000000000069631004a04240008000000000148908021001c00000000000002921401000054070000018b189551351449400e06800000002a02802200380225060000000000042d2129c000e40580000000458a0210306200e50500000000000458b8016200e40480000000382380b801c1018d04002924404094084016004007038280000000059330202200a400030000000001921400050014000000000048a1401010090085020000000018114e10310100e5018000038030214008d05482260100000000588351550600e0050000800000108021001801000d0000000282245224a1208a0046
private theorem p141 : valid t141 rL140 mR138 := by decide +kernel
def t142 := load 110 0x36a4800000431a80231915031d362900000020619310202300a535ac0000000001582b200e544c3500464460b801d215014218073480000000000644a8288c5014342e192420404c04400d00400733b10000002a0280220038022533328000005448b108a890b025000000000000019214000500143200000000108044821001800d3180000000431a1082300e002d000000000000038035082500a430800000004469810620230065300000000046942738112aa2052f802a42a0d401c918818114072f2e8000000004b21080210004000000000031005002100e00650a0000000000019214000500142d8000000000074d26918000642d0000000000032ed0102300542c800000003a50802220280235000000000030022414114000552b800000001401aa06a0b10a552b00000000251a0208a85280e52a8000000000019214000500142a000000004d0a300880840235298000000000062b3020300014000000000044998210203000252880000000000225131c690a142800000000000244970c49881c27800000001d93492201289255270000000000046519a1030384268000000000034b3020500084260000000000050038029200a4258000000022ac08823015001d25000000004291a52200a8844d0000000000189350424109400d24088000001c01801400540425238d80000000043538026200e4231d800286a84e30b30c24c016228000000000042d2129c000e42200421c05b0219318111110272180192420404c04400d0040072100000000684330e305015005209f800000000692b0204200640020000000000144940005000c000000000022410806002100451f0000000000031023282200e41e8000000018114e10310100e5001e000000108021001801000d000000000000014494002900541d1200000046518114112300e51c9800000020e180153151851d1c1a00043542c184930a0202e61b8000000000044ac0522684241b0000000000062638002b00641a8000000000052910802300e40000149220204a04200b0020071980000000000198b4a05430241900000000000692b020420064188000000000060049221004240000000000000148908021001c178000000044e18d11804e038d170000000035002243942d40d5168000000000030223603802241600000000458a0210306200e5159400000000021016484200241500000000380062042022005514800000000001449400290054000000000030226f2221030055138000042c19513508c86e01861300000000108021001801000d128000000036711102100e00250000000000000630b1002200e41180000000458a0210306200e5110000049743829899511a00c61080000000000630b1002200e41000000000645628980109608d0f8000000000030215603802240f0000000000044921004200140e8000000018004202302100e50e0000000018114e10310100e5000000000014219510310201550d0000000059a18a9020aa03350c8000000000044999191102340c000000000002a650114103840b8000000000022490110002840b0000000000044940802802340a800000000002cb21004200340a09800000000251182180006400000000000003b238000600540900000000000449110032022400000000003800620420220055080000000020619310202300a5078000000000054938021280a407000000000004d6088441b4240683000458c4c28925110204e606000000002a0280220038022505800000000005da38002700e405002924404094084016004007048400000048a1401010090085000000018106202302202100a6038000000055214110810104050000000000431a1082300e002d028000000019916a1020a90475020000000063238004682b006501800004a1292a898950910236010000000000048a40928000a400800000000004b210802100040000000000429a322300620215
private theorem p142 : valid t142 rR140 mR140 := by decide +kernel
def t140 := Tree.branch s140 t141 t142
private theorem p140 : valid t140 rR138 mR138 := splice (by decide +kernel) p141 p142
def t138 := Tree.branch s138 t139 t140
private theorem p138 : valid t138 rR136 mR136 := splice (by decide +kernel) p139 p140
def t136 := Tree.branch s136 t137 t138
private theorem p136 : valid t136 rR134 mR134 := splice (by decide +kernel) p137 p138
def t134 := Tree.branch s134 t135 t136
private theorem p134 : valid t134 rR132 mR132 := splice (by decide +kernel) p135 p136
def t132 := Tree.branch s132 t133 t134
private theorem p132 : valid t132 rR130 mR130 := splice (by decide +kernel) p133 p134
def t130 := Tree.branch s130 t131 t132
private theorem p130 : valid t130 rR128 mR128 := splice (by decide +kernel) p131 p132
def t128 := Tree.branch s128 t129 t130
private theorem p128 : valid t128 rR126 mR126 := splice (by decide +kernel) p129 p130
def t126 := Tree.branch s126 t127 t128
private theorem p126 : valid t126 rR108 mR108 := splice (by decide +kernel) p127 p128
def t108 := Tree.branch s108 t109 t126
private theorem p108 : valid t108 rR106 mR106 := splice (by decide +kernel) p109 p126
def t106 := Tree.branch s106 t107 t108
private theorem p106 : valid t106 rR104 mR104 := splice (by decide +kernel) p107 p108
def t104 := Tree.branch s104 t105 t106
private theorem p104 : valid t104 rR96 mR96 := splice (by decide +kernel) p105 p106
def t96 := Tree.branch s96 t97 t104
private theorem p96 : valid t96 rR2 mR2 := splice (by decide +kernel) p97 p104
def t2 := Tree.branch s2 t3 t96
private theorem p2 : valid t2 rL1 universeWord := splice (by decide +kernel) p3 p96
def s143 : List Nat := [96, 112, 140, 160, 224, 640]
def w143 := cup quick s143
def rL143 := rR1 &&& wide w143
def rR143 := rR1 ^^^ rL143
def mR143 := mR1 &&& w143
def s144 : List Nat := [514, 516, 518, 1540, 2058, 2176]
def w144 := cup quick s144
def rL144 := rL143 &&& wide w144
def rR144 := rL143 ^^^ rL144
def mR144 := mR1 &&& w144
def t145 := load 0 0x0
private theorem p145 : valid t145 rL144 mR1 := by decide +kernel
def s146 : List Nat := [112, 528, 544, 1036, 1056, 1568]
def w146 := cup quick s146
def rL146 := rR144 &&& wide w146
def rR146 := rR144 ^^^ rL146
def mR146 := mR144 &&& w146
def s147 : List Nat := [28, 1056, 1066, 2076, 224]
def w147 := cup quick s147
def rL147 := rL146 &&& wide w147
def rR147 := rL146 ^^^ rL147
def mR147 := mR144 &&& w147
def t148 := load 0 0x0
private theorem p148 : valid t148 rL147 mR144 := by decide +kernel
def s149 : List Nat := [28, 526, 896, 1045, 2083]
def w149 := cup quick s149
def rL149 := rR147 &&& wide w149
def rR149 := rR147 ^^^ rL149
def mR149 := mR147 &&& w149
def t150 := load 0 0x0
private theorem p150 : valid t150 rL149 mR147 := by decide +kernel
def s151 : List Nat := [514, 518, 546, 1028, 1540, 2112]
def w151 := cup quick s151
def rL151 := rR149 &&& wide w151
def rR151 := rR149 ^^^ rL151
def mR151 := mR149 &&& w151
def t152 := load 0 0x0
private theorem p152 : valid t152 rL151 mR149 := by decide +kernel
def s153 : List Nat := [385, 561, 562, 564, 1568]
def w153 := cup quick s153
def rL153 := rR151 &&& wide w153
def rR153 := rR151 ^^^ rL153
def mR153 := mR151 &&& w153
def t154 := load 0 0x0
private theorem p154 : valid t154 rL153 mR151 := by decide +kernel
def s155 : List Nat := [516, 518, 1028, 1057, 1540, 1088]
def w155 := cup quick s155
def rL155 := rR153 &&& wide w155
def rR155 := rR153 ^^^ rL155
def mR155 := mR153 &&& w155
def t156 := load 0 0x0
private theorem p156 : valid t156 rL155 mR153 := by decide +kernel
def s157 : List Nat := [1028, 1129, 224, 912, 2440]
def w157 := cup quick s157
def rL157 := rR155 &&& wide w157
def rR157 := rR155 ^^^ rL157
def mR157 := mR155 &&& w157
def t158 := load 38 0x12800000000004d290206200a412000000000004490a83121034118b800447441a8924a110051e1100000000258a84408108007510800000003021841701181015100000000000031028910802240f8000000016212228228000e50f000000002b02a424aaa000ad0e8029244040940840160040070c8e00000000059330202200a40d8000000000045123919300740d0000000000031014902200a40c8000000000055138007000a4000c0000000001921400050014000000000030012810810002150b000004a02c4ac09d10c50c460a800000000001c014910600640a06000233212c8a491140052e0980000000498c44210110007509000000000002962449c0018c08800000002a8a9898001400650800000000400280200170007507800000001421951031020155070000000000026f1d01c00064068000000000028a2800c000a40000000000600541508087021505800004b34c42d09b11c206060500000000400280200170007504800000000004a91401050064040000000030226f22210300550380000000000468a802050064030000000000050038029200a402800000003802801801181015020000000e18800a00700600560180000000180014010006000d0100000000464acb2020c000a500008000000003b238000600540000000000000659b8006200a4
private theorem p158 : valid t158 rL157 mR155 := by decide +kernel
def s159 : List Nat := [392, 514, 526, 534, 1540]
def w159 := cup quick s159
def rL159 := rR157 &&& wide w159
def rR159 := rR157 ^^^ rL159
def mR159 := mR157 &&& w159
def t160 := load 0 0x0
private theorem p160 : valid t160 rL159 mR157 := by decide +kernel
def s161 : List Nat := [267, 834, 1291, 1056, 2315]
def w161 := cup quick s161
def rL161 := rR159 &&& wide w161
def rR161 := rR159 ^^^ rL161
def mR161 := mR159 &&& w161
def t162 := load 104 0x33800000002101181081020705332680000026211018b189889d3280000000458a0210306200e532000000001c212224e21402253180000000258a8440810800753100000000400280200170007530a9a924404094084016004007302d80000000048405222510142fae800000202062022005001d2f000000003800620420220055000000000000048a38005500742e0000000012611102100e00750000000000000630b1002200e42d2b80000000038018e03000742c8000000024720608080080252c00000000000688b020500074000000000030012810810002152b000000000001901289010a842a8000000012611102100e00752a000002492091401289250096000000000000052638002500a42900000000202062022005001d288000000000042630203000742800000000600470c29a8000a527800000000001921400050014270000000030203000a0070055000000000000022f180007005426150000000004d290206200a425a10000001c112149540c02152500000233212c8a491140052e2480000000230c04028098811d240000000040030202802500752380000000000424a8014400a4230000000000028025290300e42280000000468464491c60011d220000000049122210200a00352180000000500620e0408a840d0000192420404c04400d00400720800004b34c42d09b11c2060620000000000001c019210500541f8000000040028020017000751f000000000002665084150a141e9b000000382380b801c1018d1e00000000390c6880a286b80d1d8000019863233091311250861d00000000000424a02070001c1c80421c05b0219318111110271c0000000007040e11891000e51b80192420404c04400d0040070000000000684330e3050150051a8000000047080a468d44460d1a0000000028228020e16200e5199800000000059330202200a4190000020603000e00a007005618800000004841020510470295000000000040e21120a9c000e517800000005014b74211030065170000000e18800a00700600561680000000180014010006000d16000000000003b2380006005415800000003022a806200a005500000000000004a9140105006414858000000004a51030a100641400000000600470c29a8000a513800000000004712100620074130000000000054938021280a4128d000000382380b801c1018d12000000003903843801c80075118000000000055116a14000641100000000684330e3050150051080000000180110900006002d100e80000000026610306200540f8000000e18800a00700600560f00000000140008005001800d00000000004c9a2200e00a000d0e0000011102100e00a00700660d8000020602800e00a0070066000000000000014910102882840c800000005182209c081881450c0000015862952890b10931060b800000000004249c010100640b0000000028022050811010350a800000002a4d1140ac1086250a00149220204a04200b0020070980000000180110900006002d090780000030226f222103005508800000000003b2380006005408000000001c011a10b10500550000000000070610a162132075070000000000019302140610ac068000020602800e00a00700660600000000000380371021006400000000000003cd18010800e40500000000433187200890887504800000001c112149540c021504000000002d74952960442515038000000000030214882800740300000000000433280143007402800000000004492100420014020000000042124a02100700650180000000180110900006002d010000000031005002100e0065008000000012911102800e007500000000000004469c010200e4
private theorem p162 : valid t162 rL161 mR159 := by decide +kernel
def t163 := load 40 0x13840000002a224212e11804251308000000000429a1282100e4128b800000420a8820e1990505120e800000498c4421011000751180000000000192128101028411100003021111010420070066108000000038030209502602ad0480000000180110900006002d0f8000000042511302202100e50f0000000031008e03883000e5048000000044998210203000250e0000000021093902800e00750d8000000000038018e03000740d0000000042511302202100e50c8000000020e180153151851d0c000000000002319401180074008000000031004202702202150b00000000404a502621d108850a8000042891102800e00700660a0000030211110104200700660980000000000245108021008409000000000002902452008c440880000000180110900006002d048000000031005002100e00650780000000102062042008801d0700000000000450182244808c06800000000001924008c4050406000000000002209921010304058000023090a0300150070056050000000044998210203000250480000000380062042022005500000000000002319401180074038000000043519515323900e5030000000027010219918d08d50280000000458a0210306200e502000000000004332801430074018000000031008e03883000e5010000000000042b2801180224008000000040522e02100e007500000000003001281081000215
private theorem p163 : valid t163 rR161 mR161 := by decide +kernel
def t161 := Tree.branch s161 t162 t163
private theorem p161 : valid t161 rR159 mR159 := splice (by decide +kernel) p162 p163
def t159 := Tree.branch s159 t160 t161
private theorem p159 : valid t159 rR157 mR157 := splice (by decide +kernel) p160 p161
def t157 := Tree.branch s157 t158 t159
private theorem p157 : valid t157 rR155 mR155 := splice (by decide +kernel) p158 p159
def t155 := Tree.branch s155 t156 t157
private theorem p155 : valid t155 rR153 mR153 := splice (by decide +kernel) p156 p157
def t153 := Tree.branch s153 t154 t155
private theorem p153 : valid t153 rR151 mR151 := splice (by decide +kernel) p154 p155
def t151 := Tree.branch s151 t152 t153
private theorem p151 : valid t151 rR149 mR149 := splice (by decide +kernel) p152 p153
def t149 := Tree.branch s149 t150 t151
private theorem p149 : valid t149 rR147 mR147 := splice (by decide +kernel) p150 p151
def t147 := Tree.branch s147 t148 t149
private theorem p147 : valid t147 rL146 mR144 := splice (by decide +kernel) p148 p149
def s164 : List Nat := [14, 112, 514, 516, 1028]
def w164 := cup quick s164
def rL164 := rR146 &&& wide w164
def rR164 := rR146 ^^^ rL164
def mR164 := mR146 &&& w164
def t165 := load 0 0x0
private theorem p165 : valid t165 rL164 mR146 := by decide +kernel
def s166 : List Nat := [514, 518, 546, 1028, 1540, 2112]
def w166 := cup quick s166
def rL166 := rR164 &&& wide w166
def rR166 := rR164 ^^^ rL166
def mR166 := mR164 &&& w166
def t167 := load 0 0x0
private theorem p167 : valid t167 rL166 mR164 := by decide +kernel
def s168 : List Nat := [518, 2160, 336, 848, 1360]
def w168 := cup quick s168
def rL168 := rR166 &&& wide w168
def rR168 := rR166 ^^^ rL168
def mR168 := mR166 &&& w168
def t169 := load 17 0x800000000000266103062005407800000004c52c62949a50705070000011102100e00a0070066068000000000026a140038827406000000003100aa02702202150580000000000302256042038405028000000002528383221034048000000000028e1c410303840400000000000270a1012504240380000000489910106022002d0300000000108021001801000d0000000000310180140091827502000000004382381270381035018000014e14a22aa2b248810e010049120204a04200a0030027008000000000044728002300e40000000000108021001801000d
private theorem p169 : valid t169 rL168 mR166 := by decide +kernel
def s170 : List Nat := [516, 518, 1028, 1281, 1540, 1032]
def w170 := cup quick s170
def rL170 := rR168 &&& wide w170
def rR170 := rR168 ^^^ rL170
def mR170 := mR168 &&& w170
def t171 := load 0 0x0
private theorem p171 : valid t171 rL170 mR168 := by decide +kernel
def s172 : List Nat := [112, 582, 774, 1157, 1540]
def w172 := cup quick s172
def rL172 := rR170 &&& wide w172
def rR172 := rR170 ^^^ rL172
def mR172 := mR170 &&& w172
def t173 := load 9 0x40000043542518718592600a6038000000000069ab2631004240300000000000458b8016200e40280000181062042023021006602000000000004a91401050064018000000000031023883302140100000000108021001801000d0080000000180020006002802500000000003021c40620060055
private theorem p173 : valid t173 rL172 mR170 := by decide +kernel
def s174 : List Nat := [3, 550, 789, 1294, 2118, 2357]
def w174 := cup quick s174
def rL174 := rR172 &&& wide w174
def rR174 := rR172 ^^^ rL174
def mR174 := mR172 &&& w174
def s175 : List Nat := [10, 534, 2688, 3145]
def w175 := cup quick s175
def rL175 := rL174 &&& wide w175
def rR175 := rL174 ^^^ rL175
def mR175 := mR172 &&& w175
def t176 := load 74 0x2491800000429a42981807001d241d800000000624b801130064238000000027010219918d08d5230000000030211310b1070c45228000000000022490110002842200000000000424b102000224218000000000048095520207042120000302111101042007006620800000000002101a48420014000000000030202802300a00651f800000004251ca11102200751f0000000000045123919300741e8000000048820205004a0185001e000000000688b020500074000000000000063931003182241d1880042b409a5124a180089e1c800000000004351c011000741c000000000006044890c4842c1b8000000024222614292501151b000000004401400a803002351a80000000449c2320204200751a00000249209140128925009619800000003021c010210100a500190000000003cb38002e0074000000000000052638002500a418000000000002319401180074178000000000025d90103800741700000000000446a2b10202ac168000000000016e8841831034160000042198a92a88587180361580000000000445b0202802341500149220204a04200b0020071493800441a89a87089853002e14000000001400500380300075120000000000034b3020500084130000018b189551351449400e128000000014005003803000751200000000000684b020300234000000000010b107102101070511048000004604aa40d405811d1080441c09b02292a80a10a027100a80000000028950807202340f8d8000004d244719302100550f0000000000069631004a04240e8000000029518100a00700550e00000000600470c29a8000a5000000000044998210203000250d0000000000074d26918000640c8000000000048099890108840c0000040320711b10302300760b800000000004b210802100040b0000000020205105000300150000000000000592b8008d00640a0000018b189551351449400e098700000000031024487202340900000000000452108029021408800000004401400a8030023508000000000004d32020500034078000000030226f222103005500000000005855000500300215068000000000013a02235131040600000000000292140100005405800000000003101920420214050000000000059330202200a4000000000048ca0228c9a808cd040000000000024a1030210154038000000048ca0228c9a808cd030000000000024d1100c482340280000181062042023021006602000000000004a914010500640180000000140008005001800d0100000000000266103062005400800000001800200060028025000000000031002200e00a0055
private theorem p176 : valid t176 rL175 mR172 := by decide +kernel
def t177 := load 75 0x250b800000000429b101c00214248f000000226a81901021011d2418000285a06928925440046e23800000000002241449430074231b8000000001921400050014229f000000401c00c3a046808d22000000001c011a10b105005521800000000001aa1901400074210000000030213191110202152080192420404c04400d00400700200000003020500230220215001f80000069a62433082300750000000000000698b1004482141e8000000042524718100700551e0000000000022f18000700541d800000002051c011310500551d0000000014005003803000751c800000000004494101020304001c00000000062b30203000140000000000000688b0205000741b0000000018114e00700600551a800000000004a914010500641a000000000002511100220004198000000018115500700600551900000000000292140100005418800000002051c0113105005500000000003020500230220215179300000048ca0228c9a808cd170000000022e18102302100a5168000000000050146540707041600149220204a04200b002007158000000028094900a007005515000000003101411010a504251494000000000130902030000c000000000030203000a0070055138000000050018098010000650000000000302042038022021512800000004954564526452045120000000022b1474008488475118000000000022f1800070054110000000000045214002900541080000000000452202038002c10000000000004d320205000340f8000000000059ab800300054008000000030226f22210300550e8000018b189551351449400e0e000000004d244719302100550d8000000000038018e03000740d0000000000004a840e9260440c800000001c011a10b10500550c00000000280a4a00a00700550000000000600470c29a8000a50b0500000000019302140610ac0a80000000000310292022040c0a00000000000501171411870409800000001811550070060055090000000000019211010602240880000000000236159010954408068000000004d2b02042006407800000000002921401000054070000000038005601200a007500000000006004002102000425060000000030208a06a05000750580000000240a90c42c910055000000000020205105000300150480000000000430954a9280ac0400000000000424184983007403800000000004322268089c24030000000048142518192600a5028000000000038018e030007402000000000001491020308304018000000030203000a0070055010000000029518100a00700550080000000000292140100005400000000001c011a10b1050055
private theorem p177 : valid t177 rR175 mR175 := by decide +kernel
def t175 := Tree.branch s175 t176 t177
private theorem p175 : valid t175 rL174 mR172 := splice (by decide +kernel) p176 p177
def t178 := load 45 0x160000000031230210b1070c45158a80000000042991a0280074150e000201c274071530330236148000000000029a94005000741400000000000445b0202802341380000000429a42981807001d13000000000002271281020504128f80000028822421018182751210992420404c04400d0040070011800000000644d0102802340011000000000535b0202300640000000000000684b0203002341000000000400182102030002d0000000000000589302050042c0f00000000400182102030002d0e800000000004d320205000340000000000000688b0205000740d8000000049190105184200a50d0000042b409a5124a180089e0c80000000000452202038002c0c0000000000044921004200140b8000000011a11902800a0075000b00000000062b302030001400000000000003cb38002e00740a038000000003901c0129007409800000004331872008908875090000000000030214882800740885800000000449110022000c080000000028011802800700650780000000000449991911023407002924404094084016004007000680000030202802300a00650006000000000390380371006400000000000006b2b1003802240500000000470a8ca02152870d04800000002801180280070065040000000030202802300a00650000000000500180980100006503000000000006044890c4842c028000000048142518192600a5020000000029498110310200a50180000000000210130908023401000000004499821020300025000080000000038035082500a4000000000000055138007000a4
private theorem p178 : valid t178 rR174 mR174 := by decide +kernel
def t174 := Tree.branch s174 t175 t178
private theorem p174 : valid t174 rR172 mR172 := splice (by decide +kernel) p175 p178
def t172 := Tree.branch s172 t173 t174
private theorem p172 : valid t172 rR170 mR170 := splice (by decide +kernel) p173 p174
def t170 := Tree.branch s170 t171 t172
private theorem p170 : valid t170 rR168 mR168 := splice (by decide +kernel) p171 p172
def t168 := Tree.branch s168 t169 t170
private theorem p168 : valid t168 rR166 mR166 := splice (by decide +kernel) p169 p170
def t166 := Tree.branch s166 t167 t168
private theorem p166 : valid t166 rR164 mR164 := splice (by decide +kernel) p167 p168
def t164 := Tree.branch s164 t165 t166
private theorem p164 : valid t164 rR146 mR146 := splice (by decide +kernel) p165 p166
def t146 := Tree.branch s146 t147 t164
private theorem p146 : valid t146 rR144 mR144 := splice (by decide +kernel) p147 p164
def t144 := Tree.branch s144 t145 t146
private theorem p144 : valid t144 rL143 mR1 := splice (by decide +kernel) p145 p146
def s179 : List Nat := [68, 70, 132, 196, 136, 1092]
def w179 := cup quick s179
def rL179 := rR143 &&& wide w179
def rR179 := rR143 ^^^ rL179
def mR179 := mR143 &&& w179
def t180 := load 0 0x0
private theorem p180 : valid t180 rL179 mR143 := by decide +kernel
def s181 : List Nat := [896, 129, 257, 98, 258, 259]
def w181 := cup quick s181
def rL181 := rR179 &&& wide w181
def rR181 := rR179 ^^^ rL181
def mR181 := mR179 &&& w181
def t182 := load 0 0x0
private theorem p182 : valid t182 rL181 mR179 := by decide +kernel
def s183 : List Nat := [80, 112, 266, 272, 336, 768]
def w183 := cup quick s183
def rL183 := rR181 &&& wide w183
def rR183 := rR181 ^^^ rL183
def mR183 := mR181 &&& w183
def t184 := load 0 0x0
private theorem p184 : valid t184 rL183 mR181 := by decide +kernel
def s185 : List Nat := [3080, 1088, 2112, 644, 2176, 2240]
def w185 := cup quick s185
def rL185 := rR183 &&& wide w185
def rR185 := rR183 ^^^ rL185
def mR185 := mR183 &&& w185
def s186 : List Nat := [112, 582, 774, 1157, 1540]
def w186 := cup quick s186
def rL186 := rL185 &&& wide w186
def rR186 := rL185 ^^^ rL186
def mR186 := mR183 &&& w186
def s187 : List Nat := [128, 2050, 2064, 2178, 2697]
def w187 := cup quick s187
def rL187 := rL186 &&& wide w187
def rR187 := rL186 ^^^ rL187
def mR187 := mR183 &&& w187
def s188 : List Nat := [1088, 1344, 516, 784, 1792, 2048]
def w188 := cup quick s188
def rL188 := rL187 &&& wide w188
def rR188 := rL187 ^^^ rL188
def mR188 := mR183 &&& w188
def s189 : List Nat := [2112, 2240, 514, 672, 2688, 1024]
def w189 := cup quick s189
def rL189 := rL188 &&& wide w189
def rR189 := rL188 ^^^ rL189
def mR189 := mR183 &&& w189
def s190 : List Nat := [66, 68, 70, 196, 266, 1280]
def w190 := cup quick s190
def rL190 := rL189 &&& wide w190
def rR190 := rL189 ^^^ rL190
def mR190 := mR183 &&& w190
def t191 := load 0 0x0
private theorem p191 : valid t191 rL190 mR183 := by decide +kernel
def s192 : List Nat := [66, 112, 2112, 2176, 2240]
def w192 := cup quick s192
def rL192 := rR190 &&& wide w192
def rR192 := rR190 ^^^ rL192
def mR192 := mR190 &&& w192
def t193 := load 0 0x0
private theorem p193 : valid t193 rL192 mR190 := by decide +kernel
def s194 : List Nat := [80, 112, 132, 672, 224, 256]
def w194 := cup quick s194
def rL194 := rR192 &&& wide w194
def rR194 := rR192 ^^^ rL194
def mR194 := mR192 &&& w194
def t195 := load 0 0x0
private theorem p195 : valid t195 rL194 mR192 := by decide +kernel
def s196 : List Nat := [1280, 1092, 1120, 1380, 1792, 2242, 2256]
def w196 := cup quick s196
def rL196 := rR194 &&& wide w196
def rR196 := rR194 ^^^ rL196
def mR196 := mR194 &&& w196
def t197 := load 114 0x389c464460b801d2150142180738000000004c61d0a200320d0d378000008c08802a0840441c063700000180062042031023021636ab8000005d2170966180220536000000001d6cd09d2044184d3580000446c449d0970984881635000000005c6cd0cc6140184d3480000000572966170c404325340043a18c98807002a030054733800000004c41709d00a10a0533000004c61d2166062880881632804321800848840808a0080732000004381d21708330320a863180000000430170aa00d08c653100000450cc6460b801802806308000000028018007002802353000433185981062031022042f2f80384632444440aa0280084f2f000000000004d0984c2802142e800000004c684023002302252e000000005508460a162002252d8000000016622203002302152d000000001c018014005404252c8000042108806202302202162c00000222084062042023021600000004c644496608c0840a862b000000000001d21c523002242a800000001c84c8a3a02908852a000001ca6d605202b022021629800000001d91c5c21050042d29000000002894211400500c0528800000002c51c8c200290c8d28000000001d21a84200300a1527800006c51d10d18a50a90a1627000000001c9140050842023526800000002202c60660d08c8d2600000000460042238030021525800000002c8c408440428425250045628d284070046050038724800000002801c9046023021524000000002a91800508420215238000000028018007002802352300452a89a80862050842023722800000002224c618006603252200000062444050038022021621800000000202d11500428425210000000063102a0c0d400425208000000063b1810880620205200000022208406204202302161f804522800890880810c008071f000000004c5ac49d01a90c0d1e800000002c6cc49c81720c0d1e000000004c646417003202151d80000450cc6460b8018028061d000001d04302d083a0d102861c800000004c8a800c60c5052500000003a01c89a116028428061b8f2a42a0d401c918818114071b000000003c5ac8ac5180144d1a800000001cdac89c9084144d1a002c89469a5142046021081719800000003c91a89a51404205190000008c08802a0840441c061880000285a849c89a8944842618000000001a5980031023021517800000003a99a51a8a80229517002391549500a803102808c716800000002c41a89c8062060516000000002c51c8c200290c8d1580000288ac52a0d401404406150000000038507062042802151480229140044844040860040714000000002c52a41a8029022513800002c51c91a50a18408426130000000028018007002802351280544629284280c60440044f1200000000388885062620021511800000001a5421028023022511000000001c018014005404251080000421088062023022021610000002c52849a505404407060f800002381c91a882b029070600000000002281a8c600c88c550e800005c04664c0ca015014060e0000000046a1711c006a0c4d0d80000000280970c200d0884d0d00000380270a8d2819c214060c8000000046da709d088c880d0c0000000046426618d08484450b8000000000047217594204440b000000004c0a6b1c20840c250a800000002894211400500c050a0000046828816a08d068884609800000004694c42800880c0d090000038017116a98414214060880000000472220066084080d08000000002a918005084202150780000000280180070028023507000000002712200888428425068022b1469420a102a021081f06000000001812714400b10895058000000038507062042802150500000000444a8817004488150480229140044844040860040704000000001801710b106a0665038000000018d062444023021503000000003888850626200215028000006205042802802302260200000062042620428420220601802391549500a803102808c70100000465379029085881080e008000000047214006a088081500000000002661400710708295
private theorem p197 : valid t197 rL196 mR194 := by decide +kernel
def t198 := load 51 0x19000000004aa2b11400520b15188000008c08802a0840441c06180d00042b4292b1271289080e17800000006b227126a280140517000000002bb4b12b20282895168026a452cb1440850881021716000000006ab4b14aa2202895158000000067326a2714204525150045628d284070046050038714800000004a82712b00c08c051400000222084062042023021613804522800890880810c0080713000004aa2b226a063081080e12800004542b22710528520c4612000000004502711c00b10aa511800004314aa46138028018061100000000280180070028023510803885524284211c01800897100000007015004203002302160f8000000006214205063162050f000000002a028022003802250e800000004ab02015004284250e0000000063102a0c0d4004250d8000000063b181088062020500000004aa42926a08c0880c460c800000000002a91ae98108440c000000000002b22a895004240b80433185981062031022042f0b000000002b22c44400500c0d0a800000002a44a515604488450a000000000004a52a9222084409800000006a14b09c80c5080d09000000004404a88c88a50b1508800004314aa461380280180608000000001401a582a0230225078043a18c98807002a030054707000000004aa468270052040d06800005a8ab08b18c88c48c0e06000002a65ba032046842040e0580000000284c501a8084842505000000004a51800aa0a8832504800003c02a52c0a60188180604000000002b3280046023020503800000001a59800310230215030000000028006205283002150280000000280180070028023502000000005508460a162002250180000421088062023022021601000000006b42aa1a81c00c0d00800000002a91800b1050042500000002b04501b10560b08446
private theorem p198 : valid t198 rR196 mR196 := by decide +kernel
def t196 := Tree.branch s196 t197 t198
private theorem p196 : valid t196 rR194 mR194 := splice (by decide +kernel) p197 p198
def t194 := Tree.branch s194 t195 t196
private theorem p194 : valid t194 rR192 mR192 := splice (by decide +kernel) p195 p196
def t192 := Tree.branch s192 t193 t194
private theorem p192 : valid t192 rR190 mR190 := splice (by decide +kernel) p193 p194
def t190 := Tree.branch s190 t191 t192
private theorem p190 : valid t190 rL189 mR183 := splice (by decide +kernel) p191 p192
def t199 := load 53 0x1a0000010808c08802a0c4084619800004408a1081023005000e1909000233212c8a491140052e188000000000022899210108c4180e00000000020545210802341780000201c274071530330236170000000000044aa24180005416930000002051c0113105005516000000000004521080290214158000000044a2800700460385150000000014112810048a000d14800000002a028022003802251400000000380062042022005513800000000001c019210500540980000200442144808001000612800000002cd59144048a491512000000002c52a41a80290225118000000000045128007b0054110000000022410806002100451080000000380062042022005510000000000001c89c011300540f8000000048a14010100900850f0000000028018010106203850e80000200442144808001000600000003891801002c52c8a8960d800000002a4d1140ac1086250d000000000005444b238000540c8000000000045224010102840c00000384a802001a89a5184e0b8000000000049090890802240b000000002a028022003802250a8000000038006204202200550a00000000280180070028023509800000002961010468a8832d0000000100422229004000800608800000000005401250390054080000000000012590105002b407800000000000a138502310840700000000070044149248942d0680000124924200a2924502460600000249209140128925009605800000003801c00488250055050000000000024510802100840480000000000281144842204404000000002488452a00a812850380000000380062042022005503000000002801800700280235028000000028018010106203850201000384a802001a89a5184e01800003891801002c52c8a89600000000000001a58a11080044008000036a146a28a24928881600000004682712d08710ca0a06
private theorem p199 : valid t199 rR189 mR189 := by decide +kernel
def t189 := Tree.branch s189 t190 t199
private theorem p189 : valid t189 rL188 mR183 := splice (by decide +kernel) p190 p199
def t200 := load 89 0x2c0000018106204202302100662b8d80000013088884440401452b0000000000042498610203042a9e00042b409a5124a180089e2a00000000000685030e2020a4298000000000043028590205042900000000424a2e184082006528a4000000000125148910042c280000000000044712510102842780000000154c0d2a02950c0d2700000000380062042022005526800000002801800700280235260000028025124a1c4140884e25800000000003491020a800242500000000227544908014006500248000001c011a10b105005500000000000001c016490b0064238000000000043211004284242300000000000140c3202111042280000000182130100251000d22000000004202200c4050042d2180000000000688b84d400064210000040028118481000200062080000000000130902030000c20000000004401401020a103851f80000124904a20245248804e1f0000000000048d18c8509104001e8000000004649c00aa006400000000004061c010b10600651d8000000000038012603a00641d0000000000043211004284241c80000000000140c3202111041c000000001100a108583302351b800000001264208c41c019051b16800000000424c9505021641a8000000000014112610203841a0000000028d11a46042e0a1519800000000001489449020504190000000029294812110802851880000000380062042022005518000000002801800700280235178000044048a4911c4180844e00170000001c011a10b105005500000000000001c01a491300541600000594984930922920902615800000000a8084192490981d15000000000001c0184904806414918005521401004c64d0c526140000000028018007002802351380000000000486154910031413000000005400a1081021006512800000004401401020a103851200000544c40400170966144e0000000000000166862110004411000005b1185c30c24930842610800000002801800700280235100000000000048615491003140f800000000007b211911006240f000000005400a108102100650e8000049241218013092601260e000000004401401020a10385000000010042222900400080060d0000000000024a43a110089c0c800000000004521c010203840c0000000043932a02250920750b800000002914400a808503850b0000000000024a10207002840a8000000063038005002b00650a0000042b409a5124a180089e09860000006574954562042515090000000000029214814000540880000000000592101070001408000000000003121c0052006407800000004549021010420145070000000028018007002802350680000000460062418a0a207500004522800890880810c008070580000402a2720718b02b02360500000000496b5111028d24e50480000000000592b8008d0064040000000000024a40640408140380000000460440420038021503004522800890880810c00807028180000000046991211006240200000100422229004000800600000000002119d04500d4010d01000000004061c010b1060065008000010042222900400080060000000000000258c520889104
private theorem p200 : valid t200 rR188 mR188 := by decide +kernel
def t188 := Tree.branch s188 t189 t200
private theorem p188 : valid t188 rL187 mR183 := splice (by decide +kernel) p189 p200
def s201 : List Nat := [20, 66, 68, 70, 196, 770]
def w201 := cup quick s201
def rL201 := rR187 &&& wide w201
def rR201 := rR187 ^^^ rL201
def mR201 := mR187 &&& w201
def t202 := load 0 0x0
private theorem p202 : valid t202 rL201 mR187 := by decide +kernel
def s203 : List Nat := [640, 896, 1028, 1288, 1792, 2048]
def w203 := cup quick s203
def rL203 := rR201 &&& wide w203
def rR203 := rR201 ^^^ rL203
def mR203 := mR201 &&& w203
def t204 := load 74 0x2488800000000384b91444400c240000000000048d18c85091042380000000000289a801820064230e00000043932a022509207522948000000001c018e10b00a4221980000038a33162030a604d2180000000000291a1006202342100000000000294a85a80006420800000000004812389020704200000000023940c9c01988a151f9b00000048821018415402351f1d00000000014494002900541d9e800000070610a1621320751e000000000004711c010700a41d8000000029020710803100c5000000000054428021010210151c80000445c44e28d28a24a0261c000000001f4a8503011900651b800000002a00a120e105111d000022914004484404086004071a8000000019a43880548443851a00000000070610a1621320751500000000487151940028001d190000000000035220207003841880000000000291a1006202341800000000650c589d115308851780000000000294a85a800064170000000058550005003002151680000000140040029005001d1600000000487151940028001d15800000000001c89c01130054150000000045490210104201450000000000628450a02110101514000000000005923801c000a41380000000491292038028207513000000002100c0889852842d1280000000000484212145021412000000000001924008c4050411800000005400a10810210065110000000000028019214000a410800000002801800700280235100000000000014894490205040f80000000502480c3240a11050f000000004401401020a10385000e8000000006a92021c0006400000000000006712101c000640d8000000000038a38004680a40d00000000000438a3310202840c800000000001071014b20a840c000000000004322348051d040b8000000000045221002302240b0000000023940c9c01988a150a8000000000018998014800a40a000000005312021c0110108509800000000004b210802100040900000000487151940028001d0000000000110090826022002d08000000000003261924284014078000000048a0460302100185070000000000040812891002340680000000000294a85a8000640600000000000492c46a020284058000000000028994012200640500000000000490886220108c04800000000004521c01020384040000000000038034604480a4038000000023940c9c01988a150300000000239182122110022501828000000006089c00aa00a402000000000004d290206200a401800000000001c018017680a401000000002801800700280235008000000000041099213503040000000000502480c3240a1105
private theorem p204 : valid t204 rL203 mR201 := by decide +kernel
def t205 := load 78 0x268000001008c18800a0c40446260f000446c05930926280085e259500000000028a424c01038425000000004882101841540235248000018a981c24926050111e240000000000034621008a0224238000000044118410e2948305231a4321800848840808a00807229e00000000038035980a001c22210000004a82712b00c08c05218000000040a912148025040d000000000028018010106203852080000000108044821001800d2000000000202062022005001d1f80000000464acb2020c000a51f0000000022422098412600a51e8000000042cad92800420185000000000000043321011082141d8000000069a60038484200a51d0000048822494484001000a61c80000000450a8095882300a51c000000000001c012610500a41b8000000043a2149c015886251b000002004421448080010006001a8000000004711c010700a400000000000001d01c016e81141980000249209140128925009619000004002811848100020006188000000000024a202070001418000000002822502001308015178000048822494484001000a6170000000000038034604480a4168000000000028a28012880a4160000000023940c9c01988a1500158000000004711c010700a400000000000001c81c01b580a41480000000000490c2640802341400000000000424c9505021641380000000000130a9284240cc1300000000446a1014011200a5128000000000019212810102841200000000000220992101030411800000004202200c4050042d1100000000202062022005001d10800000003800620420220055100000000028018010106203850f8000000046006241510610ad00004321800848840808a008070e8000000000038024a05600a40e0000000000044940802802340d8000000000044920207002840d0800000024a45602150a11350c80000000000248a2521002340c000000000004491c011300540b8000000000059ab8003000540b0000000000042e21002201840a8000000028d11a46042e0a150a00000000193427040c10c075098000000028018007002802350900000420486490aa8281029600088000000006aa2101c0005400000000000006724011c00054078000000000024a20207000140700000000000452210023022406800000000002922100300234060000000049140920a154850505800006992892512432412026050000000069a60038484200a504800000004202202020c08545040000000049128a1c009808a5038000040028118481000200060300000000280180070028023502800002004421448080010006020000000024a21241118c888501810000000004d62021c1070400000006d0a89c514492510226008000000022006a0300220405000000000000026b0622100084
private theorem p205 : valid t205 rR203 mR203 := by decide +kernel
def t203 := Tree.branch s203 t204 t205
private theorem p203 : valid t203 rR201 mR201 := splice (by decide +kernel) p204 p205
def t201 := Tree.branch s201 t202 t203
private theorem p201 : valid t201 rR187 mR187 := splice (by decide +kernel) p202 p203
def t187 := Tree.branch s187 t188 t201
private theorem p187 : valid t187 rL186 mR183 := splice (by decide +kernel) p188 p201
def s206 : List Nat := [560, 80, 96, 140, 160, 224]
def w206 := cup quick s206
def rL206 := rR186 &&& wide w206
def rR206 := rR186 ^^^ rL206
def mR206 := mR186 &&& w206
def t207 := load 0 0x0
private theorem p207 : valid t207 rL206 mR186 := by decide +kernel
def s208 : List Nat := [514, 560, 768, 1280, 1792]
def w208 := cup quick s208
def rL208 := rR206 &&& wide w208
def rR208 := rR206 ^^^ rL208
def mR208 := mR206 &&& w208
def t209 := load 87 0x2b0b00000000030223320285042a8000000010862a322680e40d2a14000000000193005422142c298000000044c42c491c0c081d290000000000042b2801180224288000000038003902502100e5281f000233212c8a491140052e278000000000049110302200e427000003022021c0188180140626a18000000003021c015500542624000000000202184850040425804321800848840808a0080700250000003021c4062006005500248000002051c0113105005500000000000005d11c010500542380000000400182102030002d230000000000044a20205001842280000000000406224159042400220000002051c0113105005500000000000001c89c01130054210000042b409a5124a180089e208000000000024a1100620054200000000000044a2020500184001f8000003021c40620060055000000000000026610306200541e80000000452c41a8189100551e0000000000062a23294000a41d8000000014012806002900551d1700000000043021014a82241c8000018106202302202100a61c000000002100c008a04a04251b9b00000000e10a8060051c051780000000591230404408202d1a990000000001c011205200541a0000000052518110810310251980000000106102032030002d0000000000210118108102070518800000000001c89c011300541800000000591230404408202d1780000000000585280051005400000000006291800908260065168000000000024440918602241600000000000449210042001415800000003022a806200a00551500000302210188108103102614800000000005852800510054000000000000048742128900541380000000433421981890808d1300000000000324e202a0010c1280000000000249d010308304120000000029423424aa14042d11800000000002871801280054110000000000028114484220441080000280862042023006000e100000000063238004682b00650f8000000000052922918000640f00000000000144940005000c0e800000003021c406200600550e0d000000554d49a8091010350d800000000004523020280064000000000000044a20205001840c8000000000021012582100640c00000630b2208905002880a60b80000000310a001c41231105000000000000064552a18111040a8000000054044014011810250a0000000000032ed010230054098000000030213802202100e5090000000022b18009508900e5088000000000028e1c41030384080000000000018243242c00e4078000000000028114484220440704000298a8c44925102220e6068000000000028a2800c000a4060000000010306202800a002d0580000000224108060021004505000000003022a806200a0055048000000022b14310700a005500000000002801800700280235038000032e248a28a284808046030000000000045242918000540280000000000452108029021402000000000a821511890801550180000000229a220620050025010000000000014894010300e40080000000280180070028023500000000000002021848500404
private theorem p209 : valid t209 rL208 mR206 := by decide +kernel
def t210 := load 113 0x380000000030213802202100e5378600000000043518002300e4370f800000000438aa82028544369a00044611a0520330220216362380000000014122923401543580452a89a808620508420237352f00000043932a022509207534800000000001c0109089006434004522800890880810c0080733b10000002a81a80a843810353300000000000129101028001c3280000181062042023021006632000000003020500230220215003180000050910710107000e500000000000006689c0101006430800000004aa1c12142a500e53000000000000129101028001c2f800001810620420230210066240000000063038005002b00652e8000000000028910308802842e2680000045490210104201452d804522800890880810c008072d2b00000007040e21521000e52c8000000000018490210003042c0000000048a14010100900852b8000018106202302202100a62400000000000659b8006200a42a80000000458a0210306200e52a2880042b4292b1271289080e2980000000101028001801000d290000000000062b3020300014240000000011a10e10207000e528000003891801002c52c8a89627800006c51d10d18a50a90a162700000000101028001801000d240000000000062b3020300014260000019518c42493084210e6258000000040e21120a9c000e52500000000000535b0202300642480000000629180090826006524000000004c510104002800c500000000002801800700280235230000000048d454c469020a8d228000000000018243242c00e4220000000000028e1c41030384219e000446c05930926280085e210000018106202302202100a62080000000000130902030000c200000000000038034604480a41f800000003021c010210100a51f000000000001c012610500a41e800000002801800700280235000000000000024490106002841d80000000458a0210306200e51d0000000011a10e10207000e51c8000049743829899511a00c61c00000000400182102030002d1b800000002219030aa83301751b0000000030205002302202151a800000000002021848500404000000000048d40110302a0155198000000018114e10310100e519000000000001412292340154189500042b409a5124a180089e1800000000000535b02023006417800000000000a8484d091034170000043542c184930a0202e61680000000000129101028001c1600000000280180070028023500158000000004649c00aa0064000000000020211a11007000e51480000000458a0210306200e51400000000000202184850040413800000004549021010420145130022914004484404086004071280000000400182102030002d12000000003020500230220215118000000028018007002802351100000000000295280118023410800000002021181021010625100000000048d40110302a0155000000000000048099890108840f0000000047017007023810350e8000044611a05203302202160e000000005c6cd0cc6140184d0d8a00000000049110302200e40d00000000000644d0102802340c80000285a06928925440046e0c000000004c62a09181c880e50b8b0000000004261800a000640000000000000129101028001c0a80000000151c20496065058d000000000048a14010100900850980000000470a8ca02152870d09000000000001c014e10100e40880000000000452240101028408000000003c003208e3026005078000000025620210303100e5070000000000046111890107040680433185981062031022042f00004321800848840808a00807058000018106202302202100a6050000000019815812711802350480000285a06928925440046e040000000022b18009508900e5038000000000014894010300e403002291400448440408600407028000000000038034604480a402000000001c018010706000e50181000000000130902030000c00000000003021c010210100a500800000006291800908260065000000000050910710107000e5
private theorem p210 : valid t210 rR208 mR208 := by decide +kernel
def t208 := Tree.branch s208 t209 t210
private theorem p208 : valid t208 rR206 mR206 := splice (by decide +kernel) p209 p210
def t206 := Tree.branch s206 t207 t208
private theorem p206 : valid t206 rR186 mR186 := splice (by decide +kernel) p207 p208
def t186 := Tree.branch s186 t187 t206
private theorem p186 : valid t186 rL185 mR183 := splice (by decide +kernel) p187 p206
def s211 : List Nat := [66, 68, 70, 196, 266, 1280]
def w211 := cup quick s211
def rL211 := rR185 &&& wide w211
def rR211 := rR185 ^^^ rL211
def mR211 := mR185 &&& w211
def t212 := load 0 0x0
private theorem p212 : valid t212 rL211 mR185 := by decide +kernel
def s213 : List Nat := [80, 112, 132, 672, 224, 256]
def w213 := cup quick s213
def rL213 := rR211 &&& wide w213
def rR213 := rR211 ^^^ rL213
def mR213 := mR211 &&& w213
def t214 := load 0 0x0
private theorem p214 : valid t214 rL213 mR211 := by decide +kernel
def s215 : List Nat := [70, 228, 2576, 1298]
def w215 := cup quick s215
def rL215 := rR213 &&& wide w215
def rR215 := rR213 ^^^ rL215
def mR215 := mR213 &&& w215
def s216 : List Nat := [66, 70, 98, 132, 196, 768]
def w216 := cup quick s216
def rL216 := rL215 &&& wide w216
def rR216 := rL215 ^^^ rL216
def mR216 := mR213 &&& w216
def t217 := load 0 0x0
private theorem p217 : valid t217 rL216 mR213 := by decide +kernel
def s218 : List Nat := [896, 136, 264, 84, 272, 280]
def w218 := cup quick s218
def rL218 := rR216 &&& wide w218
def rR218 := rR216 ^^^ rL218
def mR218 := mR216 &&& w218
def t219 := load 0 0x0
private theorem p219 : valid t219 rL218 mR216 := by decide +kernel
def s220 : List Nat := [132, 681, 1568, 3152, 3336]
def w220 := cup quick s220
def rL220 := rR218 &&& wide w220
def rR220 := rR218 ^^^ rL220
def mR220 := mR218 &&& w220
def t221 := load 0 0x0
private theorem p221 : valid t221 rL220 mR218 := by decide +kernel
def s222 : List Nat := [14, 112, 640, 787]
def w222 := cup quick s222
def rL222 := rR220 &&& wide w222
def rR222 := rR220 ^^^ rL222
def mR222 := mR220 &&& w222
def t223 := load 40 0x138000000063238004682b00651300000181062042023021006612800000000004323100c4842c120000001008c18800a0c40446118b80000003842ce222231035110000000048c84244cd2840cd10800000003903303101580235100e000233212c8a491140052e0f8000000062918009082600650f0000000000042b1c49c00074000e8000004b117010306a00650000000000000470b101c000640d80000000548418a54084880d0d0000000000014494002900540c8000000062918009082600650c000000000003121c00520064000000000020211810210106250b000000000005423461c0018c0a87000000000628a1287050140a00000233212c8a491140052e0980000000000529229180006409000000000003901c0129007408800000003101801400918275080000044048a4911c4180844e078000000028002302202100e500000000005014700a101100650680000593684650d31622300606000000000003121c005200640580000000140050038030007505000000000003885889c0007404800000002a028022003802250400000000180014010006000d0382800000000672180005001403000000000006089c00aa00a40000000000450444970184881502000000000005444b23800054018000000028005204a00a003501000000003021c40620060055008000000030203000a0070055000000000000028014480a0064
private theorem p223 : valid t223 rL222 mR220 := by decide +kernel
def t224 := load 125 0x3e1c800000000285c72460011c3db080000021011008c04400753d00000000000140c3202111043cb9000151942a2492508810ae3c0000018106204202200700563b8000000038454854003300553b000000003802882801c000553a800000002a028022003802253a00000000000144940029005439800000003102101c0110005500004321800848840808a008073880000000111c87405880840d3800000000288224210181827537b400049ac2328718a913001e370000000006242322312311853680000000429a42981807001d3600000441a89a87089853002e358000000031004202702202153500000000000210189944822400348000000004712100620074000000000000047091006200ac3380000000485850445d21405d330000000053290205080e0015328000000000044e28002300e4320000000000062b302030001431800000002241080600210045310000000011a10e10207000e500000000002421841100898205300000018106204202200700562f8000000000002702234931042f002391549500a803102808c72ea800000006242322312311852e2b00000027010219918d08d52d8000000000014494002900542d0000000063238004682b00652c8000000000047212110202842c0000000024e150028088011d2b80000000235181103101006512000000004a82712b00c08c052a800000002cf2021c417080a52a00000000000140c3202111042980000000000240c091908304290000000012e230044084011d2880000000000144940005000c00000000002822800c008900a52780000000000015385091b8042720800000000529229180006426a40002a4a249a512e126050626000000005423022232020545258000000018814a80e00600552500000000200140005001800d24800000003021c4062006005500000000000003a91c00250064238000000047080a468d44460d230000000000038035980a001c228000000000055116a1400064220000000e18800a00700600562180000000140008005001800d21000000003021c406200600550a00000000000688b02050007420000001c91492c8a4e24a03061f8000000062230214290203851f0000000000014494002900541e8000000000062b30203000141e0000000040032620a05000151d800000003022a806200a00551d0000000042611004600e0075000000000000022894000e00741c0000010808c08802a0c408461b91800000407102229085831d1b0000000035002243942d40d51a8000000000028c9c010802341a0000000018190228c09188ad198000000000028114484220441915800181062042023021006618800000002c0923023021118518000000000003901c012900741780000000108044821001800d170000000063038005002b00650016800000464acb2020c000a516000000003102101c010800650000000000288224210181827515000000006215011819010385148000000023190103100e0075140000000000040732c940095413800000000006241c01990074130000000018510b10202100e5128000000031008e03883000e512000000000002a89080a1011c0000000000444a8817004488151109800000128a6b224831840d108000018106202302202100a6100000000000018998014800a40f80000000000091880e4960440f0c800287281c4924a030211e0e800000000002521c01ac80740e0000000000028020a12580a40d80000000000148908021001c0d0000000013810304200f001500000000001b11101080a000a50c000000000006e928588450140b8000000000024998001000640b0000022497497014485100a60a800000000004c8c64aa000640a0000000024402140a4071125000000000028002302202100e50900000000000446aa92a000ac088000000026b22692a821080d08000000000001472040c0842c078000000000028940802302140700000000000249aa482240840680000285a849c89a89448426060380000062150118190103850580000000000529229180006405000000000002051491318214048000000000062b302030001404000000003102101c01010065000000000000024510802100840300000441a89a87089853002e02800000004072599130220135020000000029423424aa14042d01800000002241080600210045010000042c10306202202101860080000000310042027022021500000000000002a89080a1011c
private theorem p224 : valid t224 rR222 mR222 := by decide +kernel
def t222 := Tree.branch s222 t223 t224
private theorem p222 : valid t222 rR220 mR220 := splice (by decide +kernel) p223 p224
def t220 := Tree.branch s220 t221 t222
private theorem p220 : valid t220 rR218 mR218 := splice (by decide +kernel) p221 p222
def t218 := Tree.branch s218 t219 t220
private theorem p218 : valid t218 rR216 mR216 := splice (by decide +kernel) p219 p220
def t216 := Tree.branch s216 t217 t218
private theorem p216 : valid t216 rL215 mR213 := splice (by decide +kernel) p217 p218
def s225 : List Nat := [896, 136, 264, 84, 272, 280]
def w225 := cup quick s225
def rL225 := rR215 &&& wide w225
def rR225 := rR215 ^^^ rL225
def mR225 := mR215 &&& w225
def t226 := load 0 0x0
private theorem p226 : valid t226 rL225 mR215 := by decide +kernel
def s227 : List Nat := [12, 66, 70, 132, 196, 770]
def w227 := cup quick s227
def rL227 := rR225 &&& wide w227
def rR227 := rR225 ^^^ rL227
def mR227 := mR225 &&& w227
def t228 := load 131 0x410d800000000432110042842440a5800000000285c72460011c4000452a89a8086205084202373f8045628d28407004605003873f36800287281c4924a030211e3e8000018106202302202100a63e0000000000038023304680a43d80000000000091880e4960443d0000000000050845211002143c804522800890880810c008073c0000000014005003803000753bba000000498a8405003000753b0000000043a12110102902853a8000000028018010106203850000000000460062418a0a207539b8000000258c4408802800753900000000000192140005001438800000003022a806200a0055000000000028002302202100e5378000000003a03910800a0075370000000013810304200f0015038000064748a44a44212800163600000000000291a100620234358000000042428121198b0425350000000021011008c044007534ae80000034203042b429c09d3400000000542302223202054533800000003020500230220215330000000000045228ca10042432b1000000202062022005001d32000000000003901c012900743180000000140040029005001d00000000003022101c01100055308000000000018715a1400074300000000053342910205080152f8000000022410806002100452f0000000020211a11007000e5000000000042aa32a2b15a00e52e2a00049ac2328718a913001e2d8000000028822421018182752d00000441a89a87089853002e2c8000000050840811811002152c0000042c10306202202101862b8000000031004202702202152b0000000000043021014a8224002a800000000471210062007400000000000002d0a10103062429800000000004861010400284290000000000052a2100320214288000000000021018994482242800000181062042022007005627800000002a02802200380225270000000021008905204200352680000000380062042022005526000000003102101c0110005500000000001100a00800320225251380018106202302202100a6249a80000000042b1c49c00074240000000000038023304680a4239f00010808c08802a0c40846230000000000028a28012880a4228000000000042491003202242200000233212c8a491140052e2180000000000525a8a28000ac210000000038005601200a007520800000001400500380300075200000000045119315483300751f800000003101c011010800a5000000000046044042003802151e8000000018c88511000700551e00000287281c4924a030211e1d800000003903843801c800751d0000000028a4401a508a09151c8000000000014494002900541c0000000038006204202200551b800000000003101d11c000a41b000000004604404200380215000000008c18800a08400700561a000000000001c01449048054198000008c18800a08400700561900000000000130d9144050a4188000000038838411003302351800000000000140c320211104178000000000042491003202241700000000000289c84e200074168000000000033231004a8224160000000000014494002900541580000000000424a8014400a415000000000005481c013200741480000000460440420038021500140000000003101d11c000a400000000000006d2c649c000a41300000151942a2492508810ae128000000000022898cc49811c120000042b4292b1271289080e118000000000042b1c49c0007411000000004882101841540235108000000018c88511000700551000000124904a20245248804e0f8000018106204202200700560f0000000038006204202200550e800000003102101c011000550e000000004604404200380215000000000021011008c04400750d0000042b4292b1271289080e0c8000000000042b1c49c000740c00000000000184c04042840c0b8000010808c08802a0c408460b0000000000042990806202340a800000003903843801c800750a068000006223021429020385098000000023190103100e007509000000000001a5908081004408800000002241080600210045080000000018510b10202100e5078000000031008e03883000e507000000000001c0110101066400000000002882849a814484250600000000429a42981807001d05830002a4a249a512e1260506050000000000054d3100280224048000000013810304200f00150400000000108908029021001d038000018106202302202100a600000000003101c011010800a50280000282c52c4705288b001e0200000000288224210181827501800000000001a5908081004401000000000004712100620074008000042c103062022021018600000000003100420270220215
private theorem p228 : valid t228 rL227 mR225 := by decide +kernel
def t229 := load 92 0x2d8680000063238004682b00652d1f00018a981c24926050111e2c8000000048821018415402352c2343a18c98807002a03005472b8000000000045221002302242b000000001c018014005404252aa5000000000285c72460011c2a004321800848840808a00807298000000044698106202300652900000000000433210110821428a780000049518803005000ad28000000003102101c0101006500000000004331872008908875272680000013542808404400ad0700000000200140005001800d260000000015484610800700652580000000108044821001800d00000000003102101c01080065248000000035002243942d40d524000000000004a51030a10064238000007005004603002811860000000000418a122208450285228000000013542808404400ad220000000028d501128c50044d21800000000002cd180026005421000000000003c987041120242080000000200140005001800d2000000000000186180006002c1f8000000018814a80e0060055000000000028002302202100e51e8000000000052922918000641e000000000006303312a000ac1d8b45628d28407004605003871d1480000046206222312311851c80000000390350310234042d1c00000000258c4408802800751b8000000000018d63202360441b164522800890880810c008071a9880000000031028c9c000541a00000000000452140029005419800000000003121c0052006400190000003102101c010100650000000000202118102101062518000000000004469c01190064178000000000012910802100c4170000000028d118032026022500168000004b117010306a00650000000000000470b101c00064158000000031011a1191188c0d1500000000000144940029005400000000002822800c008900a51400000000000589302050042c13800000000004523020280064130000000000062a31004200e4128000000031018014009182751200000000460440420038021511804522800890880810c00807110e800000000628a1287050141080000000498a840500300075100000000000042618002300e40f800000001281080600210205000f0000003102101c0101006500000000005014700a101100650e0000000e4280880c400600560d80000593684650d3162230060d0000000000045228000700640c8000000038003902502100e5000c0000004a82712b00c08c050b800000003021c4062006005500000000000002cd18002600540a8000000e18800a00700600560a00000580644e40e3160560460980000000382380b801c1018d0900000000000144940005000c0880000000000371280006000c08000000000003121c0052006407800000003903843801c80075070000000028005204a00a003500000000003021c406200600550600000000000285c72460011c058000010808c08802a0c408460500000000000529229180006404800000000000a138502310840400000000070044149248942d038000000063038005002b006503000000000003cb1c414000740280000000000144a202c8810c02000000002882849a81448425018000000012810806002102050081000000621501181901038500800000001c212224e214022500000000000002a89080a1011c
private theorem p229 : valid t229 rR227 mR227 := by decide +kernel
def t227 := Tree.branch s227 t228 t229
private theorem p227 : valid t227 rR225 mR225 := splice (by decide +kernel) p228 p229
def t225 := Tree.branch s225 t226 t227
private theorem p225 : valid t225 rR215 mR215 := splice (by decide +kernel) p226 p227
def t215 := Tree.branch s215 t216 t225
private theorem p215 : valid t215 rR213 mR213 := splice (by decide +kernel) p216 p225
def t213 := Tree.branch s213 t214 t215
private theorem p213 : valid t213 rR211 mR211 := splice (by decide +kernel) p214 p215
def t211 := Tree.branch s211 t212 t213
private theorem p211 : valid t211 rR185 mR185 := splice (by decide +kernel) p212 p213
def t185 := Tree.branch s185 t186 t211
private theorem p185 : valid t185 rR183 mR183 := splice (by decide +kernel) p186 p211
def t183 := Tree.branch s183 t184 t185
private theorem p183 : valid t183 rR181 mR181 := splice (by decide +kernel) p184 p185
def t181 := Tree.branch s181 t182 t183
private theorem p181 : valid t181 rR179 mR179 := splice (by decide +kernel) p182 p183
def t179 := Tree.branch s179 t180 t181
private theorem p179 : valid t179 rR143 mR143 := splice (by decide +kernel) p180 p181
def t143 := Tree.branch s143 t144 t179
private theorem p143 : valid t143 rR1 mR1 := splice (by decide +kernel) p144 p179
def t1 := Tree.branch s1 t2 t143
private theorem p1 : valid t1 rL0 universeWord := splice (by decide +kernel) p2 p143
def s230 : List Nat := [392, 640, 768, 1092, 1280, 1792]
def w230 := cup quick s230
def rL230 := rR0 &&& wide w230
def rR230 := rR0 ^^^ rL230
def mR230 := mR0 &&& w230
def s231 : List Nat := [112, 528, 544, 1036, 1056, 1568]
def w231 := cup quick s231
def rL231 := rL230 &&& wide w231
def rR231 := rL230 ^^^ rL231
def mR231 := mR0 &&& w231
def s232 : List Nat := [12, 66, 70, 132, 196, 770]
def w232 := cup quick s232
def rL232 := rL231 &&& wide w232
def rR232 := rL231 ^^^ rL232
def mR232 := mR0 &&& w232
def t233 := load 0 0x0
private theorem p233 : valid t233 rL232 mR0 := by decide +kernel
def s234 : List Nat := [66, 68, 70, 196, 272, 2114]
def w234 := cup quick s234
def rL234 := rR232 &&& wide w234
def rR234 := rR232 ^^^ rL234
def mR234 := mR232 &&& w234
def t235 := load 0 0x0
private theorem p235 : valid t235 rL234 mR232 := by decide +kernel
def s236 : List Nat := [514, 518, 546, 1028, 1540, 2112]
def w236 := cup quick s236
def rL236 := rR234 &&& wide w236
def rR236 := rR234 ^^^ rL236
def mR236 := mR234 &&& w236
def s237 : List Nat := [516, 518, 1028, 1057, 1540, 1088]
def w237 := cup quick s237
def rL237 := rL236 &&& wide w237
def rR237 := rL236 ^^^ rL237
def mR237 := mR234 &&& w237
def s238 : List Nat := [516, 518, 1028, 1281, 1540, 1032]
def w238 := cup quick s238
def rL238 := rL237 &&& wide w238
def rR238 := rL237 ^^^ rL238
def mR238 := mR234 &&& w238
def t239 := load 102 0x329c800440405302103102101632270002a4a249a512e126050631800000000002101848620054310000016a1a82249448111a16308000000000028014480a0064300000000000058540805102142f8000000016212228228000e52f0000000000021012810602342e8000000022e50102a00700152e00000000000125051050200c2d8000000000026610306200542d2980000048821018415402352cab49090202602200600280272c0000000042124a02100700652b8000000069a6243308230075000000020044214480800100062a8000000000034b30205000842a002489010250210050018017000000040028118481000200062900000000000525a8a28000ac288024890102502100500180172800000400281184810002000627800000005032241c4007002d000000000030208a06a0500075268000049a4924912d1292050626000000000002894404b10054258000000000045221002302242500000000458a0210306200e5248000025924924a4ca4490886240000000000009148a2c8a80423a08000002a418412804202352300000000450183128090805522800000006a2aa2a0a9818075220000000000034b3020500084218000000000044728002300e42100000687251291281130002600000000003021c4062006005520000000004d2c49a5184202151f80000000000291a1006202341f00000000452a8a90109108ad1e8000000030208a06a05000751e0000000048128990308a852d1d80000000442a89a8280700351d00000000452c41a8189100550880000000480c48a81a4a00651c0000000038a33162030a604d1b880000003a0546528600d0051b0f00000020210710210107051a800000003020a908e03882851a000000000005401250390054198000000000006264602760441900000000000588851540106418800000006002020510500015180000000038010508e08600551780000000106102032030002d1700000000000698b10044821416800000003423021231010385160000000039110a0c401880a51580000000000125051050200c150000000037cd2a621608d00514910000005c1590e28605400d1412a489010250210050018017138000000030202802300a00650013000000429a42981807001d000000000000031022a9030284120000000000068a90610202841180000000101028001801000d000000000000050843190303041080000593684650d3162230061000000000501a32942807002d0f800000000003b23800060054000000000000053310302800640e80441c09b02292a80a10a0270e00000000000630c098a830240d800000003020a908e03882850d00000458c48a8aa89a4a00660c80000000620e00a82a4285450c0000000063238004682b00650b80000000442a89a8280700350b00000593684650d3162230060a8000000000062b30203000140a00000000000592101070001409800000002020510500030015090000000000024a202070001408800000000005a538002b00a400000000000004d290206200a40780222a06d0114b14210a101707000000000005f242b0283024068000000000024b5010860844060000000000013310207000e405800000000003b2380006005405000000000006920702471034048000000000030224a050028c0400000000000187351042b1040380000000193427040c10c07503000000000004d3202050003402800000000002489020300264020000054534a0500220060046018000040320711b10302300760100000000458a0210306200e5008000000050910710107000e50000000000000191d4034a50a4
private theorem p239 : valid t239 rL238 mR234 := by decide +kernel
def t240 := load 62 0x1e8800000000032a4d08189c041e0000000000006254602311041d958000001d01c81271c000751d000000000003021ca20285041c80000000411a0a9c011880651c1900000034230212310103851b800000003880064c546546151b0000000038006205483900551a8000000021004a04200300151a000000000003802b102e00a4198000000000052a21003202140000000000108021001801000d188000022e234144928c01035618000000000006044890c4842c178000000030213802202100e517000000003100420270220215168000000000024a110100022416000006c8c914894881050406000000000011002300e00a0055150d80000047080a468d44460d14800000000005014651030284140000000000000e62a02762041380000000000599110021001413108000000004684a8e2000741280000000000249d0103083041200000000442a89a828070035118000000020211810210106251100000000108021001801000d0000000000110090826022002d1000000000000624b8011300640f800000002b02a424aaa000ad0f0000000062230214290203850e80000000108021001801000d0e00000000110090826022002d00000000003021c406200600550d0000022e234144928c0103560c8000000000044a9281100a140c000000000003022c61070c440b8000000000024a11010002240b000000000001ca15410305040a800000000000a1331091b1040a00000000252908105021001d09800000004051a48220070055090000000028002302202100e50008800000442a89a828070035000000000040590f091871823507800000004d634a28025124a507000000000004523100a90234068000000000029206250911840600000000000248c60051008c05800000000004d62021c10704050000000000004a840e92604404800002d0a70449289006262604000000004a528000a005000d038280000000015318c1030c440300000000108021001801000d0080000000202051050003001502000000001d01c81271c000750180000000108021001801000d0100000000202051050003001500800000003022a806200a0055000000000028002302202100e5
private theorem p240 : valid t240 rR238 mR238 := by decide +kernel
def t238 := Tree.branch s238 t239 t240
private theorem p238 : valid t238 rL237 mR234 := splice (by decide +kernel) p239 p240
def t241 := load 106 0x348c800000000529140015011c3400000000000125051050200c339780000000026610306200543324800000000125148910042c32ad00000000048638003880ac32000000000004809921a508443180000000000458b8016200e43100000000380062054839005530800000000001921400050014300000000000069891002100a42fae80000000021012810602342f0000000021004a04200300151000000000110090826022002d2e00000000000245228102084c2d8000000021004a0420030015100000000011002300e00a00552c800000000001c014e10100e42c00000000174e48a20245248d2b8000000000024891091002142b0000000000024a20205205042a80000000202062022005001d2a000000003021021010500235298000000000012511808102242900000000140008005001800d2880000000112110910022002d2826800000442a89a82807003527800000003022a806200a005500270000000003cb38002e0074000000000000004a842324b104260000000022b222942848810d102580000000062b30203000142500000000602c0712311b0235000000000031002200e00a0055241d00043542c184930a0202e6238000000000021013090802342300000000000124c404810154228000000059130204502800a522000000002a628000a005000d218000000018114e10310100e5211f80000000044712510102842080000000226d88454484011d20000000000002274844080c0c0000000000424a2e18408200651f0000000023742714319180751e8000000000040812690102241e0049090202602200600280271d80000000108021001801000d000000000000021016484882141c800000000002295080c4881c1c0000000000038a038330b0241b8000000000054012503900541b0000000000024a20207000141a8000000000014012500500641a0000038030214008d054822619800000000002691020500384190000000000024a20205205041880000000108021001801000d1800000000106102032030002d100000000000038024483a005417000000000004323100c4842c168000000000049110302200e4160f800000000648c8d452204415800000000002489450501034150000000031008e03883000e5148000000000049114010900541400000000458a0210306200e513800000005014700a10110065131200000054852850819802351280000366248a44a44090900600000000002020510500030015118000000043932a0225092075110000000020205105000300151080000000000452202038002c10000000004a520605000e0065000000000014005003803000750f0000000031011a1191188c0d0e8000043542c184930a0202e60e0000000000029528011802340d8000000063214004882500550d00000000000589302050042c070000000000019211010602240c0000000000012658a44051140b80000000000490b0205004440b00000000000486430101044c0a8680000031011a1191188c0d0a000000000003902a024480ac098000000000024a1100908224090000000030208a06a050007508800000002a224212e118042508000000000003b2280005000c078000000020205105000300150700000000000192140005001400000000002802205081101035060000000000052548cc321084058000000000026910890202840500000000000244409186022404800000005014700a10110065040000000000068e2101400074038000000000044921004200140302000000292d281541300075028000000013810304200f0015000000000030202802300a006501800000000002c984229458840100000000442a89a828070035008000000030202802300a0065000000000028002302202100e5
private theorem p241 : valid t241 rR237 mR237 := by decide +kernel
def t237 := Tree.branch s237 t238 t241
private theorem p237 : valid t237 rL236 mR234 := splice (by decide +kernel) p238 p241
def s242 : List Nat := [21, 28, 768, 1636]
def w242 := cup quick s242
def rL242 := rR236 &&& wide w242
def rR242 := rR236 ^^^ rL242
def mR242 := mR236 &&& w242
def t243 := load 44 0x158000000000051148a20a180415000000000002409589020504148b80000000022e5404a101541400000000000198b4a054302413800000000001262560541024130000000000048a140048805412900000000002665084150a14120000000000049144a404042c11800000000002511100220004110000000030204203802202151080000000202051050003001500000000004202200c4050042d0f80000000000692214048840c0f00000000382380b801c1018d0e8000000000045228ca1004240e0000000020211810210106250d80000000180014010006000d0d00000000000452202038002c0c800000003800620420220055000c00000042b2828c702a807500000000000006d294005000740b0000000000029244034a00640a8000000000043028212900540a00000000000648c8408850140983800000000326254a291104090000000000048a40928000a408800000004c8b50810d48238508000000000004d0a442100624078600000013810304200f00150700000000501a32942807002d068000054534a050022006004600000000003021c40620060055058000054534a050022006004605000000003022a806200a00550480000000000249a021800074040000000028002302202100e50000000000281c52c4180700350300000000000491139118081402800000000004a531020e0624020000000000040028012500a401800000002a22a0a552a0015501000004841492290200100066008000000030203000a007005500000000004404203101081035
private theorem p243 : valid t243 rL242 mR236 := by decide +kernel
def s244 : List Nat := [2049, 272, 276, 588]
def w244 := cup quick s244
def rL244 := rR242 &&& wide w244
def rR244 := rR242 ^^^ rL244
def mR244 := mR242 &&& w244
def t245 := load 18 0x880000000000491302030028408000000004c8b50810d482385078000000000044e28002300e4070000000059130204502800a5068380000000049113911808140600000000000480998901088405800000000006689c010100640500000000302102101050023504800000004401400a803002350400000000101028001801000d000000000020205105000300150300000000000490886220108c0280000000000480a362100214020000000000066d06240a110401800000000004b2103028003401000000000006922541100234008000000021004a04200300150000000000081e842b02982385
private theorem p245 : valid t245 rL244 mR242 := by decide +kernel
def s246 : List Nat := [12, 322, 518, 2378]
def w246 := cup quick s246
def rL246 := rR244 &&& wide w246
def rR246 := rR244 ^^^ rL246
def mR246 := mR244 &&& w246
def t247 := load 36 0x118000000000024a202101070411000000000002661030620054108000000000050844c8520234100000000026224218218000e50f8000000000024a10302101540f05000298a8c44925102220e60e888000003020a908e03882850e0000000000014962001080a40d8000031020611002800e00a60d0a8005a5490c84c8404890060c8c0000003903303101580235000000000020205105000300150b8000000020205105000300150b0000000000038024483a0054000000000018008803802800750a000005b1425990984930a0260980000000101028001801000d090000000000022f180007005400000000000001b5910103028408000000000003460a809550140780000000000144940005000c07000000000006c8b80110806406800000000002489109100214060000000020205105000300150580000000380110070050005500000000004202200c4050042d04800000003123101191188c0d0400000000000298a80005001c03800000006291800908260065030000000030208a06a050007502800000000003101230320214020024890102502100500180170180000000202051050003001501000000000002801cc88600740000800000280180070028023500000000004404203101081035
private theorem p247 : valid t247 rL246 mR244 := by decide +kernel
def t248 := load 107 0x350900000000043518002300e4349f80000000028012600a0054342b80022e234144928c01035633af000000000248a2521002343300000000000281210144007432800000000003acb02086050432308000000002c8c844080a143180000000112106102030014531002489010250210050018017001680040320711b103023007630000001c91492c8a4e24a03062f8000000024402140a4071125000000000038838411003302352e80000000000091881524d0842e0000000031011a1191188c0d2d8000000000024894505010342d000000000005d118000500142c8000000010890802100180052c000000001800200060028025000000000044042031010810352b0000000000044e35090202842a8000000030213802202100e52a00000000000256122101030429a2800000000270a1012504242900000000000470a80112005428a58000004c8b50810d482385280000000059130204502800a52780000000108908021001800527000000004353020310070025268000000000054898002880a40026000000000499a801400074000000000000053590802b0234250000000000059330208905042480000298a90c51c52c91005624000000001101060a0022000d238000000036e111021007002523000000000005669400300074000000000000054898002880a42200000000000091881524d08421800000000004383649010aa4210000000000049082882810242080000000202051050003001520000000001800320060028025000000000028018007002802351f0000000000049234210103841e8000000038006205483900551e14000000000130c52a0208cc1d9900000000059911002100141d000000000004a538011200541c80000000110090826022002d1c0000000000024a20205205041b9a8000000004b210302800341b00000000101028001801000d0000000000501a32942807002d1a00000000000692945140007419800000001089080210018005000000000000016594003800741880000000000291a100620234181600000000018715a14000741780000000296455008c884545170000000021013188a08904251680000000180014010006000d00000000005032241c4007002d1580000000452c41a81891005515000000000004469c01190064148000000049b226a1005000350d0000000029294812110802851380000195191431c33490808e130f0000004382381270381035128000000044a19a14683a018d1211000000485a102859a1085d1180000000180014010006000d000000000036e11102100700251080000000310042027022021510000000000004b112811006240f800000002020510500030015000000000018002000600280250e800000004871931921a502150e0c8000002b02a424aaa000ad0d8000000021004a04200300150d0000000042318598300600a50000000000180014010006000d0c0000000000059911002100140b8000000000024a20207000140b000000000004a538011200540a8000000020205105000300150a00000000180110900006002d09800000000004b2103028003400000000000001b59101030284088000000000025154008e00740800000298a8c44925102220e6078000000000042618002300e407000000000002cd202101038406800000000005854080510214060000000021004a0420030015058000000030208a06a05000750500000000458a0210306200e504840000002b02a424aaa000ad0000000000108908021001800503800000003801c00488250055030180000000028a9c010e0074028024890102502100500180170002000611aa2942907027007600000000001800880380280075010000000042318598300a802d00800000000001c014e10100e400002489010250210050018017
private theorem p248 : valid t248 rR246 mR246 := by decide +kernel
def t246 := Tree.branch s246 t247 t248
private theorem p246 : valid t246 rR244 mR244 := splice (by decide +kernel) p247 p248
def t244 := Tree.branch s244 t245 t246
private theorem p244 : valid t244 rR242 mR242 := splice (by decide +kernel) p245 p246
def t242 := Tree.branch s242 t243 t244
private theorem p242 : valid t242 rR236 mR236 := splice (by decide +kernel) p243 p244
def t236 := Tree.branch s236 t237 t242
private theorem p236 : valid t236 rR234 mR234 := splice (by decide +kernel) p237 p242
def t234 := Tree.branch s234 t235 t236
private theorem p234 : valid t234 rR232 mR232 := splice (by decide +kernel) p235 p236
def t232 := Tree.branch s232 t233 t234
private theorem p232 : valid t232 rL231 mR0 := splice (by decide +kernel) p233 p234
def s249 : List Nat := [136, 168, 273, 264, 392, 1280]
def w249 := cup quick s249
def rL249 := rR231 &&& wide w249
def rR249 := rR231 ^^^ rL249
def mR249 := mR231 &&& w249
def s250 : List Nat := [560, 80, 96, 140, 160, 224]
def w250 := cup quick s250
def rL250 := rL249 &&& wide w250
def rR250 := rL249 ^^^ rL250
def mR250 := mR231 &&& w250
def t251 := load 0 0x0
private theorem p251 : valid t251 rL250 mR231 := by decide +kernel
def s252 : List Nat := [10, 14, 20, 28, 96, 1036]
def w252 := cup quick s252
def rL252 := rR250 &&& wide w252
def rR252 := rR250 ^^^ rL252
def mR252 := mR250 &&& w252
def t253 := load 0 0x0
private theorem p253 : valid t253 rL252 mR250 := by decide +kernel
def s254 : List Nat := [264, 392, 84, 272, 280, 528]
def w254 := cup quick s254
def rL254 := rR252 &&& wide w254
def rR254 := rR252 ^^^ rL254
def mR254 := mR252 &&& w254
def t255 := load 0 0x0
private theorem p255 : valid t255 rL254 mR252 := by decide +kernel
def s256 : List Nat := [1032, 1064, 516, 672, 1568, 2048]
def w256 := cup quick s256
def rL256 := rR254 &&& wide w256
def rR256 := rR254 ^^^ rL256
def mR256 := mR254 &&& w256
def s257 : List Nat := [2056, 2072, 514, 784, 2576, 1024]
def w257 := cup quick s257
def rL257 := rL256 &&& wide w257
def rR257 := rL256 ^^^ rL257
def mR257 := mR254 &&& w257
def s258 : List Nat := [1029, 1056, 3080, 640, 768]
def w258 := cup quick s258
def rL258 := rL257 &&& wide w258
def rR258 := rL257 ^^^ rL258
def mR258 := mR254 &&& w258
def s259 : List Nat := [3136, 1032, 2056, 532, 2064, 2072]
def w259 := cup quick s259
def rL259 := rL258 &&& wide w259
def rR259 := rL258 ^^^ rL259
def mR259 := mR254 &&& w259
def s260 : List Nat := [28, 544, 561, 2076, 224]
def w260 := cup quick s260
def rL260 := rL259 &&& wide w260
def rR260 := rL259 ^^^ rL260
def mR260 := mR254 &&& w260
def t261 := load 56 0x1b8ec4c40d31029628420621071b0045628d28407004605003871a8000044744529528d251010e1a0000000007040e21521000e51980495251a4e21085080a006719000000002d7495296044251518800000006574954562042515180000000069628d24e2101085178000000031008e05505000e5170024e48ac954088888110057168000000044749511008d08a5160048a2100510500110180107158000000045428d2940188185150000000048828d11809505651480000000296455008c884545140000000025121005080e0055138000045629624e00f011010e13000004a829628d08a88a0386128000048545640d3102101106120000000044711105000e0075118000000028d2862060500075110000000048610a2100300145108000000024e150028088011d100000000021011008c04400750f8000000025608c00a44400750f0000000045700418800a80a5000000045644524e07005003860e00234214d0815915011110870d802391549500a803102808c70d0025892a93510a02a00501170c80000000339a58a39110128d0c0000000035915493510840450b80000000179a58959030128d0b00000231a3095895492880a60a8000020602800e00a00700660a0000000017100e42800700550980000000239158c04045058d090000000023815495800e00c50880000000244154c0c0588395080000021013103100e00600560780000000258c440880280075070000000033108c6044440055068024510802882800880c0087060000000033115410840800a505800002c415915484704508c6050000042891102800e0070066048000042890805080e0070066040000000024520603802800a503800000005080550388280155030000000013542808404400ad02800000000a82151189080155020000000021011008c044007501800000002398104440070055010000023915913501580880a600800002392309350a802808c60000000250a39214d081084086
private theorem p261 : valid t261 rL260 mR254 := by decide +kernel
def t262 := load 107 0x350000000031008e03883000e5349cc2c40cb1019a18810a1107340000020602800e00a0070066338000000048a0460302100185330000000019a438805484438532a7000000239158c04045058d32000000002152181180d883a531800001984842988c60990446310000015a6ba08a047006005630800000002514051080880185300000000000025540518e03042f8000000048602a05011001452f0000000023923415404500652e8000000011549aa14844014d2e0000000011a11902800a00752d8048aa51a1080e08880a00772d0000000023ac3895818e018d2c80000000158458ac604505052c0000000021000e08a88400552b8000000021011008c04400752b0000000020423a02e098858d2a8000000e4280880c400600562a0048a21005105001101801072980000000439a38998155018d290000063919909983505501562880000488c3a40cb101102106280000013923407402c05085062780000000458a1003a03908a5000000031415891510c230210626800000001bac9899a028130d260000043a19a12e00e8108116258000000053ac98c3a108130d25004861100308300108140107248000000043818c9980150145240000000052a18c1102100115238000000059a18c92e1102045230000042ac2899898c9308116228043a18c98807002a0300547220000000048418ca1409883a521800000004051ae0300288075210000000013091003100e008d20800004c419a18c88708605462000000488c3a40cb1011021061f8049893192e11103100600a71f0000000018a92e20403a030d1e8000000012e230044084011d1e0000000021011008c04400751d8000000049aa3080a44400651d0000000043a8082840070065000000043a42892e07003005461c00000000128a10c0404400c51b80000000000138a10c5508841b0000020602800e00a00700661a8d800318235218a0c15011061a000000002344351aa0288305198000000028c45644c00a008d190044c40d3102962842062107188000000048a04603021001851800000554a94895858838818e178000000045629510808a0955170000000048610a210030014516800000000004861549100314160000000045644c28c08a008d15800002365d608602a80a008e15000000003101d61110950305148000048545640d31021011061400000000615494958039010d1380000000296238408088018d1300000000230c8815403080a5128000000025511009508800a5120000025495807804c031030611800000001548461080070065110000000021000e08a8840055108000000021011008c0440075100048713191100e08500600af0f8000000025608c00a44400750f000000001aa01523000700650e800000006b4256154118018d0e000002944881950aa0948286000000000043511005605488650d0000000046da8c998870810d0c8000000042c22e17103082850c0000000060e24c99803a008d0b8000044c25014e07104c83060b0000051842e418c1418810860a8000000025511009508800a50a0000000000048ca8d03121040980000000251405108088018509000000001308888444040145088000000045428d2940188185080000031018d14e93010a1086078000000044d438210050018d0700000000428a5018c02881150680000000418a4f11a03001a5060024712a90a015046005011f058000000033108c6044440055050000000048e10804e0500115048000000000024518c90802a4040000000024e150028088011d0380000000230c04028098811d03000000002510850284080185028000000021011008c0440075020000042d3cd045031811010e018000000066c48d18c118018d010000048c9980b809402a0286008000000022e10808d08c8455000000031028ca7121191a1086
private theorem p262 : valid t262 rR260 mR260 := by decide +kernel
def t260 := Tree.branch s260 t261 t262
private theorem p260 : valid t260 rL259 mR254 := splice (by decide +kernel) p261 p262
def t263 := load 35 0x11000000005508460a16200225108000011102100e00a007006610000000002100c0889852842d0f8000000038a33162030a604d0f0000000000035231004202ac0e8000000038507062042802150e0000000000038540c052880c0d86000593684650d3162230060d0000000038011007005000550c80000000000550a1402b04240c0000000000034621008a02240b8900000007040e11891000e50b0000000021004a04200300150a80000000110090826022002d0a000000003800620420220055098000000030213802202100e506800000003020420300230215088000000007040e21521000e5080000000045428d294018818507800000000002511100220004070000000021004a04200300150680000000380062042022005500800000003883841100330235058000000013882250a508a0750500000630b2208905002880a604800000000002451080210084040000000000052a210032021403800000003883841100330235030000000000035091008604240280000000511118910108062502000000000002511100220004018000000000062b302030001401000000003800620420220055008000000030213802202100e500000000621500420230220216
private theorem p263 : valid t263 rR259 mR259 := by decide +kernel
def t259 := Tree.branch s259 t260 t263
private theorem p259 : valid t259 rL258 mR254 := splice (by decide +kernel) p260 p263
def t264 := load 60 0x1d800001800a808808503802861d0048aa51a1080e08880a00771c8000000000044a97090307041c0880000000048a1c012200a41b80000000000451a0207000e41b0d80000000014012500500641a800000000001c018490480641a11800000000430282129005419800001b117042498480a162619000000000001c89c0113005418800000000004241849830074181400000031008e03883000e5179600020203100e00600500361700000000000251110022000416800000000006aa2101c00054000000000030213802202100e5158000000048a2521030c20525150000000013191104200200151480000000180020006002802500000000006204202202142025138000000022b14310700a0055130000000000048a3800550074128000000013810304200f0015120000000000038035980a001c000000000018002000600280251100000447441a8924a110051e108000000000048a1400450054100000000022b14310700a00550f800000003102101c011000550f00000000000451224a0203840e8000025924924a4ca44908860e0000000050805503882801550000000000000135220254018c0d00000000289c49c49498810d0c8000000000049104504420240c0000000000020213088a05040b800000003102101c011000550b0000000022b14310700a00550a8000000000018715a14000740a0000000000048a140045005409800000000002499800100064090000000000029498010300e4000000000031008e05505000e50800000000468464491c60011d0780000447441a8924a110051e0700000000000045292028103406800000000001471400380074060300049ac2328718a913001e05800000006604091a8a020aa505000000000004492100420014048000000022b14310700a0055040000000063038005002b0065038000000000023b18000e00a4000000000000029998004200e402800000000004b3202062006402000000004d24471930210055018000000030213802202100e5010000000020208a0510500035008000054534a0500220060046000000000000023b18000e00a4
private theorem p264 : valid t264 rR258 mR258 := by decide +kernel
def t258 := Tree.branch s258 t259 t264
private theorem p258 : valid t258 rL257 mR254 := splice (by decide +kernel) p259 p264
def t265 := load 117 0x3a0000020602800e00a007006639a38001800a80880850380286390000000000000e2a620aaa0438800000000003101d09c00064382c800447441a8924a110051e378000000023190103100e007537000000000002274aa4018a8436800000002b02a424aaa000ad36000000004a51c014303800a535af80000000014910102882843531800000508055038828015534b30001b117042498480a1626340000000022b14310700a005533800000002051c01131050055002d00000018004202302100e532800000000006309080420294320000000059aa06107023002d2700000630b2208905002880a6310000000062238004682b0065308000000000049898013800e4300000000000048a21004a0424000000000022b14310700a00552f0000000000049230221204442e800000000004d210910102842e0000000020205105000300152d8000000000062b30203000142d00000000202062022005001d000000000030220214314103852c0000000000020aa0216487042b8048aa51a1080e08880a00772b0000000000019212810102842a800001b117042498480a16262a0000000031008e03883000e529800000002051c0113105005529000000000004909860881034288000000040e21120a9c000e52826800212a069030aa823006e2780000000000245101089085c2700000000180014010006000d000000000018004202302100e52600000000202062022005001d25800000000004249100320224250000000048a11004600e007524800000000006b2a7018000740024000000458a0210306200e5000000000000049898013800e423000001400700500460380306228d800000292c4a805481442d22000000004a54a1423310110521800000000004911010a8030421000000000004a9140105006420998000000005084848a902342000000000000548b0208e02841f80000000491a0083182200651f00000000000644a8288c50141e8000000038838411003302351e0000000000048a21004a04241d9b8000004a148114114001551d0000000032a90103100e00251c80000000110090826022002d1c000000000004a92100620074000000000000034621008a02241b0000000000018213091002241a800000001191151010a801551a0000000032a90103100e0025000000000000042e302038022419000000000005081920210114188000052ac86426422244000e18128000004a14811411400155178000000068602150840a4065170000000044a292011840808d168000000014112810048a000d160000064748a44a44212800161580000000000244940005001c150000011102100e00a0070066148000000031005002100e00651400000000140050038030007513800000004081181101010a851300000168100490848820004600000002642004910250400086120000000050805503882801551180000000000135220254018c11000000001251110210070065108000000047246644710103951000000000292d2815413000750f8000048822494484001000a60f0000000000022099210103040e80000000502480c3240a11050e000000001191151010a80155000000016810049084882000460d0000000023190103100e00750c8000000000022148a14000740c0000024924102822492520160b80000000248a2940c404031d0b0000000050805503882801550a8000000000048a14004500540a000000000001711010a8015409850000001592388062442385090000022497497014485100a6088000000000024883083010140800000000179a58959030128d0780000000234a06028007006507000000001400500380300075068000000023914010c1010555000600000000032ed010230054058000011102100e00a0070066000000000024882921405414450480000000000224a4e08840d4040000000000025d90103800740380000000000149101028828403000000004a14811411400155028000000064418322802a806502000000001400500380300075018000000000020894912e0284010024712a90a015046005011f008048a2100510500110180107000000000044528c130045010d
private theorem p265 : valid t265 rR257 mR257 := by decide +kernel
def t257 := Tree.branch s257 t258 t265
private theorem p257 : valid t257 rL256 mR254 := splice (by decide +kernel) p258 p265
def s266 : List Nat := [14, 28, 140, 516, 2324]
def w266 := cup quick s266
def rL266 := rR256 &&& wide w266
def rR266 := rR256 ^^^ rL266
def mR266 := mR256 &&& w266
def t267 := load 53 0x1a000000005080550388280155198024712a90a015046005011f1900000000404a502621d108851880000000000251102030004418000000000004c51189020384178e8000701500420300230216170000000021095182100e007516800000003880064c54654615160000000000004a842324b1041592800000000411c011a48a84150000000047080a468d44460d14800000000002452b0c018844140000000010102800c008004513800000003883841100330235001300000042c90202302100e5000000000000020215802100e41200000000486430302380180d118000000000031024487202341100000630b2208905002880a6108000000000046991211006241000000000108028821004001d0f8000000018004202302100e50f000000003883841100330235000000000000063090804202940e070000004a8aa11d01c40c0d0d8000000030211310b1070c450d0000000023190103100e00750c800000000002452b0c0188440c0000008c08802a0840441c060b80000000000128901028000c0b000000001b11101080a000a50a890000001c21c11389c0018d0a00000000202051050003001509800000003102101081030305000000000000026910890202840880000000461460c8e46000e508000000002020510500030015078000000000044e35090202840000000000310210108103030506800001800a808808503802860600000287281c4924a030211e058000010a022015011007005605000000000003a587041090240480000124920a04229248820e04000001249240089492291206038000000000024a1020700284030000040028118481000200060280000000000141126102038402000000002334418c703180750180000000301240a2921110850100000331a45225221484000e000080000026224218218000e50000000000420c20418ac0818d
private theorem p267 : valid t267 rL266 mR256 := by decide +kernel
def s268 : List Nat := [96, 112, 140, 160, 224, 640]
def w268 := cup quick s268
def rL268 := rR266 &&& wide w268
def rR268 := rR266 ^^^ rL268
def mR268 := mR266 &&& w268
def t269 := load 92 0x2d928001800a808808503802862d0000000000042225118000742c8048aa51a1080e08880a00772c23000287281c4924a030211e2b800004a02c4ac09d10c50c462b0000000026224218218000e52a8000000000018244940088842a278000000003102448720234298000000059130204502800a5290000000000048a108100021428800000002334418c70318075280000000021004a0420030015000000000010807002700e00652700000000484b8934a31024252680000000000465410a100224260048a2100510500110180107258000054534a0500220060046250000020602800e00a00700662480000000502480c3240a1105240000010a02201501100700562380000000180088038028007500000001b0100248890820004622800000000001924008c4050422000000000150109924321705218000000031008e03883000e521000000000004908288281024209b8000000001261180420214200000000000054898002880a41f8000000000042498610203041f00000000000322184c80a0441e8000000021004a04200300151e00000000108028821004001d1d8000000038011007005000551d0000011102100e00a00700661c8000000018004202302100e51c000000000001aa10207000e4000000000038838411003302351b0000000000025111002200041a8000000000012640a408080c1a0000000049083240c08c1845198000000000012610207000541900000000182130100251000d189600000040aa231c312a80751800000000115404c4108a050517800000000001aa10207000e4170000000026224218218000e5168000010a02201501100700560000000000558161240a16044515800004249ac9a818488a0116150000000011a10e10207000e5148000000000049898013800e414000000001109100860220145138000000024718a980030002d130000010a022015011007005600000001924ba4a84320288056120000008c08802a0840441c061180000000000015465411c6041100000000202102101038007510800000000003101d09c0006410000000000003101d11c000a40f800000000004d210910102840f0a0000003903843801c800750e800000000005462101c502240e0000011102100e00a00700660d8000000062238004682b00650d0b8000003880064c546546150a8c80000000048e20211903840c000000001c21c11389c0018d000000000021005204201801050b000000002a22a0a552a001550a8000000000048611002201040000000630b2208905002880a609800004b34c42d09b11c2060609000000002d1a02062046000d088400000031008e03883000e508068000001c21c11389c0018d07800000002a81a80a84381035070580000019916a1020a904750000000000202051050003001506000000002a22a0a552a00155058000000047017007023810350500000000000130902030000c04800000000004d3202050003400000000003022a806200a005503800000002a22a0a552a0015503000000000002511020300044028000000030208a06a050007502000000000003101711030284018000000048a40808881500650100000000202051050003001500800000001c011a10b105005500000000003102101081030305
private theorem p269 : valid t269 rL268 mR266 := by decide +kernel
def t270 := load 100 0x318e00000000026614001500743114000000000148130902070430a6000447441a8924a110051e300000000023190103100e00752f8000000000048a07010610142f0000000000028121014400742e8000000000048a14004500542e00000000000285c8718000542da900000000024918012200e42d0000000000024998001000642c8000000014005003803000752c0000000021011810810207052b8048a21005105001101801072b2a0000005080550388280155002a80000040c00e4c0a4222350000000000154a2020c200838d298000054534a0500220060046000000000023914010c10105552880000487451c2a9801080306280000000040c00e4c0a422235278000000000023b18000e00a4270000000011a10e10207000e5268000000031008e05505000e5000048a2100510500110180107258000016a1a82249448111a162500000000411a0a9c010700e5248000000000031017110302842400000000011c00a20944808d23800000000002452b0c018844231b000282245224a1208a0046229e800000000486110022010422000000001b191102200e001521a000000031008e03883000e521000000000003801920420064208000000042b2828c702a8075000000000014008102302201551f8000000050805503882801551f0000000000043538026200e40000000000487151940028001d1e000000000001931292a000ac1d8000000031008e03883000e51d00000000000140c3202111041c8000000036711102100e00251c00000000400182102030002d1b800000001400500380300075000000000050140118318203851a97000000461460c8e46000e51a00000000000149102030830419988000000006393100318224190000000040590f09187182350000000000140008005001800d1800000249241108144925041617800000005080550388280155060000000036711102100e0025168000000000064528211002141600000000000249581102038415800000000001449400290054150000000031008e03883000e5148000044c28d29888d05a014606000000004353020310070025138000000000044a97090307041300000000292c4a805481442d1280000000468464491c60011d120000000000048a4892020504118000000000014894010300e411000000000002511020300044108000000000e00a2072051c05100000000031008e05505000e50f8000000000049104504420240f00000000011c011412290055000e80000000048e2021190384000000000000025894013801540d8000000000044712510102840d0000000000042418498300740c80000000292c4a805481442d0c0000000000022894000e00740b800000000001901289010a840b0000000031008e03883000e50a8000000000014894490205040a00000000210118108102070509800000000004c51801060054090580000040c00e4c0a42223508878000002334418c7031807508000000001800320060028025000000048822494484001000a6070000000021005204a04200350680000000302131846005000d0600000000180014010006000d0000000000140050038030007505000004249ac9a818488a01160482800000110090826022002d040000011102100e00a0070066038000000042b2828c702a807503000000000004929180400214000000000000014012e8220154020000000000013211006202340180000000302131846005000d0100000000180014010006000d0080000000140050038030007500000000000003022560420384
private theorem p270 : valid t270 rR268 mR268 := by decide +kernel
def t268 := Tree.branch s268 t269 t270
private theorem p268 : valid t268 rR266 mR266 := splice (by decide +kernel) p269 p270
def t266 := Tree.branch s266 t267 t268
private theorem p266 : valid t266 rR256 mR256 := splice (by decide +kernel) p267 p268
def t256 := Tree.branch s256 t257 t266
private theorem p256 : valid t256 rR254 mR254 := splice (by decide +kernel) p257 p266
def t254 := Tree.branch s254 t255 t256
private theorem p254 : valid t254 rR252 mR252 := splice (by decide +kernel) p255 p256
def t252 := Tree.branch s252 t253 t254
private theorem p252 : valid t252 rR250 mR250 := splice (by decide +kernel) p253 p254
def t250 := Tree.branch s250 t251 t252
private theorem p250 : valid t250 rL249 mR231 := splice (by decide +kernel) p251 p252
def s271 : List Nat := [10, 14, 20, 28, 96, 1036]
def w271 := cup quick s271
def rL271 := rR249 &&& wide w271
def rR271 := rR249 ^^^ rL271
def mR271 := mR249 &&& w271
def t272 := load 0 0x0
private theorem p272 : valid t272 rL271 mR249 := by decide +kernel
def s273 : List Nat := [3136, 1032, 2056, 532, 2064, 2072]
def w273 := cup quick s273
def rL273 := rR271 &&& wide w273
def rR273 := rR271 ^^^ rL273
def mR273 := mR271 &&& w273
def s274 : List Nat := [132, 1032, 1064, 544, 1568]
def w274 := cup quick s274
def rL274 := rL273 &&& wide w274
def rR274 := rL273 ^^^ rL274
def mR274 := mR271 &&& w274
def t275 := load 0 0x0
private theorem p275 : valid t275 rL274 mR271 := by decide +kernel
def s276 : List Nat := [12, 14, 20, 28, 80, 1036]
def w276 := cup quick s276
def rL276 := rR274 &&& wide w276
def rR276 := rR274 ^^^ rL276
def mR276 := mR274 &&& w276
def t277 := load 0 0x0
private theorem p277 : valid t277 rL276 mR274 := by decide +kernel
def s278 : List Nat := [2056, 2721, 1604, 608, 274]
def w278 := cup quick s278
def rL278 := rR276 &&& wide w278
def rR278 := rR276 ^^^ rL278
def mR278 := mR276 &&& w278
def t279 := load 96 0x2f8000000000044731028000e42f0000000000028025100a00542e8000000024511140802800c52e1c0000003102101c010800652d800000000004d2b0204200642d0000000000069207024710342ca30000003102101101c010152c000000000004523020a903842b8000000060531007084200552b000000000002a628025500642a800000004c510104002800c52a2780000000049110302200e429800000000007c9445c040a14290000000000025111002200042880000000000487281a800074280000000000028a28012880a40000000000280180101062038527000000000004923021120284268000000000024950110903042600000000302131846005000d2580000000000130902030000c250000000000028024a08a00a424800000003021c010210100a52400000000310210108103030500238000000001c014e10100e4000000000000030225604203842280000000280220508110103522000000006321400488250055218000000000038a038330b024211f0002d0a704492890062626208000000000030224a050028c20000000000a108142342211851f800000000004492100420014000000011102100e00a00700661e800000004c534600654122351e0000000000018714311802241d80000000302131846005000d1d000000003022a806200a00551c8000000000025718004200e4000000000021005204201801051b8c00040031023020211810861b0000020203100e00600500361a800000000004d320205000341a000000000004d231004200b4198000000024a0892140544505190000000031008e05505000e518928004492cd2c4289086010e180000000024e44d4494c608451795800000000450182244808c170000000000066b140050007416800000000004d320207000e416000000000002cd2021010384000000000000020a449498888415000002924d64c4452045008e148000000000045531021404241400000000202051050003001513800000000004d320207000e4130000000000049528025400e4000000000012aa87280050003512000000000004ba084421b2241180000000239234154045006511000000000004d320207000e4108000000000048e20211903841000000000000122008c5019840f8000000044510805003500750f0000000000048623012300740e8000000012aa8728005000350e0d800014192244045449420e0000000000140008005001800d0d0000000028225020013080150c8000000063426092111a0285000000000062c4a092211903050b8000000018011210601400650b000000004c534600654122350a80000000000692285a8410240a0000020203100e006005003609848000000001924008c405040900000000000248a05180030c0880000000000450182244808c080000020050842840111811060780000000000669b100910424070000000021004a0420030015068000000024498012a891000d0600000000000669a80008007405800000002101181081020705000500000000025718004200e4000000000000049898013800e404000000000001871431180224038000000000026910205003840300000000000552548a30202402800000000003c9a94280007402000000004331872008908875018000000028005204a00a0035010000054534a050022006004600800000001b11101080a000a5000000000000025718004200e4
private theorem p279 : valid t279 rL278 mR276 := by decide +kernel
def s280 : List Nat := [17, 12, 1280, 593]
def w280 := cup quick s280
def rL280 := rR278 &&& wide w280
def rR280 := rR278 ^^^ rL280
def mR280 := mR278 &&& w280
def t281 := load 15 0x70000000000048a648a206054068000000000044998015280e4060000000049ac49a8980a0055058000000063214004882500550500000000000433280143007404800000000006309431180224040000000022b222942848810d038000038659108802100500460300000000408388e80b223425028000044744529528d251010e020000045644524e07005003860180000630b2208905002880a6010000000000029998004200e4008000000034a131a802202105000000000007040e21521000e5
private theorem p281 : valid t281 rL280 mR278 := by decide +kernel
def t282 := load 125 0x3e00000000052128521388a0453da380042ac21984926210031e3d340000005084081081c010253c8000050110a10208100700563c00000000000191ac52028c443b800000000001c011205200543b00000000000128103050030c3a8000000060531007084200553a00000000000310184a04042439b68000002c61020800300145390000000000031022a903028438800000004061c010b10600653837800000000129101028001c000000000030222290210103853700000000000245108021008400000000004401401020a10385360000000000019214000500143580000000000251102030004435000000000001c01849048064348000000014005003803000750000000000622302142902038533800004003102302021181086330000020203100e0060050036328000000000012620207004443200000000000310232842030431aa800000605310070842005531000000000003c9870411202430800000004414884001288025302d800441486424c0905100462f80000000140008005001800d2f00000000487151940028001d2e800000000004862301230074002e00000000020215802100e400000000000002cd20210103842d0000024924110814492504162c8000040028118481000200062c00000000000468a8020500642b80000000000669a8000800742b00000231a2294492540802ae00240000004414404151a101552a000000000004d231004200b429800000000006b2d0804a081429000000000002b0c40406005428804861100308300108140107282680000048622020080480452780000000487151940028001d2700000464c011d21080110106000000000040c00e4a1122142d26000000002822502001308015258000000048a11004600e00752500000000400280200170007524800002d0200125091040008624000000000004d320207000e4000000000016212228228000e5230c80000000023340c326380c2280000000000650b100a88424220000010a0220150110070056218000000000043021014a82242100000000000287180128005420800000000006312801318074201400000000063094311802241f9980000044042031010810351f0000000000050118990302841e9c000000000438b0214303841e0000042ac2899898c93081161d800000003021c406200600551d000000001109100860220145001c80000010804882502100c50000000000000129101028001c1b8000000000028019814300e41b00000000431a80231915031d1a800000003021c406200600551a000000006291800908260065000024510802882800880c008719000000000003a587041090241880000000000384d5115010241800000000600470c29a8000a517800000004c534600654122351700000000501a32942807002d1680000000725d084441081025161524510802882800880c0087001580000000025718004200e4000000000018cc20414400838d14800000001089080210018005000000000000018013582100e4138000000023494004c040918d1300000000685646454d253105128000000000009132a022118412000000000004861801300064118f00000020208a0510500035110000000010890802100180051080000000487151940028001d10000000000002021ae03800640f800000000002021ae0700064000000000039220218810210150e8000000000043525190303040e00000000191e04428404202d0d800000003021c406200600550d0000000000048a14004500540000000630b2208905002880a60c0000000000040619212a82240b80000000508404432490c21d0b0000000049097080a380a22d0a8000000000012511808102240a058005011014604444404206098000000000049130203002840900000630b2208905002880a608800000000004861801300064080000000023190103100e007507800000000006089c00aa00a40700000000000129101028001c06800000000005269c010b00e4060000000000031022a9030284000000000028018010106203850500000000000326192428401404800000000003a5a822020704040000000028225020013080150380000000180110900006002d0300000282245224a1208a00460280000630b2208905002880a60200000000501a32942807002d018000020203100e006005003601000000001b11101080a000a5000080000000049898013800e4000000000028228020e16200e5
private theorem p282 : valid t282 rR280 mR280 := by decide +kernel
def t280 := Tree.branch s280 t281 t282
private theorem p280 : valid t280 rR278 mR278 := splice (by decide +kernel) p281 p282
def t278 := Tree.branch s278 t279 t280
private theorem p278 : valid t278 rR276 mR276 := splice (by decide +kernel) p279 p280
def t276 := Tree.branch s276 t277 t278
private theorem p276 : valid t276 rR274 mR274 := splice (by decide +kernel) p277 p278
def t274 := Tree.branch s274 t275 t276
private theorem p274 : valid t274 rL273 mR271 := splice (by decide +kernel) p275 p276
def s283 : List Nat := [12, 14, 20, 28, 80, 1036]
def w283 := cup quick s283
def rL283 := rR273 &&& wide w283
def rR283 := rR273 ^^^ rL283
def mR283 := mR273 &&& w283
def t284 := load 0 0x0
private theorem p284 : valid t284 rL283 mR273 := by decide +kernel
def s285 : List Nat := [21, 113, 1792, 2316]
def w285 := cup quick s285
def rL285 := rR283 &&& wide w285
def rR285 := rR283 ^^^ rL285
def mR285 := mR283 &&& w285
def t286 := load 94 0x2e8000000000024b045042c0442e0024712a90a015046005011f2d8e80000000025154008e00742d00000000390350310234042d2c9480000000044731028000e42c1f00044744529528d251010e2b8000007005004603002811862b23000000000187351042b1042a8000000000048ab8023180542a2700042ac2899898c9308116298000000000039038037100642900000000000485a1424e0564288000000000028015580e0054280000000000044e28002300e42780000000290205108095052d00000000000a82151189080155268000000000048a1400450054260000000007040e21521000e52580000000000592b8008d006425000000000004f298002300e423a480042198a92a88587180362400000000302131846005000d238000000000048a40928000a4000000000000044e28002300e4228000000000028d484e20018c220000000059654835104280ad218000000021095182100e0075210000000000048a380055007420800000000004521080290214200000000000028a28012880a41f8000000000043518002300e4000000000007040e21521000e51e8000000000024a11009082241e0000000000048a38502310841d8000000000028024a00a00541d0000000000048e20615502841c80000000000122008c5019841c0000010a02201501100700561b8000007005004603002811861b18800420c8a44940483080861a800000000004b210302800341a0000054534a050022006004619800000003102101c011000551900000000290205108095052d000000000042d25418c01880c5180000000000048e2021190384178000000038030209502602ad1716000000108044821001800d168000000000028024a08a00a4000000000020211a11007000e515800000000004a9210062007415000000000001921400050014000000000000028024a08a00a4140000018a981c24926050111e138000000000e005224944ac45130000000000054942a9180224128000011102100e00a0070066120000000031008e03883000e51180000000000245108021008411100000000004cd154102038410800000002051c01131050055000000000000025111002200040f80000000000451224a0203840f00000000000449110022000c07000000001b11101080a000a50e00000000425b5028c24400ad0d80000000000245540038811c0d00000231a3095895492880a60c8000007005004603002811860c0000000000025513311103040b8000000035915493510840450b0680000018190228c09188ad0a8000000000013310207000e40a0000000035915190107102b5098000000010102800c008004509000000000002511020300044088000000063038005002b0065080000000000038010602880a40007800000202118102101062507000000002051c01131050055000000000028002302202100e5060300000006214282202111850580000000000525b02030828405000000000002451080210084048000000000042491003202240400000000302131846005000d038000000000028015580e005400000000001b11101080a000a50280000000611a459830330055020000000000024998001000640180000000411a0a9c01188065010000000000024518000a00540080000000000135220254018c000000000063038005002b0065
private theorem p286 : valid t286 rL285 mR283 := by decide +kernel
def s287 : List Nat := [21, 12, 266, 28, 546, 611, 2318]
def w287 := cup quick s287
def rL287 := rR285 &&& wide w287
def rR287 := rR285 ^^^ rL287
def mR287 := mR285 &&& w287
def t288 := load 15 0x700000000000108a24a51840c0680000151942a2492508810ae060000000014b227010a40a23505800000000003102510330214050000000000044998015280e404800000003901181230290235040000000000038035082500a4038000000000012910802100c40302000000451989903051827502800000002051c011310500550000000000380280180118101501800000000001aa10207000e40100000000429a42981807001d008000011102100e00a007006600000000003022021431410385
private theorem p288 : valid t288 rL287 mR285 := by decide +kernel
def s289 : List Nat := [547, 160, 588, 2121, 771, 789]
def w289 := cup quick s289
def rL289 := rR287 &&& wide w289
def rR289 := rR287 ^^^ rL289
def mR289 := mR287 &&& w289
def t290 := load 92 0x2d8800000000014758a081d0842d0000000000048ab8023180542c8000007005004603002811862c1a8000003903843801c800752b8000000000014acc64018c442b1d80000024718a980030002d2aa180042198a92a88587180362a000000000004f298002300e429a680000048418ca1409883a52900000000000592980006002c28800000003102101c01100055280000000063038005002b00652780000212a069030aa823006e27000000005ba414118038018d0015000000000165940005001c262400049ac2328718a913001e258000000000022745640185442500000000180110900006002d248000000000059ab80030005410800000003102101c01100055238000000062238004682b0065230000000000012910802100c4228000000020749a90b02100b52200000000180014010006000d12800000002051c0113105005521000000000003c994002300e42080000000611a459830330055200000000000024998001000641f80000212a069030aa823006e1f00000000431a80231915031d1e800000003102101c011000551e0000000063038005002b0065000000000028018014010303851d000001d21924d0c9549102861c8000000014b227010a40a2351c0000000000050638002500a41b8000000000028a28012880a41b000000001c011a10b1050055088000011102100e00a00700661a000000000005014654070704199000000047080a468d44460d1900000000251a0208a85280e518800000000005444b238000541800000000280118028007006517800000000004861801300064171480000059a18a9020aa03351680000000000438b021430384160000000030203000a00700551580000000000487281a80007400150000001089080210018005000000000010102800c008004514000000003800620548390055139200000019a02302140610e513000000001089080210018005128000000000028013a8100074000000000000049898013800e41180000546a8688e84702700761100000000290205108095052d10800000000002021ae0380064000000000000043518002300e40f800000003880064c546546150f0000000000049a38022b00740e8b8000000001550a142311840e0000000053290205080e00150d8000000000048a14004500540d0000000000067138438000640c8000000042b2828c702a80750c0000000048a1401010090085000000000000048a40928000a40b000000000004b210802100040a8000000021095182100e00750a000000003800620548390055098000000040aa231c312a8075090000000000048a40928000a408800000000006d618000e00a4000000000000044e28002300e4078000000024e44d4494c608450700000000000631118046822406800000000004062891100234060000010a022015011007005605800000000006312801318074050000000000028024a08a00a4048000000031008e03883000e50400000000000449110032022403800000003883841100330235030000000045428d29401881850282000000193427008c80c235008000000000068d11803082240180000000000452108029021401000000000002054521080234008000000000038035082500a4000000000007040e21521000e5
private theorem p290 : valid t290 rL289 mR287 := by decide +kernel
def t291 := load 38 0x1280000000000126110086022412000000005481181230320235118000010a022015011007005611098000001d01c81271c00075108c8000000004b21030280034100e80064748a44a44212800160f800000000003101d11c000a40f000000000003b23800060054000000000028002302202100e50e0000000000059214004000540d8000000031002200e00a00550d0000000000028012600a00540a000000003102101c011000550c00000000000248c60051008c0b800000000004711c010700a40b000000000004469c010200e40a8024510802882800880c00870a0000054534a05002200600460000000000540440140118102509000000002121281a146884450880000000000126202070044408030000000006713843800064078580000016212228228000e50700000000108044821001800d06800000000003a6a80047007406000000001b11101080a000a5000000000000064528211002140500000000000149101028828404800000000a82151189080155040000000014005003803000750380000000000431b0211802240000000000342302123101038502800000000001921400050014020000000031008e03883000e5018000000000042b28011802240100000000140050038030007500800000000004a9210062007400000000005014011831820385
private theorem p291 : valid t291 rR289 mR289 := by decide +kernel
def t289 := Tree.branch s289 t290 t291
private theorem p289 : valid t289 rR287 mR287 := splice (by decide +kernel) p290 p291
def t287 := Tree.branch s287 t288 t289
private theorem p287 : valid t287 rR285 mR285 := splice (by decide +kernel) p288 p289
def t285 := Tree.branch s285 t286 t287
private theorem p285 : valid t285 rR283 mR283 := splice (by decide +kernel) p286 p287
def t283 := Tree.branch s283 t284 t285
private theorem p283 : valid t283 rR273 mR273 := splice (by decide +kernel) p284 p285
def t273 := Tree.branch s273 t274 t283
private theorem p273 : valid t273 rR271 mR271 := splice (by decide +kernel) p274 p283
def t271 := Tree.branch s271 t272 t273
private theorem p271 : valid t271 rR249 mR249 := splice (by decide +kernel) p272 p273
def t249 := Tree.branch s249 t250 t271
private theorem p249 : valid t249 rR231 mR231 := splice (by decide +kernel) p250 p271
def t231 := Tree.branch s231 t232 t249
private theorem p231 : valid t231 rL230 mR0 := splice (by decide +kernel) p232 p249
def s292 : List Nat := [514, 518, 546, 1028, 1540, 2112]
def w292 := cup quick s292
def rL292 := rR230 &&& wide w292
def rR292 := rR230 ^^^ rL292
def mR292 := mR230 &&& w292
def t293 := load 0 0x0
private theorem p293 : valid t293 rL292 mR230 := by decide +kernel
def s294 : List Nat := [12, 66, 70, 132, 196, 770]
def w294 := cup quick s294
def rL294 := rR292 &&& wide w294
def rR294 := rR292 ^^^ rL294
def mR294 := mR292 &&& w294
def t295 := load 35 0x110000050110a1020810070056108500000000029206250911841000000000404a502621d108850f8b00043542c184930a0202e60f00000000000285c50401828c0e80000246a069c310308d82ae0e000000002a224212e11804250d80000000200140005001800d0d000000000004a914010500640c8000000046910e10910806250c00000000180110900006002d000b80000030208a06a05000750000000000000554b1004200640a800000000004914011020a840a000000001c011a10b105005509800004b34c42d09b11c20606090000000000044015818301540880000000000468a8020500640800000000000424a02070001c078000000030208a06a0500075070000000000028019b14000740680000000180110900006002d06000000000004c5180106005405800000001c018010706000e5000000000000048a21004a042404800000000004490a13121184040000043542c184930a0202e603800004b34c42d09b11c206060300000000000285c50401828c02800000000003121c0052006402000000000003022aa07002ac018000000028228020e16200e501000000000003b2380006005400800000000003a6aa822000ac0000000000180110900006002d
private theorem p295 : valid t295 rL294 mR292 := by decide +kernel
def s296 : List Nat := [70, 816, 2576, 2640, 2704]
def w296 := cup quick s296
def rL296 := rR294 &&& wide w296
def rR296 := rR294 ^^^ rL296
def mR296 := mR294 &&& w296
def s297 : List Nat := [133, 1128, 1568, 1696, 1824]
def w297 := cup quick s297
def rL297 := rL296 &&& wide w297
def rR297 := rL296 ^^^ rL297
def mR297 := mR294 &&& w297
def s298 : List Nat := [96, 518, 782, 1540]
def w298 := cup quick s298
def rL298 := rL297 &&& wide w298
def rR298 := rL297 ^^^ rL298
def mR298 := mR294 &&& w298
def s299 : List Nat := [518, 2160, 336, 848, 1360]
def w299 := cup quick s299
def rL299 := rL298 &&& wide w299
def rR299 := rL298 ^^^ rL299
def mR299 := mR294 &&& w299
def s300 : List Nat := [196, 1064, 1283, 2441]
def w300 := cup quick s300
def rL300 := rL299 &&& wide w300
def rR300 := rL299 ^^^ rL300
def mR300 := mR294 &&& w300
def s301 : List Nat := [112, 528, 544, 1036, 1056, 1568]
def w301 := cup quick s301
def rL301 := rL300 &&& wide w301
def rR301 := rL300 ^^^ rL301
def mR301 := mR294 &&& w301
def t302 := load 0 0x0
private theorem p302 : valid t302 rL301 mR294 := by decide +kernel
def s303 : List Nat := [560, 80, 96, 140, 160, 224]
def w303 := cup quick s303
def rL303 := rR301 &&& wide w303
def rR303 := rR301 ^^^ rL303
def mR303 := mR301 &&& w303
def t304 := load 0 0x0
private theorem p304 : valid t304 rL303 mR301 := by decide +kernel
def s305 : List Nat := [14, 112, 514, 516, 1028]
def w305 := cup quick s305
def rL305 := rR303 &&& wide w305
def rR305 := rR303 ^^^ rL305
def mR305 := mR303 &&& w305
def t306 := load 0 0x0
private theorem p306 : valid t306 rL305 mR303 := by decide +kernel
def s307 : List Nat := [10, 70, 896, 1130]
def w307 := cup quick s307
def rL307 := rR305 &&& wide w307
def rR307 := rR305 ^^^ rL307
def mR307 := mR305 &&& w307
def t308 := load 110 0x369980000000028025290300e43626000000000289508072023435ab00000000038a3021c000a4352d800000401811cc425023853480000000000251110022000434000000003021c010210100a533800000003020420380220215332f0000004c510104002800c532b180000047003548c1091015320000000020205105000300152f80000000000251102030004431000000002020510500030015308000000000028018b005001c300000000000025110203000442f800000001400500380300075000000000000048142825100742e8000000047080a468d44460d2e0000000034210108982600650000000000108021001801000d2d0000000047080a468d44460d2c800000001c011a10b10500552c00000449a20292a0420004462b8000000063238004682b0065138000000029616c94002100c52a800000000002d0a1010306242a0000000000028024a00a00542980000000000295280118023429000000004aa2b11400520b15288000000000024a2020700014280000000000024a1901800064278000000000044a3021c000a4270000000021004a0420030015268000000030203000a0070055000000040320711b10302300762580000000000449202070028425000000000004491100320224249d000000000589302050042c24000000003102101c0110005523800000000003022560420384230000000000048920205001842280000000380210119118021522000000004401400a80300235219f0000004c510104002800c5212000000000046514011800740020800000000330184c84200c000000000000004518443a40141f800000006842904384018295000000000000028018b005001c1e8000000000048a14004880541e00000449a20292a0420004461d8000000010306202800a002d00000000000002921c003000a41c80000151942a2492508810ae1c000000000004323100c4842c1b8000000000055116a14000641b000000003102101c010100651a8000000030204203802202151a0000000010890802100180050000000000501a32942807002d19068000004040c0846842840d18930000001c017091a10b0075180000000047080a468d44460d178000000038006205483900551700000000000147140038007416950000003880064c54654615160000038030214008d05482261580000000108021001801000d00000000003801c01800288055148000000000044e302042038414000000000004551c41030384138000000000014910102882840000000000180014010006000d128000000000e10a8060051c05120000000030213802202100e5118d0000000004469c010200e411000000004c61d0a200320d0d108000000000042e210022018410000000000004a538011200540f80000000000684b0203002340f0000042594019310810002860e80000000425c4290202200ad0e0000000048804211090aa04d0d80000000180014010006000d000000044611a05203302202160c8000000000023481114428c40c0000000000017110802300e40b8000000000034631011802140b0000000000022b10810702240a8000000038006204202200550a0000000000022894000e00740980000000108021001801000d0900000000180014010006000d08800000002020510500030015080000000037418004502880550780000000140050038030007507000000003841a8154101100500000000003882c4238200a005060000000000029528011802340580000000000291a1006202340500000000460062418a0a2075048000000030208a06a0500075040000000000028a2800c000a403800000000003802989c000a40300000000292c4a82141140ad02800000000004512021c003840200000000180014010006000d0180000000202062022005001d0100000000000298a80005001c0080000000442a89a8280700350000000000000289a801820064
private theorem p308 : valid t308 rL307 mR305 := by decide +kernel
def t309 := load 80 0x27890000000620422232211185271400000038003902502100e52680000000000227140038007426198000000005441030280264258000000000e00a2072051c0525000000004052a502100e0075249d000000000148908021001c2420800000000248902030026423a2800000454a6621004682e50023000000000310244872023400000000000002209921010304220000000021004a0420030015218000000000028024880a0054210000000038011007005000551e8000000010807002700e0065200000000000018094923800641f9e00000000014922052501141f0000000021004a04200300151e800000003801c0048825005500000000001800a508808102051d80000000454a6621004682e5000000000000031024487202341c9b80000000052922918000641c000000000004840522251014000000000000040028012500a41b00000000454a6621004682e51a8000000047246644710103951a00000100422229004000800600000000003801c0048825005519000000004604aa40d405811d18960000002a8a989800140065180000000000042b1c003800a4178000000000043310108602ac1700000000108021001801000d1680000000442a89a82807003500000000002822800c008900a515800000006312d0a98a329085150000000000042b1c003800a41480000000000449110022000c0b000000000004809989010884138e80000027010219918d08d5130000000000038a3021c000a4128000000000035228000e00741200000000240908091098832511800000003102101c0110005511000000003020500230220215109049120204a04200a0030027008000000000019b14000a00740f8000000000048a40928000a40f0000000000024a20207000140000000441a89a87089853002e0e0000000020e180153151851d0d8000000000055116a14000640d0000000000042630203000740c80000000000445ca840188c40c0000000031005002100e00650b800000003021c010210100a50b0a800233212c8a491140052e000000000021004a04200300150a000000000002921401000054098000000021004a0420030015000000000000024a202070001408800000000002c4c42c0c0a14080400000048ca0228c9a808cd07800000000000a1331091b10407000000000001711010a801540680000000380110070050005506000000002882242101818275058000000010890802100180050500000000180014010006000d04800000000002909589400054000000000028002302202100e5038000000020e180153151851d0300000000000452a44e2000740280000000000452280007006402000000000004521400290054018000000030204203802202150100000000202051050003001500800000003022a806200a005500000000001400500380300075
private theorem p309 : valid t309 rR307 mR307 := by decide +kernel
def t307 := Tree.branch s307 t308 t309
private theorem p307 : valid t307 rR305 mR305 := splice (by decide +kernel) p308 p309
def t305 := Tree.branch s305 t306 t307
private theorem p305 : valid t305 rR303 mR303 := splice (by decide +kernel) p306 p307
def t303 := Tree.branch s303 t304 t305
private theorem p303 : valid t303 rR301 mR301 := splice (by decide +kernel) p304 p305
def t301 := Tree.branch s301 t302 t303
private theorem p301 : valid t301 rL300 mR294 := splice (by decide +kernel) p302 p303
def s310 : List Nat := [70, 228, 1161, 1568]
def w310 := cup quick s310
def rL310 := rR300 &&& wide w310
def rR310 := rR300 ^^^ rL310
def mR310 := mR300 &&& w310
def t311 := load 96 0x2f96000000000588a8c11002342f1980000000042628000a00542e9e80000000068887002e30242e25800000000445ca840188c42da80000000004a921006200742d2a80000000048610104002842c800000000004469c011900642c0000000000042e21002201842b8000000000042e30203802242b00000000180014010006000d000000000021004a04200300152a000000004c510104002800c529800000000003121c00520064290000000000030223603802242880000000000126110086022400000000002882242101818275278000000031230210b1070c452700000000000302236038022426800000000005b82801210064260000000028822421018182750080000000292c4a805481442d252200000027010219918d08d52480000000442a89a82807003524000000000003022360380224238000011102100e00a00700662300000000108021001801000d228000000021004a042003001500000000003022101c01100055218000000000048a3800550074210000000034203042b429c09d20800000000004499030280274200000000020211810210106251f80000000108021001801000d1f0000000021004a0420030015000000000010306202800a002d1e0000000000022e1931030c441d8000000038230214312303851d0000000031008e03883000e51c8000000000019518000e00741c0000000020211a11007000e51b8000000028cca540808583551b0000000010890802100180051a80000000180014010006000d1a000000000002909589400054000000000000028013a8100074190000000027010219918d08d51880000000000628a128705014180000000000028025100a005417800000000003021560380224170000000020211a11007000e51680000282c52c4705288b001e090000000021004a042003001515840000000001722542028a84150880000000044e28002300e4148c00000030211310b1070c4514000000000003022560420384138e80000000028024a00a0054130000000021005204a04200351290800000000529229180006412000000005032241c4007002d11800000001089080210018005110000000030203000a0070055000000000028011802800700651000000449a20292a0420004460f8000000000024a19018000640f0000000000068d3100708224000000000010890802100180050e0000000000025111002200040d80000449a20292a0420004460d0000000000044921004200140c8000000000048a1400488054000000000000068d31007082240b8000000034203042b429c09d0b0000000000030225604203840a8000000021094482800e00650a0000000028822421018182750980000000000144940005000c09000000000002661030620054000000000030203000a00700550800000446c05930926280085e07800000000006044890c4842c070000000000030215290303040680000000000630b1002200e406000000001c92040640052a15058000000028018014010303850500000000108908021001800504800004002811848100020006000000000036711102100e00250380000000000245540038811c030000000031021511a1188c0d02800000004701700702381035020000022e226147146925011601800000004c510104002800c501000000003100aa0270220215008000000030222290210103850000000000180014010006000d
private theorem p311 : valid t311 rL310 mR300 := by decide +kernel
def t312 := load 82 0x2888000000000600a85a028444280000000000028594003800742780000000000244908021001c271680000040e1109072a000e5269f0000004701700702381035262380000000040028012500a42580000000302042038022021500250000004c8b50810d48238524a4000000000130902030000c0000000000000256122101030400000000004c53460065412235230000000028002302202100e522a18000004c8b50810d4823851da200000000045228ca1004241d8000000000028122495400a42100000000000130902030000c20a000000000021016484200241d8000000000025718000500141f8000000000028122495400a41d8000000000018012600600541e9900000000029528011802341e1c00000048ca0228c9a808cd1d9d0000002c61020800300145000000000030203000a00700551c8000000000019214000500141980000000180014010006000d1b9a80000027010219918d08d51b0000000030304a5448115505000049120204a04200a00300271a0000000048c84244cd2840cd19800000002c61020800300145000000000000062b3020300014188000000031020a1981580235180000000000024a21009104241780000000489910106022002d1700000000302042038022021500000000002a628000a005000d16100000000006311180468224158000000010306202800a002d15000000006204304202a000a51492000000600470c29a8000a51400000000302042038022021512938000002a8a9898001400650b1300000000024890203002641280000000000529229180006400000000003022a806200a00551180000000431a80231915031d110000000030204203802202150d1080000000028712610203040d0000000000019218012200640f800000000003901c012900740f0a80000000043918091804a40e8c80000034203042b429c09d0e0000000030204203802202150d800000004a528000a005000d0d0000000021004a042003001500000000003021c406200600550c00000000431a80231915031d0b8000000030204203802202150b004909020260220060028027000000000000026610306200540a0000000000006215a123118409800000002a6331081234170509000000002a8a98980014006508800000003102101c0101006500000000000003b238000600540780000000000248c8cc0c040c070000000000048a4502008294068000000000028024880a0054060300000000024a20207000140580000000302042038022021505000000003102101c010800650480000000480c48a81a4a006504000000000004892020500184038000000000024a180006005400000000001400500380300075028000000000044e35090202840200000000302042038022021501800000002a6331081234170501000000000002021ae07000640080000000180014010006000d00000000005032241c4007002d
private theorem p312 : valid t312 rR310 mR310 := by decide +kernel
def t310 := Tree.branch s310 t311 t312
private theorem p310 : valid t310 rR300 mR300 := splice (by decide +kernel) p311 p312
def t300 := Tree.branch s300 t301 t310
private theorem p300 : valid t300 rL299 mR294 := splice (by decide +kernel) p301 p310
def s313 : List Nat := [385, 561, 562, 564, 1568]
def w313 := cup quick s313
def rL313 := rR299 &&& wide w313
def rR313 := rR299 ^^^ rL313
def mR313 := mR299 &&& w313
def t314 := load 88 0x2b8d00000000043930212303842b11000000411a0a9c010700e52a9b00000000022910808188142a21800000000430285902050429a300000000028928000a005429000000003021c4062006005528a522914004484404086004072826800400180a890100020006002780000000053138002b0064002700000062238004682b006500000000000003803710210064260000000062238004682b0065002580040028118481000200060400000000180014010006000d248000000026211018b189889d24000000001089080210018005238000000021004a0420030015000000054534a050022006004622800000000003324321400054220000000000053138002b0064058000000028822421018182752100000000000310129072042c209c8000000005292291800064201e0000000004a918191806241f80000000108021001801000d1f0000000020205105000300151e8000000030203000a0070055000000000020218193010101051d8000000000038023304680a41d000000000004521400290054118000000021004a04200300151c0000000044aa1018892302751b80000000000672180005001412000004c840012604a08001061a9480000000031024487202341a170000000001722232140c0c19988000002a63310812341705190000000038005601200a007505958000000002451080210084180000000000045228ca10042417800000002a8a989800140065150000000038005601200a0075168000000047080a468d44460d160000000013011010802300e51580000000380062042022005515000000002a8a9898001400650000000000108908021001800514000000000006044890c4842c13800000003880064c546546151300000310210206110108038612800000003021831431230385120000000048ca0228c9a808cd11800000001089080210018005000000000030203000a0070055108000000000028949891003a41000000000000310129072042c0f8000000000042d2129c000e40f00000000485a102859a1085d0e8000000010890802100180050e00000000180014010006000d0d8000000000062b302030001400000000003022a806200a00550c80000000411a0a9c010700e50c0380000000006262a042a1040b8800000026211018b189889d0b0000000000050118d48188c40a800000002621c410310100a50a000000000003460a80955014098900000000040028012500a40000000000108021001801000d0880000000000144940005000c000000040028118481000200060780000000622302143123038507000000000004323100c4842c06800000000003324321400054060500000047080a468d44460d0580000000000644d0102802340000000000180014010006000d0480000000000130902030000c040000000030202802300a0065000000000021004a042003001503000000000006044890c4842c0280000000485a102859a1085d0200000000000684b020300234018000000000049090890802240081000168100490848820004600800001b01002488908200046000000000028002302202100e5
private theorem p314 : valid t314 rL313 mR299 := by decide +kernel
def t315 := load 100 0x318d80000028003302300e006531200000001c08c0c42a42a14530a48000003022021431410385302d00000020e180153151851d2fae000000600470c29a8000a5222f00000031008e05505000e52e800000001089080210018005008000000032a90103100e00252d8000000063238004682b0065220000000028cca540808583552ca580000031008e05505000e52c2900000043932a02250920752bab000000000128901028000c000000000021008905204200352aaa000000000491140109005400000000002822800c008900a529800000000004521400290054000000000021004a042003001528a7800000431a80231915031d280000000000024510802100840000000000000251110022000427000000003880064c546546152680000000108908021001800526000000002a628000a005000d000000000020205105000300152500000000454a6621004682e5210000000000030225604203842400000000454a6621004682e523800000002021021010380075232180000031008e05505000e5222280000000024890203002642200000000489910106022002d00000000001089080210018005210000000000038023304680a420800000000002489020300264008000000010890802100180051f960000002a10a142312311851f1a000000000310129072042c1e9c00000000052922918000641e00000000000688b0205000741d9c80000032a14290140101151d00000000108908021001800500000000000004892020500184040000000000040028012500a41b80000000485850445d21405d1b0000000000042410108a03341a8000000010890802100180050080000000180014010006000d1980000000622302142902038519000000001212040908950525188000000000042628000a0054180000000058110205282500551780000000180014010006000d17000000000003b2380006005416800000002100520420180105000000000000042e2100220184159080000003842ce2222310351500000000431a80231915031d14800000001100a1085833023514120001002214320040008006139300000063238004682b0065000000000000067218000500141280000000000692b02042006400000000001800ae8060050015118000000000019214000500141100000000000692b0204200640000000000180014010006000d100000000062230214290203850f8000000047080a468d44460d0f0000000020e180153151851d0e8000000031004202702202150e000000001089080210018005000000000043530203100700250d0000000030220214314103850c8000000000038010704500640c0380000000022a9080a102340b8600000020e180153151851d0b0800000000028024880a00540a8000000038006204202200550a09000000290205108095052d098000000021004a0420030015000000018106202302202100a608800002004421448080010006000000000038030209502602ad0780000000000280236805000c070000000038030209502602ad0680000000423282224048805500000004002811848100020006058000000027010219918d08d505000000001c20622228221185048000000031008e03883000e50400000000294b4605020690e50000000000108021001801000d03000000001434472d08488425028000000000046530218203840200000000000298a80005001c0180000000452a8a90109108ad0100000000180014010006000d008000000021004a0420030015000000000030203000a0070055
private theorem p315 : valid t315 rR313 mR313 := by decide +kernel
def t313 := Tree.branch s313 t314 t315
private theorem p313 : valid t313 rR299 mR299 := splice (by decide +kernel) p314 p315
def t299 := Tree.branch s299 t300 t313
private theorem p299 : valid t299 rL298 mR294 := splice (by decide +kernel) p300 p313
def s316 : List Nat := [168, 1029, 1360, 796]
def w316 := cup quick s316
def rL316 := rR298 &&& wide w316
def rR316 := rR298 ^^^ rL316
def mR316 := mR298 &&& w316
def s317 : List Nat := [112, 528, 544, 1036, 1056, 1568]
def w317 := cup quick s317
def rL317 := rL316 &&& wide w317
def rR317 := rL316 ^^^ rL317
def mR317 := mR298 &&& w317
def t318 := load 0 0x0
private theorem p318 : valid t318 rL317 mR298 := by decide +kernel
def s319 : List Nat := [280, 2051, 2272, 682]
def w319 := cup quick s319
def rL319 := rR317 &&& wide w319
def rR319 := rR317 ^^^ rL319
def mR319 := mR317 &&& w319
def s320 : List Nat := [133, 393, 2322, 3080]
def w320 := cup quick s320
def rL320 := rL319 &&& wide w320
def rR320 := rL319 ^^^ rL320
def mR320 := mR317 &&& w320
def t321 := load 80 0x278f0000001c20622228221185272280000028c18c49188c401d268000000038003902502100e5260000000000022a94003800742580000000600470c29a8000a5252400000007040e11891000e524800000002c61020800300145000000000012820088608a8525238000000058a551220212511523000000005014700a101100650000000000180014010006000d221380000000038018e030007421988000000001988700381024210000000040e1109072a000e5209d000000000144940005000c2000000000000186180006002c1f8000000018008803802800751f0000000000018014480600541e800000000003b238000600541e0000000028011802800700651d8000000000028014480a006400000002d020012509104000861c8000042594019310810002861c00000000000186180006002c1b8000000010890802100180051b000000001800ae80600500151a8000000068610204200a00351a0000000030203000a0070055198000000028011802800700650019000000000424a8014400a4000000000000020213088a050418000000000001aa10207000e4178000000019a43880548443851700000000000186180006002c1680000000480985a028870335160000000018008803802800751580000000481050106115204d15000000001800ae8060050015148000000010306202800a002d140000000030203000a007005500000000000005b8280121006413000000002a81a80a84381035128000000020e180153151851d1211000000431a80231915031d118000000038030209884a04750b00000000108021001801000d108000000000013254064d00ac1000000000686630940112610d0f80000630b2208905002880a600000000003022a806200a00550e8500000027010219918d08d50e000000000001722232140c0c0d8800000000028928000a00540d0000000000030215603802240c8a8000002a81a80a843810350c0000000031005002100e00650b80000000108021001801000d0b0000000040032620a050001500000000003021c406200600550a000000000004351c011000740980000200140c5200800100060900000000442a89a828070035088000000030203000a007005500000000000002661030620054078000000000038018e03000740700000000000528a8aa80005406800000004061c010b1060065060000000030204203802202150580000000288224210181827500000000001089080210018005048000000000025143310208d40400000000000310244872023403800000000001c018e10b00a40300000000000452108029021402800000000004469c010200e40200000000000449110022000c018000000000053138002b006401000000002801801401030385008000000021004a042003001500000000001c011a10b1050055
private theorem p321 : valid t321 rL320 mR317 := by decide +kernel
def t322 := load 88 0x2b9c0000002a81a80a843810352b2180000000028928000a00542aa40000002a10a142312311852a25800000000529229180006429a68000000004a921006200742928800630b2208905002880a60000000000108021001801000d28278002d02001250910400086000000000000062b3020300014270000000069a60038484200a500000000000004b210802100042600000000431a80231915031d1f0000000010890802100180052500000000470a8ca02152870d24800000002a8a9898001400651f00000000108021001801000d23800000006223021429020385230000000020e180153151851d228000000000045228000700642200000630b2208905002880a60200000000108021001801000d210000000000044728002300e420800000006809231031020385201e000233212c8a491140052e1f8000016a1a82249448111a161f00000000180014010006000d1e800000003021c40620060055000000000030203000a00700551d80000000485850445d21405d1d000000004c510104002800c51c80000000180014010006000d020000054534a05002200600461b8d00000000002929204410341b1100000000028018b005001c1a800000000001c011010106641a1300000048a140101009008519968000000001ca15410305041900000000302042038022021518800000002c6102080030014518178000000002021848500404000000000014005003803000751700000000000424a8014400a4000000000042b2828c702a80751600000000000425c892a000ac15800000003020420380220215150000000000048611002201041494000000000424a8014400a40000000000000669a800080074138000000000020218485004040000000000501a32942807002d128000000027010219918d08d5120000000028822421018182751180000000000486430101044c000000000030204203802202151080000233212c8a491140052e10000000000002721381030c440f8000000062230214290203850f00000000000130902030000c0e80000000501a32942807002d0e000000000003b238000600540d800000002051c0113105005500000002d020012509104000860c858000000004c8a26a0285440c00000000222c2a9b102502250b8000000000028718012800540b080000004604aa40d405811d0a8000000000028018b005001c0a00000000302042038022021509098000002882242101818275090000042198a92a8858718036088000000010890802100180050000000000180014010006000d0780000000431a80231915031d0700000441a89a87089853002e0680000000411a0a9c0118806506000000003020420380220215000000000010890802100180050500000000485a102859a1085d04800000000001722542028a8404000000000004469c0119006403800000003800620420220055030000000028018014010303850281800000296455008c8845450200000000180014010006000d00000000003021c40620060055010000000000052922918000640080000000108908021001800500000000000002661030620054
private theorem p322 : valid t322 rR320 mR320 := by decide +kernel
def t320 := Tree.branch s320 t321 t322
private theorem p320 : valid t320 rL319 mR317 := splice (by decide +kernel) p321 p322
def t323 := load 111 0x3720800000000310244872023436a700000000014714003800743630800000485850445d21405d35b3800000252908105021001d3500000000302042038022021534800000005014700a101100653400000000180014010006000d000000000010306202800a002d3300000000000129101028001c32800000003101c011010800a5320000000030204203802202153180000000180014010006000d310000000010306202800a002d0000000000000122008c501984302a00000040e1109072a000e52f8000000000024490106002842f2c00000000020218485004042e8000000030204203802202152e2d0000000004c518010600542d80000000180014010006000d000000000000028018480a00542c80000000489910106022002d0000000000000384c48008c42c2b80000000489910106022002d2b00000000000270a1012504242a8000000059130204502800a5000000000028002302202100e529800000001c206222282211852900000000600470c29a8000a5288000000058a55122021251152800000000180014010006000d27800000003021c4062006005500000000000003b2380006005426800000001c2062222822118526230000000003324321400054258000000000013310207000e42500000000600210155052042524800000004401400a803002352400000000180014010006000d238000000030203000a007005500000000003022101c0110005522800000004c61d0a200320d0d220000000011a10e10207000e5218000000000045228ca1004242100000000000192180122006410800000000003b2380006005420050000001c206222282211851f9000000000018715a14000741f18800000000310129072042c1e9c80000000033243214000541e0000000060021015505204251d80000000180014010006000d1d0000000030203000a007005500800000003022101c011000551c1a8000002a633108123417051b8000000000019214000500141b00000000180014010006000d01000000003021c406200600551a00000384531525310b0e60061980000000000449110022000c19000000000001921400050014008000000016a10811006001151815800000431a80231915031d1780000000296455008c884545170000000030203000a0070055168000000018008803802800751600000000180014010006000d00000000003021c4062006005515000000003800620548390055149280000000014099243800541400000000000298a80005001c1380000000000424a8014400a41300000000180014010006000d00800000003021c40620060055120000000000033243214000541180000000000130902030000c11000000003102101c01100055108000040028118481000200060000000212a069030aa823006e0f8900000000048638003880ac0f0000000000029095894000540e800000000004351c011000740e000000005032241c4007002d0d8b800000000424a8014400a40d00000000108021001801000d0c80000000180014010006000d0c000000003021c40620060055000000000030203000a00700550b00000000000130902030000c0a8000000010890802100180050a000000003021c40620060055098000000030203000a0070055000000000042524218182500a5088000022e234144928c010356080000000040e1109072a000e50780000000000220992101030407000000003101801400918275068000000010890802100180050600000000180014010006000d05800000000003b23800060054000000000011002300e00a005504800000000004523100a90234040000000040e1109072a000e50380000000000062454943214403000000000005509589100424028000000000028018e805000c0200000200140c520080010006018000000000045214b0052a240100000000180014010006000d008000000030203000a007005500000000001400500380300075
private theorem p323 : valid t323 rR319 mR319 := by decide +kernel
def t319 := Tree.branch s319 t320 t323
private theorem p319 : valid t319 rR317 mR317 := splice (by decide +kernel) p320 p323
def t317 := Tree.branch s317 t318 t319
private theorem p317 : valid t317 rL316 mR298 := splice (by decide +kernel) p318 p319
def s324 : List Nat := [112, 528, 544, 1036, 1056, 1568]
def w324 := cup quick s324
def rL324 := rR316 &&& wide w324
def rR324 := rR316 ^^^ rL324
def mR324 := mR316 &&& w324
def t325 := load 0 0x0
private theorem p325 : valid t325 rL324 mR316 := by decide +kernel
def s326 : List Nat := [68, 528, 1364, 2315]
def w326 := cup quick s326
def rL326 := rR324 &&& wide w326
def rR326 := rR324 ^^^ rL326
def mR326 := mR324 &&& w326
def s327 : List Nat := [560, 66, 68, 645, 196]
def w327 := cup quick s327
def rL327 := rL326 &&& wide w327
def rR327 := rL326 ^^^ rL327
def mR327 := mR324 &&& w327
def t328 := load 54 0x1a8380000000043518002300e41a0a0000000004473101180424198000000000038018e0300074190d0000000004469c010200e4188f8000006029482a800a803518148000002a8a9898001400651796000000193427040c10c075170000000030203000a007005516800000003022a806200a005500000000002822800c008900a5158000000000048a1400488054150000000021004a0420030015008000000000062b3020300014140000000000042e21002201841391000000193427040c10c0751300000000180014010006000d128000000021004a0420030015120000000030203000a007005511800000003022a806200a0055000000000000044aa24180005410800000006312d0a98a3290851000000400180a8901000200060a800000003021c406200600550f00000000600470c29a8000a50e80000000489910106022002d0e000000003022a806200a00550d8000000000060a38004880640400000000108021001801000d0c8000016a1a82249448111a160c0000000058110205282500550b800000003102101c010800650b00000282c52c4705288b001e0a80000000180014010006000d000000000030203000a007005509800000000003101920420214090000000000018715a14000740886800000485a102859a1085d08000000000001921400050014078000000038006204202200550700000000180014010006000d04000000003021c4062006005506000001d21924d0c9549102860580000384a802001a89a5184e05000000003021c010210100a50480000000180014010006000d040000000030203000a00700550000000212a069030aa823006e0300000000431a80231915031d02800000001c20622228221185020000000030208a06a050007501800000000003491020a8002401000000000002499800100064008000000024d993108028001d00000000003021c40620060055
private theorem p328 : valid t328 rL327 mR324 := by decide +kernel
def s329 : List Nat := [533, 668, 782, 1280, 1792]
def w329 := cup quick s329
def rL329 := rR327 &&& wide w329
def rR329 := rR327 ^^^ rL329
def mR329 := mR327 &&& w329
def t330 := load 57 0x1c1000000000028950107203841b8000000000028928000a00541b1300000011a10e10207000e51a97800000000180a2902210841a0000000014005003803000751980000400180a89010002000619000000001089080210018005188000000030203000a007005500180000001800a508808102050000000000000371280006000c17000000003800620420220055168000000014005003803000751600000000000465410a100224159480040028118481000200060015000000000592140040005400000000000003324321400054140000000028225020013080151380000000108908021001800500000000000002511100220004128000000000013362a028103412000000002a8a989800140065118000000063238004682b0065110000000028822421018182751080000000108908021001800500000000003022a806200a00550f80000000411a0a9c010700e50f0000000000038018e03000740e8280000000042a9020a803840e0a000000485a102859a1085d0d8c00000038006205483900550d00000000489910106022002d0c80000000108021001801000d000000000014005003803000750b8000000058110205282500550b0000000059650038902200650a8000000010890802100180050000000000429a42981807001d098000000000042618002300e4090680000000044712510102840888000000000270a1012504240300000000180014010006000d078000000000024a19018000640700000384531525310b0e60060000000000487151940028001d0604800000487151940028001d0580000000600470c29a8000a5050000000010890802100180050080000000180014010006000d040000000047080a468d44460d03800000002c610208003001450300000000108908021001800500800000005032241c4007002d020000000020e180153151851d01800001d21924d0c9549102860100000000000286a70202854400800004002811848100020006000000000030203000a0070055
private theorem p330 : valid t330 rL329 mR327 := by decide +kernel
def t331 := load 108 0x358f80000030208a06a0500075352280000030221290b1070c4534ad80000027010219918d08d53432800000000193005422142c3380000000108021001801000d330000000014005003803000750000000000600400210200042532318000003901a1470045005514000002004421448080010006312f000000226481142826011530b00000000004302821290054140000000000028018b005001c2f800000004501831280908055000000042594019310810002862e8000000049140920a15485052e0000000028c18c49188c401d000000000010890802100180052d28800000294b4605020690e52ca98000000001531a810303842c2b000000252908105021001d002b80000024542040080480452a00000000180014010006000d2a8000000000019214000500142a000004002811848100020006000000000038006204202200552900000000292c4a805481442d1400000000180014010006000d282600000047080a468d44460d27a7000000292c4a805481442d0c80000000180014010006000d2680000000489910106022002d0680000000450183128090805525a400000059a18a9020aa03352500000000000449110022000c248000000000040028012500a40c80000000108021001801000d238000043542518718592600a6230000000042328222404880550c80000000000529229180006422168000000004469c010200e4219e8000004c8b50810d48238521000000003102101081030305202080000000048a1400488054201f800000000144940005000c198000000021004a04200300151f0049120204a04200a00300271b0000000010890802100180051e1900000012aa8728005000351d9a8000002a8a9898001400651d1c0000002621c410310100a51c80000000108021001801000d000000000021004a04200300151b8000000000043028212900541b0000000021004a042003001500000000003022a806200a00551a00000000000245108021008419800004c840012604a080010600000000003021c406200600551880000000000130902030000c180000000028225020013080151780000000000129101028001c17000000002a628000a005000d14000000003021c40620060055161280000020e180153151851d158000000030220a9131070c45150000000000018714311802241493800000000144940005000c140000040028118481000200060000000000140050038030007513000002d02001250910400086000000000012aa8728005000351200000464c24966135125088611800000000001491020308304110000000050840811010302851080000000108908021001800510000000003021c40620060055000000000014311802200800550f0380000030211310b1070c450e8600000031008e05505000e50e0a8000002a8a9898001400650d8c0000002280054424231825068d29244040940840160040070c8000000000040028012500a400000000005032241c4007002d0b8000000049140920a15485050b0000000000043028212900540000000000429a42981807001d0a08000233212c8a491140052e09800004002811848100020006090000000000049110302200e4000880000024718a980030002d0000000000488425830013441d078000043542518718592600a60700000000292c4a805481442d068000040028118481000200060000000000501a32942807002d0580000000390c6880a286b80d0500000000452a8a90109108ad04800000003800620420220055040000000018008803802800750000000000180014010006000d0300000000485850445d21405d02800000000006044890c4842c020000000038006204202200550180000000508408110103028501000000001c9200860808aa85008000040028118481000200060000000000108021001801000d
private theorem p331 : valid t331 rR329 mR329 := by decide +kernel
def t329 := Tree.branch s329 t330 t331
private theorem p329 : valid t329 rR327 mR327 := splice (by decide +kernel) p330 p331
def t327 := Tree.branch s327 t328 t329
private theorem p327 : valid t327 rL326 mR324 := splice (by decide +kernel) p328 p329
def s332 : List Nat := [336, 1045, 852, 1540]
def w332 := cup quick s332
def rL332 := rR326 &&& wide w332
def rR332 := rR326 ^^^ rL332
def mR332 := mR326 &&& w332
def t333 := load 83 0x291380000040e1109072a000e5289d0000000006044890c4842c282600000026211018b189889d2780000000000144940005000c27000000003020420380220215268000000020205105000300150000000000487151940028001d25a4000000485a102859a1085d250000000030204203802202152480000000108021001801000d2180000000180014010006000d239f80000000048421214502142300000000302042038022021522a100000000028024a08a00a42200000000180014010006000d218000000000028024880a0054000000000014005003803000752080000441a89a87089853002e2000000000650c589d11530885000000000020205105000300151f0000000000045214002900541e8000000019916a1020a904751e0000000030204203802202151d8000000021004a042003001500000000005032241c4007002d1c9580000000031024487202341c0000000030208a06a05000751b8000000028018014010303851b19000000000449110022000c171a80000000029214010000541a00000000108021001801000d19800000002020510500030015000000000000028024a00a0054189680000000018490210003041817800000000144940005000c00000004002811848100020006170000000000048a1400450054000000000021004a04200300151600000000454a6621004682e5000000010022143200400080061500000000431a80231915031d148000000000028a60456482341400000000501a32942807002d01000000003020420380220215130380000000043518002300e4128680000000031022a9030284120980000030211310b1070c45118e00000038003902502100e51110000000454a6621004682e500108001681004908488200046000000010042222900400080060f800000006002101550520425008f00000000049114010900540e800000000004521400290054000000000000025111002200040d8b80000048ca0228c9a808cd0d0000000030208a06a05000750c80000000108021001801000d0c00000000180014010006000d000000018106202302202100a60b0000000000045228ca1004240a8000000000038028c86200540a0000000000050638002500a40080000000108021001801000d0900000000485850445d21405d08800000004003020280250075080000000030203000a0070055078000000010890802100180050700000400281184810002000600000000003022a806200a00550600000000485a102859a1085d058000000000031019204202140500000441a89a87089853002e048000000011a10e10207000e504000000001089080210018005000000054534a05002200600460300000000431a80231915031d028000000000028950807202340200000000411a0a9c01188065018000000000038035082500a401000000002801801401030385008000000010890802100180050000000000180014010006000d
private theorem p333 : valid t333 rL332 mR326 := by decide +kernel
def t334 := load 71 0x230d0000000001c018e10b00a4229f800000485a102859a1085d220000000018004202302100e520a18001004222290040008006210000000010890802100180052080000000180014010006000d200000000030203000a0070055000000000014005003803000751f1180000006214282202111851e9700000038006205483900551e19800000000144940005000c1d9c80000000018490210003041d000000001400500380300075000000000000020218485004041c1a800000600470c29a8000a5001b800441a89a87089853002e1b00000000180014010006000d0000000000429a42981807001d1a00000000480c48a81a4a0065000000000028822421018182751899000000600470c29a8000a5188000000028cca54080858355180000000010890802100180051780000000180014010006000d0000000000501a32942807002d1695000630b2208905002880a616000000005032241c4007002d1580000000000125109108021400000000000001261100860224148000000012aa8728005000351400000000400302028025007513930004c840012604a080010602800000001089080210018005128000020044214480800100061200000000180014010006000d000000000000062b3020300014110000000028002302202100e510800000003020500230220215100000000018008803802800750f80000000000450080a05409c0f0e00000019a43880548443850e80000000180014010006000d000000000021005204201801050d80000400281184810002000600000000004d244719302100550c8000000040030202802500750c0000000028018014010303850b8580000031004202702202150b09000000485850445d21405d0a8a00000020e180153151851d0000000000108021001801000d0980000000480c48a81a4a0065000000000010890802100180050887000000480c48a81a4a00650800000000454a6621004682e50780000000108021001801000d000000018106202302202100a606800000000002511821800064060000000000048a14004500540000000630b2208905002880a6050000000043a1211010290285048200000000054898002880a40403800400281184810002000602800000002a628000a005000d0300000000600470c29a8000a50280000000180014010006000d000000000030203000a007005501800000000002511821800064010000000000050638002500a400800000002a628000a005000d000000000021004a0420030015
private theorem p334 : valid t334 rR332 mR332 := by decide +kernel
def t332 := Tree.branch s332 t333 t334
private theorem p332 : valid t332 rR326 mR326 := splice (by decide +kernel) p333 p334
def t326 := Tree.branch s326 t327 t332
private theorem p326 : valid t326 rR324 mR324 := splice (by decide +kernel) p327 p332
def t324 := Tree.branch s324 t325 t326
private theorem p324 : valid t324 rR316 mR316 := splice (by decide +kernel) p325 p326
def t316 := Tree.branch s316 t317 t324
private theorem p316 : valid t316 rR298 mR298 := splice (by decide +kernel) p317 p324
def t298 := Tree.branch s298 t299 t316
private theorem p298 : valid t298 rL297 mR294 := splice (by decide +kernel) p299 p316
def s335 : List Nat := [80, 518, 2250, 2562]
def w335 := cup quick s335
def rL335 := rR297 &&& wide w335
def rR335 := rR297 ^^^ rL335
def mR335 := mR297 &&& w335
def s336 : List Nat := [112, 582, 646, 1540, 1796]
def w336 := cup quick s336
def rL336 := rL335 &&& wide w336
def rR336 := rL335 ^^^ rL336
def mR336 := mR297 &&& w336
def t337 := load 38 0x12800000000003022a6103030412000000001c2062222822118511800000002040c888c898889d110c800000411a0a9c010700e5108e800000431a80231915031d100000000030208a06a05000750f800000002c61020800300145000f00000000048a14004880540000000000000144940005000c0e00000000454a6621004682e50d80000000281a4a10202300550d0000000000024890203002640900000000108021001801000d0c02800000000630c098a830240b8580000000028018b005001c0b0880000026211018b189889d0a800000000001c011010106640a09800630b2208905002880a60000000000108021001801000d0900000200140c520080010006000000000030203000a007005508000000000004249100320224078000000000048610104002840706800630b2208905002880a600000000000002661030620054060000000021004a0420030015030000000030203000a00700550500000000600470c29a8000a5048000000058110205282500550400000000108021001801000d0380000000180014010006000d03000000000003b2380006005400000000003022a806200a0055020000000031230210b1070c45018000042c19513508c86e018601000000004c8b50810d482385008000000030208a06a050007500000000001089080210018005
private theorem p337 : valid t337 rL336 mR297 := by decide +kernel
def s338 : List Nat := [80, 113, 284, 338, 1540]
def w338 := cup quick s338
def rL338 := rR336 &&& wide w338
def rR338 := rR336 ^^^ rL338
def mR338 := mR336 &&& w338
def t339 := load 28 0xd8000007005004603002811860d06000000411a0a9c010700e50c800000001100a108583302350c0000000031008e03883000e50b8a800000485a102859a1085d030b000000252908105021001d030800000000019214000500140a090000002a8a9898001400650089800000000144940005000c078000042198a92a885871803608870000002b0b2a08822296250308000000252908105021001d078000000000048618013000640000000000108908021001800506800000000004471251010284008000000000024a19018000640580000000411a0a9c0118806505000000001100620528428425048000000031008e03883000e50402800000454a6621004682e5038000000042022403041540ad0300000000108021001801000d0000000000180014010006000d0200000000000298a80005001c0180000000239158c04045058d010000000042a409a8821888450080000000108021001801000d000000000021004a0420030015
private theorem p339 : valid t339 rL338 mR336 := by decide +kernel
def t340 := load 100 0x31800000001100620528428425310a00000028003302300e006530a480000030211310b1070c45302a00000035002243942d40d52fae800000600470c29a8000a5002f0000000004808522289084000000000000048405222510142e2c800000290205108095052d002d80000048ca0228c9a808cd002d00000000040028012500a4000000000000048a40928000a42c2b00000000040028012500a4002b80000003308a12824090151700000000108021001801000d2a8000000000028020a12580a40000000000052886244121200d29a800000048ca0228c9a808cd10a9000000000485aaa108022410a880000034210108982600650b80000000452a8a90109108ad27a580000026211018b189889d2726000000290205108095052d0026a924404094084016004007000049120204a04200a0030027148000042198a92a8858718036250000000000045228ca100424118000000000044e1211080224241680000031011a1191188c0d239f0000000003324321400054232200000060021015505204252280000000180014010006000d0000000000140050038030007521a0800000000130902030000c21000000002822502001308015000000000032a90103100e00252000000000000449110022000c1f8000000021004a0420030015000000000000038019204200641e9880000000048920205001841e1b00000000048405222510141d9c80000000048611002201041d0000000000028018b005001c00000000002800c888408084051c00000000000130902030000c1b80000000000144940005000c000000000000019214000500141a80000000290205108095052d1a1980000027010219918d08d50000000000000298a80005001c190000000026211018b189889d00000000004a528000a005000d1800000000294b4605020690e5178000000000019214000500141700000000180014010006000d00000000004353020310070025160f80000031230210b1070c451593000000485a102859a1085d15140000000005292291800064001480000008a832228105200d000000000012820088608a85251380000000342101089826006500000001b01002488908200046128000000036a388c08401140512000000003421010898260065119100000000028024a08a00a410000000001089080210018005108000000060021015505204251000000000108021001801000d0000000000180014010006000d0f000000003123101191188c0d0e800000001080a508d095085d0e0c80000000052922918000640d8000000010890802100180050d0000000021004a0420030015000000000000028024880a00540c0000000000024510802100840b8b000000000270a101250424000000040028118481000200060a8000000000028122495400a4000000000014b227010a40a23509838000000004d0a8005504ac0906800000294b4605020690e508800000000004a9140105006408000000000004a921006200740780000000108908021001800507000004002811848100020006000000000010306202800a002d060500000020e180153151851d058000000043a198a04086098d008000000007040e21521000e504800005521401004c64d0c526040000000027010219918d08d50080000000411a0a9c0118806503000000004604aa40d405811d02800000002040c888c898889d020180000020e180153151851d00800000004331872008908875010000049743829899511a00c60080000000000449110022000c000000000021004a0420030015
private theorem p340 : valid t340 rR338 mR338 := by decide +kernel
def t338 := Tree.branch s338 t339 t340
private theorem p338 : valid t338 rR336 mR336 := splice (by decide +kernel) p339 p340
def t336 := Tree.branch s336 t337 t338
private theorem p336 : valid t336 rL335 mR297 := splice (by decide +kernel) p337 p338
def s341 : List Nat := [70, 102, 267, 322, 544]
def w341 := cup quick s341
def rL341 := rR335 &&& wide w341
def rR341 := rR335 ^^^ rL341
def mR341 := mR335 &&& w341
def t342 := load 34 0x1083800000462062223123118510000000002040c888c898889d0f868000000150114074061c050f090000003020a908e03882850e8a800000190189350449400d0e0c8000000002909589400054000d80020044214480800100060d00000000108021001801000d000000000021004a04200300150c00000000108021001801000d0b8000000021004a04200300150b0000000000028018b005001c0000000000489910106022002d0a000000002a8a989800140065098000000038020210208e00550780000000108021001801000d088000000022b14740084884750800000000000548b0208e028407800000004c510104002800c5070000000021004a04200300150000000000000298a80005001c060000000034203042b429c09d058000000000038024483a00540500000000294b4605020690e504800000001089080210018005040000000000038035980a001c00000000003021c406200600550300000000485a102859a1085d02800000000003460a80955014020000000000025291813503940180000000000122184d911104010000000020211810210106250080000000108908021001800500000004002811848100020006
private theorem p342 : valid t342 rL341 mR335 := by decide +kernel
def s343 : List Nat := [112, 582, 774, 2562, 2690]
def w343 := cup quick s343
def rL343 := rR341 &&& wide w343
def rR343 := rR341 ^^^ rL343
def mR343 := mR341 &&& w343
def s344 : List Nat := [99, 554, 1123, 1280, 2147]
def w344 := cup quick s344
def rL344 := rL343 &&& wide w344
def rR344 := rL343 ^^^ rL344
def mR344 := mR341 &&& w344
def t345 := load 91 0x2d0000000028003302300e00652c9a8000000003460a809550142c1f800000382380b801c1018d2ba90000003880064c546546152b00000000465408b022a0200d0c2a800000600470c29a8000a52a00000000108021001801000d298000000020205105000300150000000000000585280051005428a600000028cca54080858355280000000000026610306200541627800000000245108021008416272291400448440408600407268000000000024890203002640000000000108908021001800525a500000035002243942d40d51e00000000000452140029005424a18000000004452249800054242280000049a4492a493180a5238000000000025111002200042300000000108021001801000d000000000000026610306200542200000000000144940005000c20000000006002101550520425210000022e226147146925011620800000000005491801060054200000000010890802100180051b00000000180014010006000d1f0000000046206222312311851e9c80000000033243214000541e1d80000000024a11009082241b0000000021004a04200300151d0000040028118481000200061b00000000000371280006000c1c000000002a633108123417051b800000002c610208003001451b00000000108908021001800500000000003021c406200600551a0f800000620e00a82a42854519918000000004a51030a100641915800000454a6621004682e51880000000000630b1002200e418170000004c510104002800c51780000000180014010006000d000000000010807002700e0065168000000034210108982600651600000000108021001801000d0000000000180014010006000d150000000000042e2100220184148000000031008e03883000e514000000002c61020800300145139280000000048a40928000a40013000000000450182244808c00000000000004808522289084120000000000028018b005001c0680000000108908021001800511000000001c017091a10b007510800000002b0b2a0882229625100000000000048618013000640c0000000063238004682b00650f0900000024a45602150a11350e800000005014700a101100650e0b800000382380b801c1018d0d8000000000062a31004200e40d0000000000024a1101000224000c800200140c5200800100060c0000040028118481000200060000000000108021001801000d0b0000000046206222312311850a800000000002101a484200140a0000000010890802100180050980000000180014010006000d000000000030203000a0070055088380000034203042b429c09d08000000000000624392229184078000000038006204202200550705000000000224a05108021406860000005014700a10110065000000000021004a042003001505800004641b11a507086e0c06000000000043530203100700250480000000000144940005000c04000000005014700a101100650000000400281184810002000603000000000002209921010304028000000000054898002880a40200000000600470c29a8000a5018000000043a2149c015886250100000100221432004000800600800000000003b2380006005400000000003022a806200a0055
private theorem p345 : valid t345 rL344 mR341 := by decide +kernel
def t346 := load 32 0xf80000000000431b0211802240f0880000030210b1071010c450e8000000031008e03883000e50e0a000000382380b801c1018d0d0d8000004c510104002800c50d0c80000000014910102882840000000000180014010006000d0a8c0000002a8a9898001400650b8b0000000002489020300264000000000010890802100180050a80000000489910106022002d0000000000108021001801000d098000000026211018b189889d0900000000108021001801000d000000000028002302202100e508040000006215011819010385078000000031008e03883000e5070680000000024510802100840580000000180014010006000d060500010042222900400080060580000000000180144806005400000000003022101c0110005504800000004c510104002800c50080000400281184810002000603800000003021431231010385030000000031008e03883000e502818000004c510104002800c50200000000180014010006000d00000000000002661030620054010000000000048618013000640080000000108021001801000d00000000003021c40620060055
private theorem p346 : valid t346 rR344 mR344 := by decide +kernel
def t344 := Tree.branch s344 t345 t346
private theorem p344 : valid t344 rL343 mR341 := splice (by decide +kernel) p345 p346
def t347 := load 91 0x2d0000000028003302300e00652c9f80000020e180153151851d2c298000005014700a101100652b8000000031005002100e00650a2b00000000040028012500a42a2a800000000144940005000c2a0000000000022490110002840000000000202051050003001529268000000003460a8095501428a7800000000292140100005428000000003022101c01100055000000000021005204201801052700000000000144940005000c0c8000000028025020000a003526238000000004a51030a1006425a480000038030209884a047508a500000000048a140045005408800000000002921401000054240000042198a92a88587180360f80000000000015385091b80423210000000004840522251014228000000031005002100e006522000004002811848100020006218000000000028012600a005400000000003022101c0110005520800000003020a908e0388285200000000043318720089088750000000000464acb2020c000a51f158000000003460a809550141e9b8000004c534600654122351e0000000000026610306200541d9d0002642004910250400086000000000014006605004202051c9c0000000002921401000054000000000028025020000a00350f8e80000000048a40928000a41b1900000035002243942d40d51a9a0000000002921401000054038000000028025020000a00351980000000000144940005000c0080000000202051050003001518188000002a633108123417051817000000000270a101250424178000000000026610306200540a000000002c61020800300145168000000027010219918d08d5160000000000028018b005001c0c800002d02001250910400086150c0000000000a1331091b10414920000002a6331081234170514000000000001711010a8015413930000004c510104002800c50000000000180014010006000d1280000000000192140005001400000000000002511100220004118e0000002a8a989800140065111080000000028822494281140a00000000468c053021c01015100f00000000040028012500a40f80000000468c053021c01015000000000010890802100180050e8000000050910710107000e50880000000000144940005000c0d8000000043932a02250920750d0000000000021016484200240c80000000108908021001800500000000003021c406200600550b8800000035002243942d40d50b000000005014700a101100650a8000000031005002100e00650a0980000000040028012500a40000000000108021001801000d0889000000000144940005000c088000000000048a1400450054000000000021004a04200300150783000000485850445d21405d07050000004c510104002800c5068000000060054150808702150600000000180014010006000d05800000003022101c01100055000000000010807002700e0065048000000000048618013000640400000000000091880e4960440380000000108021001801000d000000000000026610306200540280000000000548b0208e02840200000000000224a4e08840d4018000000034210108982600650100000000000224901100028400800004a440024a026080010600000000003022a806200a0055
private theorem p347 : valid t347 rR343 mR343 := by decide +kernel
def t343 := Tree.branch s343 t344 t347
private theorem p343 : valid t343 rR341 mR341 := splice (by decide +kernel) p344 p347
def t341 := Tree.branch s341 t342 t343
private theorem p341 : valid t341 rR335 mR335 := splice (by decide +kernel) p342 p343
def t335 := Tree.branch s335 t336 t341
private theorem p335 : valid t335 rR297 mR297 := splice (by decide +kernel) p336 p341
def t297 := Tree.branch s297 t298 t335
private theorem p297 : valid t297 rL296 mR294 := splice (by decide +kernel) p298 p335
def s348 : List Nat := [560, 80, 96, 140, 160, 224]
def w348 := cup quick s348
def rL348 := rR296 &&& wide w348
def rR348 := rR296 ^^^ rL348
def mR348 := mR296 &&& w348
def t349 := load 0 0x0
private theorem p349 : valid t349 rL348 mR296 := by decide +kernel
def s350 : List Nat := [560, 582, 2118, 322, 1346]
def w350 := cup quick s350
def rL350 := rR348 &&& wide w350
def rR350 := rR348 ^^^ rL350
def mR350 := mR348 &&& w350
def s351 : List Nat := [129, 133, 141, 385, 2056]
def w351 := cup quick s351
def rL351 := rL350 &&& wide w351
def rR351 := rL350 ^^^ rL351
def mR351 := mR348 &&& w351
def t352 := load 48 0x178a000000302282943123038517128000001c017091a10b00751680000000110062052842842516000000003800620548390055158000000000029095894000541500000000000130902030000c131480000024090809109883251314000000000490c06140028c059380000020a440025066030d130000000048a1401010090085000000000021004a0420030015120e000000431a80231915031d118000000011006205284284251110000000460062418a0a207510800000002a8a9898001400650a8000000010890802100180050f8000000058a55122021251150f00000000180014010006000d0e8000054534a050022006004600000000003021c406200600550d8000000000044931003302140d0000000000028012600a00540c8000000000050117141187040c0000000035002243942d40d5058b800630b2208905002880a60b00000000108021001801000d0a8000000021004a0420030015000000000030203000a0070055098000000000044a9709030704090000000000044e28002300e408830000002b0b2a0882229625080000000011006205284284250780000000011b30880840d48507050000002c610208003001450686000000450183128090805500000000003022a806200a005505800000002051c011310500550000000000108908021001800504800000004c510104002800c50084000000245420400804804503800001cc1c21c00b10aa86360000000000180014010006000d028000000019916a1020a9047502000000000004a918191806240180000630b2208905002880a6010000000044842c288199805500800000000004d2109101028400000000003022101c01100055
private theorem p352 : valid t352 rL351 mR348 := by decide +kernel
def s353 : List Nat := [168, 1157, 1285, 3073, 3137]
def w353 := cup quick s353
def rL353 := rR351 &&& wide w353
def rR353 := rR351 ^^^ rL353
def mR353 := mR351 &&& w353
def s354 : List Nat := [392, 526, 534, 550, 1540]
def w354 := cup quick s354
def rL354 := rL353 &&& wide w354
def rR354 := rL353 ^^^ rL354
def mR354 := mR351 &&& w354
def s355 : List Nat := [896, 2060, 2062, 34, 42]
def w355 := cup quick s355
def rL355 := rL354 &&& wide w355
def rR355 := rL354 ^^^ rL355
def mR355 := mR351 &&& w355
def t356 := load 43 0x1505800000000294a85a800064148c8000003022829431230385140000000000029498010300e413800000001400660500420205130f8000002c61020800300145129180000020211a11007000e512000000001089080210018005080000000020205105000300151100000000411a0a9c0118806510800000001089080210018005100000000030203000a0070055000000000000048920205001840f00000000411a0a9c011880650e8000000000052922918000640e0d800630b2208905002880a6000000000010890802100180050d00000000108908021001800509800000000002101a484200140c0000000000030218710303040b8000000000023550118303840b000000005011131071020c450a87800000485850445d21405d0a09000000000192140005001409800004002811848100020006000000000030203000a00700550880000000489910106022002d0800000000108908021001800500000000000003b2380006005407000000006244a11c405101150680000400281184810002000606000000000001921400050014000000054534a0500220060046050000000054150118312303850480000000185c400588448155040000000022052a30a5115055038000000038005601200a00750300000000000424a8014400a4028180000000044712510102840200000000180014010006000d00000000003021c40620060055010000000000019214000500140080000464c011d210801101060000000000180014010006000d
private theorem p356 : valid t356 rL355 mR351 := by decide +kernel
def t357 := load 96 0x2f8980000050140118318203852f1a80000000006264602760442ea880000000028018480a00542e0000000000018490210003042dab80020044214480800100062d2c80000000044a3021c000a4000000000000018014480600542c0000000048d18518102300a500000000000006aa18000500142b29800000000192140005001403aa80000000046530218203842a00000000181a20a9004a011500000000005b19810620060015290000000000033243214000540380000000000644a8288c5014282000000000042628000a005427a400000000054898002880a42726000000000486180130006403a6800000193427008c80c2350680000000485850445d21405d25800000002a8a9898001400652500000000108021001801000d248000000021004a0420030015000000000011002300e00a005523a20000002a8a98980014006523000000000003802989c000a42280000000108021001801000d00000000000004512800c000a4218000000048142518192600a5210000000000019214000500142080000000180014010006000d000000000024498012a891000d1f8000000010862a322680e40d1f1c80000000054898002880a41e80000000108021001801000d1e00000000180014010006000d1d8000000021004a04200300151d0000000000044f1800050014000000000014006605004202051c00000000431a80231915031d1b8000000000048618013000641b00000000108021001801000d000000018106202302202100a61a0e00000000019518000e0074198f80000062238004682b0065191200000000042628000a005418800000000004469c010200e418170000002a8a98980014006517800000001089080210018005000000000060040021020004251694000000252908105021001d0396000000000449110022000c1580000000180014010006000d0015000000000424a8014400a4148000000028025020000a0035000000000000042e21002201841380000000000192140005001413128004002811848100020006000000000000028023192800640380000000000130902030000c118000000019916a1020a904751110800000390c6880a286b80d06800000000002801cc88600741000000000193427040c10c075038000000000020a1b110103840f00000000485a102859a1085d0e800000000002871261020304068000000031005002100e00650d8c000000485850445d21405d0d0000000000048a38005500740c8000000030203000a0070055068000000000048618013000640b80000233212c8a491140052e0b0000000063238004682b00650a80000000000130902030000c0a00000630b2208905002880a6000000000000028018b005001c09000000005011831231020385088300000044aa101889230275080500000000028025290300e4078000000038005601200a007507000000002c6102080030014506860000002882242101818275000000000010890802100180050580000200140c5200800100060000000000302131846005000d04800000000000626460276044040000000000024510802100840380000000189c044b202d0c8d000000000021004a0420030015028000000000068887002e302402000000000003324321400054018000000028003302300e0065008100000048142518192600a5008000022e22614714692501160000000000180014010006000d
private theorem p357 : valid t357 rR355 mR355 := by decide +kernel
def t355 := Tree.branch s355 t356 t357
private theorem p355 : valid t355 rL354 mR351 := splice (by decide +kernel) p356 p357
def t358 := load 97 0x301200000028003302300e00652fa080000000038a38004680a42f298000002a8a9898001400652eac8000001c206222282211852e2d8000000002921401000054000000000021005204201801050a2d00000000045214002900540480000000294b4605020690e52c2a000000382380b801c1018d2bab0000000002921401000054000000000021004a04200300151eaac9120204a04200a00300271d00000000000144940005000c18800000003021831431230385292680000020e180153151851d2880000000000440158183015427a80000000002921401000054278000000000048a140045005427000000002020510500030015000000018106202302202100a62600000000000186180006002c25a380000030218314312303852500000000252908105021001d24a400000000040028012500a4000000000000012611008602240000000000600470c29a8000a5230000000062230214290203852280000000000144940005000c22218000000004492100420014000000000000044f18000500142100000285a06928925440046e0000000000487151940028001d2016800000680b0214312303851f9c00000048c84244cd2840cd1f1c80000038030209884a04751e9e000000489910106022002d0000000000108021001801000d049d8000002c610208003001451d00000000000192140005001400000004002811848100020006030000000020e180153151851d1b8000000038005601200a00751b19800000485850445d21405d1a9a00000000019214000500140000000000180014010006000d0480000000489910106022002d19180000002a8a9898001400650a18800000000144940005000c048049120204a04200a0030027178000000019916a1020a90475170000000000040028012500a400000000000004b210802100041600000000382380b801c1018d159400000020e180153151851d150000000000029214010000541480000000202051050003001500000000000003b23800060054138000000000029095894000541300000000000449110022000c128000000030208a06a0500075000000020044214480800100061188000000000294a85a80006411000000000000624392229184108d8000000004914422040294100e80000048ca0228c9a808cd028f80000035002243942d40d50f00000000489910106022002d000000054534a05002200600460e0049120204a04200a003002700800000002a8a9898001400650d0980000000038a38004680a40c8000000058110205282500550c0b0001004222290040008006000b800000600470c29a8000a50000000000454a6621004682e50a80000000000144940005000c0a000000000002511100220004000000000020205105000300150900000000000491239108052c0880000400281184810002000602800000000004911401090054078000000054150118312303850704000000600470c29a8000a5068000000062238004682b006506050000004c510104002800c500058000001304008450518895000000000027010219918d08d5048000000020e180153151851d000000000010890802100180050382000446c05930926280085e030000042b409a5124a180089e02800000001089080210018005000000000030203000a0070055018000000020e180153151851d0100000000000294a80122005400800002d02001250910400086000000000000062b3020300014
private theorem p358 : valid t358 rR354 mR354 := by decide +kernel
def t354 := Tree.branch s354 t355 t358
private theorem p354 : valid t354 rL353 mR351 := splice (by decide +kernel) p355 p358
def s359 : List Nat := [28, 526, 896, 1045, 2083]
def w359 := cup quick s359
def rL359 := rR353 &&& wide w359
def rR359 := rR353 ^^^ rL359
def mR359 := mR353 &&& w359
def t360 := load 107 0x351e0000000004d0a8005504ac34ab0000000005514058c430243430800000485850445d21405d33b28000004c510104002800c53300000000180014010006000d0e0000000030203000a00700552fb200000000024890203002643180000000489910106022002d310000000034d300552021005500000000003021c40620060055302e000000454a6621004682e52faf000000489910106022002d0a8000000010890802100180052e800000002a8a989800140065120000000010890802100180052d8000000000024510802100842d2c800000600470c29a8000a52b80000000180014010006000d2c00000000431a80231915031d2b8000040028118481000200060c800000003021c406200600552aa080000000024219882150842a260000002a8a98980014006529a700000020211a11007000e5292880000000029214010000540c8000000028025020000a003514a8000593684650d3162230062780000000000144940005000c0c800000002020510500030015268049120204a04200a003002724800000004b117010306a006525a28000004c53460065412235250000000020211a11007000e524a449120204a04200a00300270c800000001089080210018005238000000000048a1400488054230000000021004a042003001500000000000003b238000600542200000000454a6621004682e52180000000489910106022002d210000000020211a11007000e5078000000010890802100180052000000000431a80231915031d1f800000000005113c91c000a41f000000002a8a9898001400651e800000001089080210018005000000000000038035980a001c1d8380000000035228000e00741d1400000000028024880a00541c9900000000033231004a82241c0000000020211a11007000e51b1b8000002a8a9898001400651b1a80000026211018b189889d1680000000108021001801000d1a000000004c8b50810d482385001980020044214480800100060000000200140c52008001000618800000000150114074061c0518160000004c8b50810d482385178000000031008e03883000e50017000200442144808001000616800000001089080210018005000000000028025020000a003515800000002a8a989800140065150000000000053138002b006414800000001089080210018005000000000021004a0420030015138000000028003302300e0065130980000000062a23294000a4129000000020e180153151851d1211800200140c520080010006008000000030203000a00700550a91000264200491025040008610800000002a4cd34010c001150000000593684650d3162230060f8c000000000130902030000c0f0d80000000019214000500140e8000000021004a04200300150e0000000000062b302030001400000000003022101c011000550d0000000000059214004000540c800000002a4cd34010c00115000000000030203000a00700550b800000003880064c546546150b00000000108021001801000d0a8000000021004a04200300150a0000000030203000a007005500000000000002661030620054090700000034203042b429c09d0880000000000292140100005408000000001c017091a10b0075078000000021004a0420030015000000000000062b3020300014068000000007040e21521000e5060000000000062628019900540580000000292c4a805481442d0500000000180014010006000d048000000021004a0420030015040000000000062b30203000140000000000650a81a021020065030000000000028a9c010e0074028000000044aa101889230275020000000062238004682b006501800000002a8a98980014006501000000001089080210018005008000000028025020000a003500000000003022a806200a0055
private theorem p360 : valid t360 rL359 mR353 := by decide +kernel
def t361 := load 49 0x180b80000038030209502602ad179500000047080a468d44460d0f970000004c510104002800c50f968000000001921400050014160000000010890802100180051580000000180014010006000d00000000005484c0aa8030810d1493000000294b4605020690e50f94000000252908105021001d0f9380000000024510802100840f800000004c510104002800c512910000003880064c546546150c1200000000022490110002841180000000108021001801000d0c00000000000435a80005000c108f000000600470c29a8000a50f9000000000019214000500140f8000000000048610104002840000000000180014010006000d0e8d00000019916a1020a904750e00000000108021001801000d0d8000000021004a0420030015000000000000052a21003202140c8000000000044712510102840c0000000000024a1901800064000000000020205105000300150b0a00000048ca0228c9a808cd060a8000002c6102080030014509080000004c510104002800c50987800000485a102859a1085d090880000000014910102882840280000000180014010006000d06080000002c61020800300145060000000026211018b189889d070200000021006a03a02e02b506850000002a8a989800140065060580000047080a468d44460d0280000000108021001801000d0400000000000144940005000c048000000034203042b429c09d04038000000002921401000054028000000021004a0420030015030049120204a04200a003002702800000001089080210018005000000000030203000a0070055018000000024a2961010aa033501000000000002101a484200140080000000380062054839005500000001b01002488908200046
private theorem p361 : valid t361 rR359 mR359 := by decide +kernel
def t359 := Tree.branch s359 t360 t361
private theorem p359 : valid t359 rR353 mR353 := splice (by decide +kernel) p360 p361
def t353 := Tree.branch s353 t354 t359
private theorem p353 : valid t353 rR351 mR351 := splice (by decide +kernel) p354 p359
def t351 := Tree.branch s351 t352 t353
private theorem p351 : valid t351 rL350 mR348 := splice (by decide +kernel) p352 p353
def s362 : List Nat := [14, 28, 768, 810]
def w362 := cup quick s362
def rL362 := rR350 &&& wide w362
def rR362 := rR350 ^^^ rL362
def mR362 := mR350 &&& w362
def s363 : List Nat := [28, 526, 896, 1045, 2083]
def w363 := cup quick s363
def rL363 := rL362 &&& wide w363
def rR363 := rL362 ^^^ rL363
def mR363 := mR350 &&& w363
def t364 := load 97 0x300a00000031021511a1188c0d2f9d80000028003302300e00652f0000000020210210103800752eab80000020e180153151851d202e000000485a102859a1085d2dad000000000128901028000c0023800630b2208905002880a618ac80000047080a468d44460d202c0000002a63310812341705238000000000045214002900542b2880000026211018b189889d18aa800000600470c29a8000a523aa000000000128901028000c298049120204a04200a003002729000000001089080210018005000000000000062b302030001428000000001100a1085833023527a6000000485a102859a1085d21a7000000000245108021008420268000002a8a9898001400652180000000000447125101028425a30000004c8b50810d482385202549120204a04200a003002724a400000000048a10810002141800000000202051050003001523800000004d24471930210055180000000021004a042003001522a100000048c84244cd2840cd20220000002a8a989800140065218000000000024510802100841800000000180014010006000d209f80000000045228ca10042420000000002c610208003001451800000000108021001801000d1f000000002b0b2a08822296251e8000000000019214000500141e00000000180014010006000d00000000000003b238000600541d1100000000038010b04480a41c97800000485a102859a1085d1c19800000000589302050042c1b9b00000034203042b429c09d0000000000108021001801000d1a800000002a8a989800140065001a0000000004302821290054000000000060e24c99803a008d190000000000020a1b11010384188000000043932a022509207518000000001089080210018005000000000030203000a00700551715000000454a6621004682e5168000000038030209884a0475160000000010102800c0080045001580000035002243942d40d50000000000489910106022002d148000000038030209884a0475141280000000044712510102840213800285a06928925440046e130000044048a4911c4180844e0000000000480c48a81a4a00651200000000431a80231915031d118000000010102800c008004500000000002a8a989800140065108000000038030209884a0475100000000000e10a8060051c050f8d8000002b0b2a08822296250f000000004c510104002800c50e8000000020209887002200e5000e0000005c1590e28605400d000000000000014910203083040d0b80000000044712510102840c8000000000038018e03000740c000000000001261100860224000000000021004a04200300150b00000000431a80231915031d0a80000000000251102030004400000000000002451080210084098000000000006252a04ad08409000000000150114074061c050880000000542302223202054508050000002a8a98980014006507868000004331872008908875000700000028822421018182750000000000031844c5020a40150600000000454a6621004682e50005800000452a8a90109108ad00000000006312d0a98a329085048180000000033243214000540403000000000280231928006403800000002421841100898205000000000028025020000a0035028000000000042e1c918000a4020000000028822421018182750000000000180014010006000d010000000020e180153151851d0080000000454a6621004682e500000000001089080210018005
private theorem p364 : valid t364 rL363 mR350 := by decide +kernel
def t365 := load 82 0x2880000000202102101038007528178000003800620548390055278000000010806204682b0235272580000026211018b189889d092680000000048a40928000a42600000000108021001801000d158000000000028018b005001c252380000028cca5408085835519a48000004c510104002800c509240000000002489020300264118000000000019214000500142321800000600470c29a8000a519a2800000000486101040028402a20000000003324321400054198000000000019214000500142120000000000270a10125042419a08000004c510104002800c51980000000452a8a90109108ad1f9a800000000186180006002c1f1d00000000044921004200141e9e0000000001251091080214000000000000018012600600541d80000000000128901028000c000000000000029998000500141c9c0000000003324321400054000000000000020218485004041b800000000001921400050014001b000285a06928925440046e00000000002b0b2a08822296251a190000002a6331081234170519800000004c510104002800c50000000000180014010006000d18800000002a8a989800140065180049120204a04200a003002700000000001089080210018005170e80000054050104e025031d16950000003880064c54654615160000000014006605004202051580000000108021001801000d000000000060040021020004251493800000000332432140005414000000001800a508808102051000000000180014010006000d13110000004c8b50810d48238512800000001400660500420205001200026420049102504000861180000000108908021001800500000004002811848100020006108000000020e180153151851d100f800000000144940005000c000000000021004a04200300150f000002d020012509104000860000000000000280236805000c0e0b000000431a80231915031d0d800000001800c509188e05050d0c8000004c510104002800c50080000000180014010006000d0c0000000000019214000500140b80000000000251110022000400000000000003b238000600540a8500000038030209884a04750a070000001c40951384094015098000000000044a2020500184090880000019916a1020a904750000000000108021001801000d08000000004aa2b11400520b150780000000180014010006000d000000000020746414407400650680000000433187200890887505860000002a8a989800140065058000000020e180153151851d0000000000288224210181827504820000003020a908e038828504000000002b0b2a088222962503830000004c61d0a200320d0d000000000000019218012200640280000000452a8a90109108ad00000000000002511100220004018000000020e180153151851d010000044048a4911c4180844e0080000000000144940005000c000000000030203000a0070055
private theorem p365 : valid t365 rR363 mR363 := by decide +kernel
def t363 := Tree.branch s363 t364 t365
private theorem p363 : valid t363 rL362 mR350 := splice (by decide +kernel) p364 p365
def s366 : List Nat := [14, 96, 796, 1792]
def w366 := cup quick s366
def rL366 := rR362 &&& wide w366
def rR366 := rR362 ^^^ rL366
def mR366 := mR362 &&& w366
def t367 := load 95 0x2f10000000000294a8012200542ea10000005011131071020c452e2980000000006252a04ad0842dac8000002a8a989800140065002d000200140c5200800100062a00000000108021001801000d2c0000000052a18c11021001152b80000000108021001801000d2b00000000180014010006000d002a80000028225020013080152a00000000000295122110021400000000006004002102000425292700000019916a1020a90475262880000031008e03883000e52800000000000684b020300234278000000010890802100180050000000400281184810002000626a500000026211018b189889d260000000031008e03883000e525800000001089080210018005000000000028025020000a003524a300000020e180153151851d2400000000000630b1002200e423800000001089080210018005000000000028822421018182752280000458c48a8aa89a4a00662200000000000465302182038421800000001089080210018005008000000021004a042003001520800000002021021010380075201c80000019916a1020a904751f8000000007040e11891000e51f1e00000000033231004a82241e80000000108021001801000d00000000002100520420180105109d80000000053138002b00641d0000000031008e03883000e5000000020044214480800100061c1780000000055095891004241b8000000007040e11891000e51b000000005508460a162002251a990000004c510104002800c5001a000400180a89010002000600198004c840012604a08001060b000000000002511100220004189800000045629510808a09550b00000000180014010006000d14000000000005292291800064171380000020e180153151851d16950000000002665084150a14009600020044214480800100061580000630b2208905002880a600000000001089080210018005148000000000062638002b006414000000001c017091a10b00750b000000001089080210018005131200000026211018b189889d12800000000002665084150a1400800002004421448080010006118000000027010219918d08d5110000000063238004682b0065108000000011a10e10207000e50b00000000108021001801000d0f8000000068092310310203850f0300000000000e54604ad4040e898000004c534600654122350e0d00000000049104504420240d880002642004910250400086000000000000026610306200540c8000000040030202802500750c0a8000002a49080680089c0d000b80020044214480800100060b000000000004b21080210004000000000021004a04200300150a000000000002921401000054038000000021004a0420030015090780000000052922918000640880000000000125211210040c0388000264200491025040008603800002d0200125091040008607050000000003324321400054068000000000024a190180006406000000004003020280250075058000000021004a042003001500000000003022101c0110005504800000002a8a989800140065040000000020a20218711182150380000200442144808001000600000000003021c40620060055028000000026211018b189889d02000000001c40951384094015018000000046006241510610ad0100000000108908021001800500800004002811848100020006000000000030203000a0070055
private theorem p367 : valid t367 rL366 mR362 := by decide +kernel
def s368 : List Nat := [14, 74, 80, 1540, 2048]
def w368 := cup quick s368
def rL368 := rR366 &&& wide w368
def rR368 := rR366 ^^^ rL368
def mR368 := mR366 &&& w368
def t369 := load 36 0x1188800000294b4605020690e5110c0000005011131071020c45108e80000030208a06a050007505100000002c61020800300145060f8000004c510104002800c50f000000000002451080210084000000040028118481000200060e0d80000026211018b189889d028000000010890802100180050d0000064748a44a44212800160c800000003800620548390055000000000000025111002200040b8a80000027010219918d08d50b0180000030221290b1070c450280000000108021001801000d0a00000000000447125101028409800000003022a806200a005509000004002811848100020006028000000036711102100e0025080000000048c84244cd2840cd07848000005011131071020c45070000000031008e05505000e506068000004c510104002800c5060580000000019214000500140000000000180014010006000d0500000000489910106022002d0000000000108021001801000d040200000019916a1020a90475038000000011a11902800a00750300000000108021001801000d02800000003021c40620060055000000000030203000a0070055018000000020e180153151851d010000000031230210b1070c450080000000108021001801000d000000000000062b3020300014
private theorem p369 : valid t369 rL368 mR366 := by decide +kernel
def t370 := load 59 0x1d1a00000000028712610203040b9c80000000040028012500a40b9c00000000028122495400a41b9b000000000144940005000c030000040028118481000200061a800004641b11a507086e0c0602800000001089080210018005199580000048c84244cd2840cd19188000004c510104002800c50800000000180014010006000d1800000000108021001801000d1780000000180014010006000d170000000030203000a007005516800000003022101c01100055001600000022006a030022040500000000001800ae8060050015150f8000002a8a9898001400651493000000000144940005000c0794000630b2208905002880a613800000003021c40620060055118000000030203000a007005512910000000002921401000054120000000030203000a007005511800000003022101c01100055000000000060040021020004251090000000240a90c42c910055080000000021008905204200350380000000000128901028000c0f0b00000035002243942d40d50e8d000630b2208905002880a6098e0000000001251091080214098d80000000048a1400450054098000000043318720089088750c8c000384531525310b0e6006098000000010890802100180050b8049120204a04200a00300270300000000108021001801000d0a8700000020e180153151851d0a0900000000045214002900540983800630b2208905002880a600000000003021c40620060055088000000019a4388054844385080000000028025020000a0035078000000030203000a007005500000000003022101c01100055068000000000042e210022018406048000004c510104002800c50505c9120204a04200a0030027050000000000040028012500a40300000000180014010006000d040000000000048a10810002140382000000489910106022002d030000000021004a042003001502800000003021c40620060055000000000030203000a00700550180000458c48a8aa89a4a0066010000000021004a0420030015008000000000062b302030001400000000003022a806200a0055
private theorem p370 : valid t370 rR368 mR368 := by decide +kernel
def t368 := Tree.branch s368 t369 t370
private theorem p368 : valid t368 rR366 mR366 := splice (by decide +kernel) p369 p370
def t366 := Tree.branch s366 t367 t368
private theorem p366 : valid t366 rR362 mR362 := splice (by decide +kernel) p367 p368
def t362 := Tree.branch s362 t363 t366
private theorem p362 : valid t362 rR350 mR350 := splice (by decide +kernel) p363 p366
def t350 := Tree.branch s350 t351 t362
private theorem p350 : valid t350 rR348 mR348 := splice (by decide +kernel) p351 p362
def t348 := Tree.branch s348 t349 t350
private theorem p348 : valid t348 rR296 mR296 := splice (by decide +kernel) p349 p350
def t296 := Tree.branch s296 t297 t348
private theorem p296 : valid t296 rR294 mR294 := splice (by decide +kernel) p297 p348
def t294 := Tree.branch s294 t295 t296
private theorem p294 : valid t294 rR292 mR292 := splice (by decide +kernel) p295 p296
def t292 := Tree.branch s292 t293 t294
private theorem p292 : valid t292 rR230 mR230 := splice (by decide +kernel) p293 p294
def t230 := Tree.branch s230 t231 t292
private theorem p230 : valid t230 rR0 mR0 := splice (by decide +kernel) p231 p292
def t0 := Tree.branch s0 t1 t230
private theorem p0 : valid t0 rootWord universeWord := splice (by decide +kernel) p1 p230
theorem whole : valid t0 rootWord universeWord := p0
end PhaseCut.Literal

namespace PhaseCut.Literal
open PEqualNP.ProofComplexity
theorem lower49 : ¬ ∃ π : List (LinClause (Fin 4 × Fin 3)), IsLinRefutation (PHP 4 3) π ∧ π.length≤48 :=
  physical49 whole
end PhaseCut.Literal
