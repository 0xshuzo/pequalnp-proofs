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
