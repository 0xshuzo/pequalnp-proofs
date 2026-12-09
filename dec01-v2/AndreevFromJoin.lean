import Mathlib

/-!
# De Morgan formulas and leaf size

A de Morgan formula on `n` inputs is a binary tree whose inner nodes are AND or OR and whose
leaves are literals: an input or the negation of an input. Negations sit only at the leaves and
cost nothing; there are no constants, so every formula has at least one leaf. The leaf size is
the number of leaves, counting every occurrence of a literal. This is the usual formula size
measure over the de Morgan basis.

It differs from the circuit size of `Defs/MetaComplexity.lean` in two ways: nothing is shared
(a subformula used twice is written twice), and negations are free.

* `DMFormula n`: the formulas. `DMFormula.eval φ x`: the value at the input `x`.
* `DMFormula.leaves φ`: the number of leaves.
* `HasLeafSize n f s`: some formula with at most `s` leaves computes `f`.
-/

namespace PEqualNP.MetaComplexity

/-- A de Morgan formula on `n` inputs: a literal `lit i b` (the input `i` when `b` is true, its
negation when `b` is false), or the AND or the OR of two formulas. -/
inductive DMFormula (n : ℕ) : Type
  | lit : Fin n → Bool → DMFormula n
  | and : DMFormula n → DMFormula n → DMFormula n
  | or : DMFormula n → DMFormula n → DMFormula n

/-- The value of a formula at the input `x`. -/
def DMFormula.eval {n : ℕ} : DMFormula n → (Fin n → Bool) → Bool
  | DMFormula.lit i b, x => if b then x i else !x i
  | DMFormula.and φ ψ, x => φ.eval x && ψ.eval x
  | DMFormula.or φ ψ, x => φ.eval x || ψ.eval x

/-- The number of leaves of a formula, every occurrence of a literal counted. -/
def DMFormula.leaves {n : ℕ} : DMFormula n → ℕ
  | DMFormula.lit _ _ => 1
  | DMFormula.and φ ψ => φ.leaves + ψ.leaves
  | DMFormula.or φ ψ => φ.leaves + ψ.leaves

/-- `f` is computed by a de Morgan formula with at most `s` leaves. -/
def HasLeafSize (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ φ : DMFormula n, φ.leaves ≤ s ∧ ∀ x : Fin n → Bool, φ.eval x = f x

end PEqualNP.MetaComplexity

open PEqualNP.MetaComplexity

namespace AndreevFloor

inductive Atom (n : ℕ) where
  | fixed (b : Bool)
  | wire (i : Fin n) (sign : Bool)

def atomValue : Atom n → (Fin n → Bool) → Bool
  | .fixed b, _ => b
  | .wire i sign, y => if sign then y i else !y i

inductive Output (n : ℕ) where
  | fixed (b : Bool)
  | form (f : DMFormula n)

def value : Output n → (Fin n → Bool) → Bool
  | .fixed b, _ => b
  | .form f, y => f.eval y

def price : Output n → ℕ
  | .fixed _ => 0
  | .form f => f.leaves

def meet : Output n → Output n → Output n
  | .fixed true, r => r
  | .fixed false, _ => .fixed false
  | l, .fixed true => l
  | _, .fixed false => .fixed false
  | .form l, .form r => .form (.and l r)

def join : Output n → Output n → Output n
  | .fixed false, r => r
  | .fixed true, _ => .fixed true
  | l, .fixed false => l
  | _, .fixed true => .fixed true
  | .form l, .form r => .form (.or l r)

theorem meet_spec (l r : Output n) (y : Fin n → Bool) :
    value (meet l r) y = (value l y && value r y) ∧ price (meet l r) ≤ price l + price r := by
  cases l with
  | fixed b => cases b <;> simp [meet, value, price]
  | form t =>
    cases r with
    | fixed b => cases b <;> simp [meet, value, price]
    | form q => simp [meet, value, price, DMFormula.eval, DMFormula.leaves]

theorem join_spec (l r : Output n) (y : Fin n → Bool) :
    value (join l r) y = (value l y || value r y) ∧ price (join l r) ≤ price l + price r := by
  cases l with
  | fixed b => cases b <;> simp [join, value, price]
  | form t =>
    cases r with
    | fixed b => cases b <;> simp [join, value, price]
    | form q => simp [join, value, price, DMFormula.eval, DMFormula.leaves]

def substitute (σ : Fin n → Atom m) : DMFormula n → Output m
  | .lit i s => match σ i with
    | .fixed b => .fixed (if s then b else !b)
    | .wire j t => .form (.lit j (if s then t else !t))
  | .and l r => meet (substitute σ l) (substitute σ r)
  | .or l r => join (substitute σ l) (substitute σ r)

theorem substitute_spec (σ : Fin n → Atom m) (f : DMFormula n) (y : Fin m → Bool) :
    value (substitute σ f) y = f.eval (fun j => atomValue (σ j) y) ∧
    price (substitute σ f) ≤ f.leaves := by
  induction f with
  | lit i s =>
    cases e : σ i with
    | fixed b => cases s <;> cases b <;> simp [e,substitute,price,value,atomValue,DMFormula.eval,DMFormula.leaves]
    | wire j t => cases s <;> cases t <;> simp [e,substitute,price,value,atomValue,DMFormula.eval,DMFormula.leaves]
  | and l r il ir =>
    obtain ⟨eq,le⟩ := meet_spec (substitute σ l) (substitute σ r) y
    exact ⟨eq.trans (congrArg₂ Bool.and il.1 ir.1),le.trans (Nat.add_le_add il.2 ir.2)⟩
  | or l r il ir =>
    obtain ⟨eq,le⟩ := join_spec (substitute σ l) (substitute σ r) y
    exact ⟨eq.trans (congrArg₂ Bool.or il.1 ir.1),le.trans (Nat.add_le_add il.2 ir.2)⟩

end AndreevFloor

namespace AndreevFloor


variable {D I G : Type*} [Fintype D] [DecidableEq D] [DecidableEq I] [AddCommGroup G]

def fiber (block : D → I) (i : I) : Finset D :=
  Finset.univ.filter (fun d => block d = i)

def address (block : D → I) (x : D → G) (i : I) : G :=
  ∑ d ∈ fiber block i, x d

/-- Only the chosen free coordinate of its own block receives an adjustment. -/
def sectionInput (block : D → I) (pick : I → D) (base : D → G) (target : I → G) (d : D) : G :=
  base d + if d = pick (block d) then target (block d) - address block base (block d) else 0

theorem address_section (block : D → I) (pick : I → D) (hp : ∀ i, block (pick i) = i)
    (base : D → G) (target : I → G) (i : I) :
    address block (sectionInput block pick base target) i = target i := by
  unfold address
  simp only [sectionInput, Finset.sum_add_distrib]
  have delta :
      (∑ d ∈ fiber block i, if d = pick (block d) then
          target (block d) - address block base (block d) else 0) =
        target i - address block base i := by
    calc
      _ = ∑ d ∈ fiber block i, if d = pick i then target i - address block base i else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [(Finset.mem_filter.mp hd).2]
      _ = _ := by simp [fiber, hp]
  rw [delta]
  change address block base i + (target i - address block base i) = target i
  abel

theorem section_preserves_fixed (block : D → I) (pick : I → D)
    (live : D → Prop) (h : ∀ i, live (pick i)) (base : D → G) (target : I → G)
    {d : D} (fixed : ¬live d) :
    sectionInput block pick base target d = base d := by
  have ne : d ≠ pick (block d) := fun eq => fixed (eq.symm ▸ h (block d))
  simp [sectionInput, ne]

end AndreevFloor

namespace AndreevFloor

def encodeBit (b : Bool) : ZMod 2 := if b then 1 else 0
def decodeBit (z : ZMod 2) : Bool := decide (z = 1)

theorem encode_decode : ∀ z : ZMod 2, encodeBit (decodeBit z) = z := by
  unfold encodeBit decodeBit
  decide

theorem decode_encode : ∀ x : Bool, decodeBit (encodeBit x) = x := by
  unfold encodeBit decodeBit
  decide

theorem sign_identity : ∀ (x y : ZMod 2) (b : Bool),
    encodeBit (if x-y=0 then b else !b) = x + (encodeBit b - y) := by
  unfold encodeBit
  decide

def sectionAtom (block : Fin n → Fin m) (pick : Fin m → Fin n) (base : Fin n → ZMod 2)
    (j : Fin n) : Atom m :=
  if j = pick (block j) then .wire (block j) (decide (base j - address block base (block j) = 0))
  else .fixed (decodeBit (base j))

theorem section_atom_eval (block : Fin n → Fin m) (pick : Fin m → Fin n) (base : Fin n → ZMod 2)
    (target : Fin m → Bool) (j : Fin n) :
    encodeBit (atomValue (sectionAtom block pick base j) target) =
    sectionInput block pick base (fun i => encodeBit (target i)) j := by
  by_cases e : j = pick (block j)
  · simp only [sectionAtom,sectionInput,if_pos e,atomValue,decide_eq_true_eq]
    exact sign_identity _ _ _
  · simp only [sectionAtom,sectionInput,if_neg e,atomValue,encode_decode,add_zero]

/-- Every formula correct under this hitting restriction costs at least the hard table. -/
theorem hit_preserves_hardness (block : Fin n → Fin m) (pick : Fin m → Fin n)
    (hp : ∀ i, block (pick i) = i) (live : Fin n → Prop) (hl : ∀ i, live (pick i))
    (base : Fin n → ZMod 2) (target : (Fin m → Bool) → Bool) (K : ℕ)
    (nonconstant : ∃ y z, target y ≠ target z)
    (hard : ∀ t : DMFormula m, (∀ y, t.eval y = target y) → K ≤ t.leaves)
    (f : DMFormula n)
    (fits : ∀ x : Fin n → Bool, (∀ j, ¬live j → x j = decodeBit (base j)) →
      f.eval x = target (fun i => decodeBit (address block (fun j => encodeBit (x j)) i))) :
    K ≤ f.leaves := by
  let σ := sectionAtom block pick base
  have compute (y : Fin m → Bool) :
      f.eval (fun j => atomValue (σ j) y) = target y := by
    have rows : (fun j => encodeBit (atomValue (σ j) y)) =
        sectionInput block pick base (fun i => encodeBit (y i)) := by
      funext j
      exact section_atom_eval block pick base y j
    have fixedBits (j : Fin n) (hj : ¬live j) : atomValue (σ j) y = decodeBit (base j) := by
      have e := (congrFun rows j).trans (section_preserves_fixed block pick live hl base _ hj)
      simpa only [decode_encode] using congrArg decodeBit e
    rw [fits _ fixedBits]
    apply congrArg target
    funext i
    rw [rows,address_section block pick hp,decode_encode]
  have truth (y : Fin m → Bool) : value (substitute σ f) y = target y :=
    (substitute_spec σ f y).1.trans (compute y)
  have size := (substitute_spec σ f (fun _ => false)).2
  cases h : substitute σ f with
  | fixed b =>
    obtain ⟨y,z,ne⟩ := nonconstant
    have a := truth y
    have c := truth z
    rw [h] at a c
    exact (ne (a.symm.trans c)).elim
  | form t =>
    have right (y : Fin m → Bool) : t.eval y = target y := by
      simpa only [h, value] using truth y
    rw [h] at size
    exact (hard t right).trans size

end AndreevFloor

namespace AndreevFloor.BlockHit

noncomputable def atom (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1-p)/2

noncomputable def dead (p : ℝ) (r : Option Bool) : ℝ := if r = none then 0 else atom p r

theorem atom_total (p : ℝ) : ∑ r : Option Bool, atom p r = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp [atom] <;> ring

theorem dead_total (p : ℝ) : ∑ r : Option Bool, dead p r = 1-p := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp [dead, atom] <;> ring

noncomputable def allWeight (p : ℝ) (x : Fin b → Option Bool) : ℝ := ∏ j, atom p (x j)
noncomputable def deadWeight (p : ℝ) (x : Fin b → Option Bool) : ℝ := ∏ j, dead p (x j)
noncomputable def hitWeight (p : ℝ) (x : Fin b → Option Bool) : ℝ := allWeight p x - deadWeight p x

theorem hit_indicator (p : ℝ) (x : Fin b → Option Bool) :
    hitWeight p x = if (∃ j, x j = none) then allWeight p x else 0 := by
  classical
  by_cases h : ∃ j, x j = none
  · obtain ⟨j,hj⟩ := h
    have e : deadWeight p x = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [dead, hj])
    simp [hitWeight, e, (show ∃ j, x j = none from ⟨j,hj⟩)]
  · have hn (j : Fin b) : x j ≠ none := fun hj => h ⟨j,hj⟩
    simp [h,hitWeight,deadWeight,allWeight,dead,hn]

theorem single_mass (p : ℝ) (b : ℕ) :
    ∑ x : Fin b → Option Bool, hitWeight p x = 1-(1-p)^b := by
  simp only [hitWeight,allWeight,deadWeight,Finset.sum_sub_distrib]
  rw [←Fintype.prod_sum,←Fintype.prod_sum]
  simp only [atom_total,dead_total,Finset.prod_const, Finset.card_univ,Fintype.card_fin,one_pow]

theorem joint_mass (p : ℝ) (b : Fin m → ℕ) :
    (∑ x : (i : Fin m) → Fin (b i) → Option Bool, ∏ i, hitWeight p (x i)) =
    ∏ i, (1-(1-p)^(b i)) := by
  rw [←Fintype.prod_sum]
  simp only [single_mass]

theorem product_union {I : Type*} [DecidableEq I] (s : Finset I) (q : I → ℝ)
    (lo : ∀ i, 0 ≤ q i) (hi : ∀ i, q i ≤ 1) :
    1-(∑ i ∈ s, q i) ≤ ∏ i ∈ s, (1-q i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have nonneg : 0 ≤ ∑ i ∈ s,q i := Finset.sum_nonneg (fun i _ => lo i)
    have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hi a))
    nlinarith [mul_nonneg (lo a) nonneg]

theorem joint_lower (p d : ℝ) (b : Fin m → ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (coverage : ∀ i, d ≤ p*(b i : ℝ))
    (small : (m : ℝ)*Real.exp (-d) ≤ 1/2) :
    1/2 ≤ ∑ x : (i : Fin m) → Fin (b i) → Option Bool, ∏ i, hitWeight p (x i) := by
  have decay (i : Fin m) : (1-p)^(b i) ≤ Real.exp (-d) := by
    calc
      _ ≤ (Real.exp (-p))^(b i) := by
        apply pow_le_pow_left₀ (sub_nonneg.mpr hp1)
        linarith [Real.add_one_le_exp (-p)]
      _ = Real.exp (-(p*(b i : ℝ))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ Real.exp (-d) := Real.exp_le_exp.mpr (neg_le_neg (coverage i))
  have hs : (∑ i, (1-p)^(b i)) ≤ (m : ℝ)*Real.exp (-d) := by
    calc
      _ ≤ ∑ _i : Fin m, Real.exp (-d) := Finset.sum_le_sum (fun i _ => decay i)
      _ = _ := by simp
  have u := product_union (Finset.univ : Finset (Fin m)) (fun i => (1-p)^(b i))
    (fun i => pow_nonneg (sub_nonneg.mpr hp1) _)
    (fun i => pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith))
  rw [joint_mass]
  linarith

end AndreevFloor.BlockHit
namespace AndreevFloor

open BlockHit

abbrev Draw {m : ℕ} (width : Fin m → ℕ) := (i : Fin m) → Fin (width i) → Option Bool

theorem finite_hard_join {m n : ℕ} (width : Fin m → ℕ)
    (layout : Fin n ≃ (i : Fin m) × Fin (width i))
    (p d : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (covered : ∀ i, d ≤ p*(width i : ℝ))
    (small : (m : ℝ)*Real.exp (-d) ≤ 1/2)
    (h : (Fin m → Bool) → Bool) (K : ℕ)
    (nonconstant : ∃ y z, h y ≠ h z)
    (hard : ∀ t : DMFormula m, (∀ y, t.eval y = h y) → K ≤ t.leaves)
    (charge : Draw width → ℕ)
    (trees : (r : Draw width) → (∀ i, ∃ j, r i j = none) → DMFormula n)
    (attain : ∀ r hit, (trees r hit).leaves ≤ charge r)
    (correct : ∀ (r : Draw width) (hit : ∀ i, ∃ j, r i j = none) (x : Fin n → Bool),
      (∀ j, (r (layout j).1 (layout j).2) ≠ none →
        x j = (r (layout j).1 (layout j).2).getD false) →
      (trees r hit).eval x = h (fun i => decodeBit (address (fun j => (layout j).1)
        (fun j => encodeBit (x j)) i))) :
    (K : ℝ)/2 ≤ ∑ r : Draw width, (∏ i, allWeight p (r i)) * (charge r : ℝ) := by
  classical
  have atom_nonneg (z : Option Bool) : 0 ≤ atom p z := by
    cases z with
    | none => exact hp
    | some b => change 0 ≤ (1-p)/2; linarith
  have nonneg (r : Draw width) : 0 ≤ ∏ i, allWeight p (r i) :=
    Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => atom_nonneg _))
  have pointwise (r : Draw width) :
      (K : ℝ) * (∏ i, hitWeight p (r i)) ≤
      (∏ i, allWeight p (r i)) * (charge r : ℝ) := by
    by_cases hit : ∀ i, ∃ j, r i j = none
    · let pick (i : Fin m) := layout.symm ⟨i,Classical.choose (hit i)⟩
      have hpik (i : Fin m) : (layout (pick i)).1 = i := by simp [pick]
      let live (j : Fin n) := r (layout j).1 (layout j).2 = none
      have hl (i : Fin m) : live (pick i) := by
        exact (congrArg (fun z : (i : Fin m) × Fin (width i) => r z.1 z.2)
          (layout.apply_symm_apply ⟨i,Classical.choose (hit i)⟩)).trans (Classical.choose_spec (hit i))
      let base (j : Fin n) := encodeBit ((r (layout j).1 (layout j).2).getD false)
      have fit (x : Fin n → Bool) (fx : ∀ j, ¬live j → x j = decodeBit (base j)) :
          (trees r hit).eval x = h (fun i => decodeBit (address (fun j => (layout j).1)
            (fun j => encodeBit (x j)) i)) := by
        apply correct r hit x
        intro j hj
        simpa only [base,decode_encode] using fx j hj
      have price := hit_preserves_hardness (fun j => (layout j).1) pick hpik live hl base h K
        nonconstant hard (trees r hit) fit
      have same : (∏ i, hitWeight p (r i)) = ∏ i, allWeight p (r i) :=
        Finset.prod_congr rfl fun i _ => by rw [hit_indicator,if_pos (hit i)]
      rw [same]
      rw [mul_comm (K : ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast price.trans (attain r hit)) (nonneg r)
    · push_neg at hit
      obtain ⟨i,miss⟩ := hit
      have dead : hitWeight p (r i) = 0 := by
        rw [hit_indicator,if_neg (by simpa using miss)]
      have killed : (∏ j, hitWeight p (r j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) dead
      rw [killed,mul_zero]
      exact mul_nonneg (nonneg r) (Nat.cast_nonneg _)
  have summ := Finset.sum_le_sum (fun r (_ : r ∈ (Finset.univ : Finset (Draw width))) => pointwise r)
  rw [←Finset.mul_sum] at summ
  have ev := joint_lower p d width hp hp1 covered small
  have w := mul_le_mul_of_nonneg_left ev (Nat.cast_nonneg K : (0:ℝ) ≤ K)
  calc
    _ = (K:ℝ)*(1/2) := by ring
    _ ≤ _ := w.trans summ

end AndreevFloor

namespace AndreevFloor

/-- For p*n = 2m d, the hit-event lower and the quadratic shrinkage upper give the cubic floor. -/
theorem balanced_cubic {n m d c p L expected : ℝ} (hd : 0 ≤ d)
    (rates : p*n = 2*m*d)
    (lower : n ≤ 4*d*expected)
    (upper : expected ≤ c*(p^2*L+1))
    (large : 8*c*d ≤ n) :
    n^3 ≤ 32*c*m^2*d^3*L := by
  have B := (mul_le_mul_of_nonneg_left upper (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hd))
  have needed : n ≤ 8*d*c*p^2*L := by
    nlinarith only [lower,B,large]
  calc
    n^3 = n*n^2 := by ring
    _ ≤ (8*d*c*p^2*L)*n^2 := mul_le_mul_of_nonneg_right needed (sq_nonneg n)
    _ = 8*d*c*(p*n)^2*L := by ring
    _ = _ := by rw [rates]; ring

end AndreevFloor
namespace AndreevFloor
abbrev Token (m : ℕ) := Option ((Fin m × Bool) ⊕ Bool)

def step (stack : List (DMFormula m)) : Token m → List (DMFormula m)
  | none => stack
  | some (.inl (i,b)) => (.lit i b) :: stack
  | some (.inr op) => match stack with
    | r :: l :: tail => (if op then DMFormula.and l r else DMFormula.or l r) :: tail
    | _ => []

def spell : DMFormula m → List (Token m)
  | .lit i b => [some (.inl (i,b))]
  | .and l r => spell l ++ spell r ++ [some (.inr true)]
  | .or l r => spell l ++ spell r ++ [some (.inr false)]

theorem spell_reads (f : DMFormula m) (stack : List (DMFormula m)) :
    (spell f).foldl step stack = f :: stack := by
  induction f generalizing stack with
  | lit i b => rfl
  | and l r il ir => simp [spell, List.foldl_append, il, ir, step]
  | or l r il ir => simp [spell, List.foldl_append, il, ir, step]

theorem spell_length (f : DMFormula m) : (spell f).length + 1 = 2*f.leaves := by
  induction f with
  | lit i b => simp [spell, DMFormula.leaves]
  | and l r il ir =>
    simp only [spell, List.length_append, List.length_cons, List.length_nil, DMFormula.leaves]
    omega
  | or l r il ir =>
    simp only [spell, List.length_append, List.length_cons, List.length_nil, DMFormula.leaves]
    omega

theorem pad_reads (k : ℕ) (s : List (DMFormula m)) :
    (List.replicate k (none : Token m)).foldl step s = s := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, step] using ih

def tableOf {m k : ℕ} (code : Fin (2*k) → Token m) (x : Fin m → Bool) : Bool :=
  match (List.ofFn code).foldl step [] with
  | [f] => f.eval x
  | _ => false

theorem bounded_code (f : DMFormula m) (k : ℕ) (hf : f.leaves ≤ k) :
    ∃ code : Fin (2*k) → Token m, tableOf code = f.eval := by
  let w := spell f ++ List.replicate (2*k - (spell f).length) (none : Token m)
  have length : w.length = 2*k := by
    have := spell_length f
    simp only [w, List.length_append, List.length_replicate]
    omega
  have given {j : ℕ} (a : List (Token m)) (ha : a.length = j) :
      ∃ u : Fin j → Token m, List.ofFn u = a := by
    subst j
    exact ⟨a.get, List.ofFn_get a⟩
  obtain ⟨u,hu⟩ := given w length
  refine ⟨u,?_⟩
  funext x
  simp [tableOf, hu, w, List.foldl_append, spell_reads, pad_reads]

theorem hard_table (m k : ℕ) (gap : (2*m+3)^(2*k) < 2^(2^m)) :
    ∃ target : (Fin m → Bool) → Bool, ∀ f : DMFormula m,
      f.leaves ≤ k → f.eval ≠ target := by
  classical
  by_contra! h
  have onto : Function.Surjective (tableOf (m:=m) (k:=k)) := by
    intro t
    obtain ⟨f,hf,ht⟩ := h t
    obtain ⟨u,hu⟩ := bounded_code f k hf
    exact ⟨u,hu.trans ht⟩
  have tc : Fintype.card (Token m) = 2*m+3 := by
    simp [Token] <;> omega
  have cmp := Fintype.card_le_of_surjective _ onto
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, tc] at cmp
  exact (Nat.not_le_of_lt gap) cmp

end AndreevFloor
namespace AndreevFloor

/-- A nonconstant table at the leaf price used by finite_hard_join.
Here 2^m is the number of table entries, and any d with 16m ≤ 2^d suffices. -/
theorem quantitative_hard_table (m d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (encoding : 16*m ≤ 2^d) (large : 2 ≤ 2^m/(2*d)) :
    ∃ (K : ℕ) (h : (Fin m → Bool) → Bool),
      K = 2^m/(2*d)+1 ∧
      (2:ℝ)^m/(2*(d:ℝ)) < (K:ℝ) ∧
      (∃ x y, h x ≠ h y) ∧
      ∀ f : DMFormula m, (∀ x, f.eval x = h x) → K ≤ f.leaves := by
  let q := 2^m/(2*d)
  have hq : 2 ≤ q := large
  have hd' : 0 < 2*d := by omega
  have base : 2*m+3 < 2^d := by omega
  have span : d*(2*q) ≤ 2^m := by
    calc
      d*(2*q) = q*(2*d) := by ring
      _ ≤ 2^m := Nat.div_mul_le_self _ _
  have gap : (2*m+3)^(2*q) < (2:ℕ)^(2^m) := by
    calc
      _ < (2^d)^(2*q) := by gcongr <;> omega
      _ = (2:ℕ)^(d*(2*q)) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) span
  obtain ⟨h,hh⟩ := hard_table m q gap
  have cut : 2^m < (q+1)*(2*d) :=
    (Nat.div_lt_iff_lt_mul hd').mp (show 2^m/(2*d) < q+1 from Nat.lt_succ_self _)
  have strict : (2:ℝ)^m/(2*(d:ℝ)) < ((q+1:ℕ):ℝ) := by
    apply (div_lt_iff₀ (by exact_mod_cast hd' : (0:ℝ) < 2*(d:ℝ))).mpr
    exact_mod_cast cut
  refine ⟨q+1,h,rfl,strict,?_,?_⟩
  · by_contra! same
    let i : Fin m := ⟨0,hm⟩
    let x₀ : Fin m → Bool := fun _ => false
    let f : DMFormula m := if h x₀ then .or (.lit i true) (.lit i false)
                           else .and (.lit i true) (.lit i false)
    have cheap : f.leaves = 2 := by cases hb : h x₀ <;> simp [f,hb,DMFormula.leaves]
    apply hh f (by rw [cheap]; exact hq)
    funext x
    rw [same x x₀]
    cases hb : h x₀ <;> cases hx : x i <;> simp [f,hb,DMFormula.eval,hx]
  · intro f hf
    by_contra! tooSmall
    exact hh f (by omega) (funext hf)

end AndreevFloor
namespace AndreevFloor

open BlockHit

def clamp (r : Fin n → Option Bool) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => (r i).getD (x i)

def pinAtom (r : Fin n → Option Bool) (i : Fin n) : Atom n :=
  match r i with
  | none => .wire i true
  | some b => .fixed b

theorem pin_eval (r : Fin n → Option Bool) (x : Fin n → Bool) :
    (fun i => atomValue (pinAtom r i) x) = clamp r x := by
  funext i
  cases h : r i <;> simp [h,pinAtom,atomValue,clamp]

theorem clamp_agrees {r : Fin n → Option Bool} {x : Fin n → Bool}
    (h : ∀ i, r i ≠ none → x i = (r i).getD false) : clamp r x = x := by
  funext i
  cases e : r i with
  | none => simp [clamp,e]
  | some b =>
    have v := h i (by simp [e])
    simpa [clamp,e] using v.symm

def representsCost (f : DMFormula n) (r : Fin n → Option Bool) (k : ℕ) : Prop :=
  ∃ t : Output n, price t = k ∧ ∀ x, value t x = f.eval (clamp r x)

theorem cost_exists (f : DMFormula n) (r : Fin n → Option Bool) :
    ∃ k, representsCost f r k := by
  let t := substitute (pinAtom r) f
  refine ⟨price t,t,rfl,?_⟩
  intro x
  simpa only [t,pin_eval] using (substitute_spec (pinAtom r) f x).1

noncomputable def leastResidual (f : DMFormula n) (r : Fin n → Option Bool) : ℕ := by
  classical
  exact Nat.find (cost_exists f r)

theorem least_attained (f : DMFormula n) (r : Fin n → Option Bool) :
    representsCost f r (leastResidual f r) := by
  classical
  exact Nat.find_spec (cost_exists f r)

theorem least_optimal (f : DMFormula n) (r : Fin n → Option Bool) (k : ℕ)
    (hk : representsCost f r k) : leastResidual f r ≤ k := by
  classical
  exact Nat.find_min' (cost_exists f r) hk

/-- Constants have cost zero in the minimum over residual trees. -/
theorem least_constant (f : DMFormula n) (r : Fin n → Option Bool) (b : Bool)
    (h : ∀ x, f.eval (clamp r x) = b) : leastResidual f r = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply least_optimal f r 0
  exact ⟨.fixed b,rfl,fun x => (h x).symm⟩

def constTree (j : Fin n) (b : Bool) : DMFormula n :=
  if b then .or (.lit j true) (.lit j false) else .and (.lit j true) (.lit j false)

theorem constTree_spec (j : Fin n) (b : Bool) :
    (constTree j b).leaves = 2 ∧ ∀ x, (constTree j b).eval x = b := by
  cases b <;> constructor
  all_goals first | rfl | (intro x; cases e : x j <;> simp [constTree,DMFormula.eval,e])

theorem hitting_minimizer {m n : ℕ} (width : Fin m → ℕ)
    (layout : Fin n ≃ (i : Fin m) × Fin (width i)) (j0 : Fin n)
    (f : DMFormula n) (h : (Fin m → Bool) → Bool) (K : ℕ) (largeK : 2 < K)
    (nonconstant : ∃ y z, h y ≠ h z)
    (hard : ∀ t : DMFormula m, (∀ y, t.eval y = h y) → K ≤ t.leaves)
    (original : ∀ x, f.eval x = h (fun i => decodeBit (address (fun j => (layout j).1)
        (fun j => encodeBit (x j)) i)))
    (r : Draw width) (hit : ∀ i, ∃ j, r i j = none) :
    ∃ t : DMFormula n, t.leaves = leastResidual f (fun j => r (layout j).1 (layout j).2) ∧
      ∀ x, (∀ j, r (layout j).1 (layout j).2 ≠ none →
        x j = (r (layout j).1 (layout j).2).getD false) → t.eval x = f.eval x := by
  classical
  let rr (j : Fin n) := r (layout j).1 (layout j).2
  obtain ⟨o,pr,ok⟩ := least_attained f rr
  have fits (x : Fin n → Bool) (hx : ∀ j, rr j ≠ none → x j = (rr j).getD false) :
      value o x = f.eval x := by simpa only [clamp_agrees hx] using ok x
  cases o with
  | form t => exact ⟨t,pr,fits⟩
  | fixed b =>
    let pick (i : Fin m) := layout.symm ⟨i,Classical.choose (hit i)⟩
    have hpick (i : Fin m) : (layout (pick i)).1 = i := by simp [pick]
    let live (j : Fin n) := rr j = none
    have hlive (i : Fin m) : live (pick i) := by
      exact (congrArg (fun z : (i : Fin m) × Fin (width i) => r z.1 z.2)
        (layout.apply_symm_apply ⟨i,Classical.choose (hit i)⟩)).trans (Classical.choose_spec (hit i))
    let base (j : Fin n) := encodeBit ((rr j).getD false)
    have lower := hit_preserves_hardness (fun j => (layout j).1) pick hpick live hlive base h K
      nonconstant hard (constTree j0 b) (by
        intro x hx
        have agree (j : Fin n) (hj : rr j ≠ none) : x j = (rr j).getD false := by
          simpa only [base,decode_encode] using hx j hj
        exact ((constTree_spec j0 b).2 x).trans ((fits x agree).trans (original x)))
    rw [(constTree_spec j0 b).1] at lower
    omega

end AndreevFloor
namespace AndreevFloor

open BlockHit

def bitAddress {n m : ℕ} {width : Fin m → ℕ} (layout : Fin n ≃ (i : Fin m) × Fin (width i)) (x : Fin n → Bool) : Fin m → Bool :=
  fun i => decodeBit (address (fun j => (layout j).1) (fun j => encodeBit (x j)) i)

def board (slots : Fin (2*n) ≃ (Fin m → Bool) ⊕ Fin n)
    (h : (Fin m → Bool) → Bool) (x : Fin n → Bool) (v : Fin (2*n)) : Bool :=
  (slots v).elim h x

def tableAtom (slots : Fin (2*n) ≃ (Fin m → Bool) ⊕ Fin n)
    (h : (Fin m → Bool) → Bool) (v : Fin (2*n)) : Atom n :=
  match slots v with
  | .inl a => .fixed (h a)
  | .inr i => .wire i true

theorem tableAtom_eval (slots : Fin (2*n) ≃ (Fin m → Bool) ⊕ Fin n)
    (h : (Fin m → Bool) → Bool) (x : Fin n → Bool) :
    (fun j => atomValue (tableAtom slots h j) x) = board slots h x := by
  funext j
  cases e : slots j <;> simp [e,board,tableAtom,atomValue]

theorem address_onto (width : Fin m → ℕ) (layout : Fin n ≃ (i : Fin m) × Fin (width i))
    (wide : ∀ i, 0 < width i) : Function.Surjective (bitAddress layout) := by
  intro y
  let pick (i : Fin m) : Fin n := layout.symm ⟨i,⟨0,wide i⟩⟩
  have hpick (i : Fin m) : (layout (pick i)).1 = i := by simp [pick]
  let z := sectionInput (fun j => (layout j).1) pick (fun _ => (0 : ZMod 2)) (fun i => encodeBit (y i))
  refine ⟨fun j => decodeBit (z j),?_⟩
  funext i
  simp only [bitAddress,encode_decode]
  have en : address (fun j => (layout j).1) z i = encodeBit (y i) :=
    address_section (fun j => (layout j).1) pick hpick (fun _ => (0 : ZMod 2))
      (fun a => encodeBit (y a)) i
  exact (congrArg decodeBit en).trans (decode_encode (y i))

theorem pin_table (width : Fin m → ℕ) (layout : Fin n ≃ (i : Fin m) × Fin (width i))
    (slots : Fin (2*n) ≃ (Fin m → Bool) ⊕ Fin n) (wide : ∀ i, 0 < width i)
    (F : DMFormula (2*n))
    (andreev : ∀ h x, F.eval (board slots h x) = h (bitAddress layout x))
    (h : (Fin m → Bool) → Bool) (nonconstant : ∃ a b, h a ≠ h b) :
    ∃ f : DMFormula n, f.leaves ≤ F.leaves ∧ ∀ x, f.eval x = h (bitAddress layout x) := by
  let o := substitute (tableAtom slots h) F
  have ok (x : Fin n → Bool) : value o x = h (bitAddress layout x) := by
    have comp := (substitute_spec (tableAtom slots h) F x).1
    rw [tableAtom_eval] at comp
    exact comp.trans (andreev h x)
  have size := (substitute_spec (tableAtom slots h) F (fun _ => false)).2
  change price o ≤ F.leaves at size
  cases e : o with
  | fixed b =>
    obtain ⟨u,v,ne⟩ := nonconstant
    obtain ⟨x,hx⟩ := address_onto width layout wide u
    obtain ⟨y,hy⟩ := address_onto width layout wide v
    have ex := ok x
    have ey := ok y
    rw [e,hx] at ex
    rw [e,hy] at ey
    exact (ne (ex.symm.trans ey)).elim
  | form f =>
    refine ⟨f,?_,?_⟩
    · simpa only [e,price] using size
    · intro x
      simpa only [e,value] using ok x

/-- Finite conditional Andreev floor on precisely n table bits and n data bits.
The only formula-complexity hypothesis is the expected quadratic shrinkage of the
actual minimum, which assigns zero to constant residuals. -/
theorem finite_balanced_floor (n m d : ℕ) (eqN : n = 2^m) (hm : 0 < m) (hd : 0 < d)
    (encoding : 16*m ≤ 2^d) (bigTable : 2 ≤ 2^m/(2*d))
    (width : Fin m → ℕ) (layout : Fin n ≃ (i : Fin m) × Fin (width i))
    (slots : Fin (2*n) ≃ (Fin m → Bool) ⊕ Fin n) (wide : ∀ i, 0 < width i)
    (p c : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 ≤ c)
    (rates : p*(n:ℝ) = 2*(m:ℝ)*(d:ℝ)) (covered : ∀ i, (d:ℝ) ≤ p*(width i:ℝ))
    (small : (m:ℝ)*Real.exp (-(d:ℝ)) ≤ 1/2) (large : 8*c*(d:ℝ) ≤ (n:ℝ))
    (shrink : ∀ f : DMFormula n, (∑ r : Draw width, (∏ i, allWeight p (r i)) *
      (leastResidual f (fun j => r (layout j).1 (layout j).2) : ℝ)) ≤ c*(p^2*(f.leaves:ℝ)+1))
    (F : DMFormula (2*n)) (andreev : ∀ h x, F.eval (board slots h x) = h (bitAddress layout x)) :
    (n:ℝ)^3 ≤ 32*c*(m:ℝ)^2*(d:ℝ)^3*(F.leaves:ℝ) := by
  classical
  obtain ⟨K,h,hK,bound,nc,hard⟩ := quantitative_hard_table m d hm hd encoding bigTable
  obtain ⟨f,price,computes⟩ := pin_table width layout slots wide F andreev h nc
  have hn : 0 < n := by rw [eqN]; positivity
  let j0 : Fin n := ⟨0,hn⟩
  let charge (r : Draw width) := leastResidual f (fun j => r (layout j).1 (layout j).2)
  have witness := hitting_minimizer width layout j0 f h K (by omega) nc hard computes
  let trees (r : Draw width) (hit : ∀ i, ∃ j, r i j = none) :=
    Classical.choose (witness r hit)
  have att (r : Draw width) (hit : ∀ i, ∃ j, r i j = none) : (trees r hit).leaves ≤ charge r :=
    (Classical.choose_spec (witness r hit)).1.le
  have low := finite_hard_join width layout p (d:ℝ) hp hp1 covered small h K nc hard charge trees att
    (by intro r hit x hx; exact ((Classical.choose_spec (witness r hit)).2 x hx).trans (computes x))
  let expectation := ∑ r : Draw width, (∏ i, allWeight p (r i)) * (charge r:ℝ)
  change (K:ℝ)/2 ≤ expectation at low
  have floor : (n:ℝ) ≤ 4*(d:ℝ)*expectation := by
    have denom : 0 < 2*(d:ℝ) := by positivity
    have strict := (div_lt_iff₀ denom).mp bound
    have en : (n:ℝ) = (2:ℝ)^m := by exact_mod_cast eqN
    rw [en]
    nlinarith only [strict, mul_le_mul_of_nonneg_left low (show 0 ≤ (d:ℝ) by positivity)]
  have up : expectation ≤ c*(p^2*(F.leaves:ℝ)+1) := by
    calc
      _ ≤ c*(p^2*(f.leaves:ℝ)+1) := shrink f
      _ ≤ _ := by gcongr
  exact balanced_cubic (by positivity) rates floor up large

end AndreevFloor
namespace AndreevFloor

theorem poly_bound {m : ℕ} (hm : 8 ≤ m) : 2*m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ (2:ℕ) m]
    have aux : 2*(m+1)^2 ≤ 2*(2*m^2) := by
      nlinarith [Nat.mul_le_mul_right m hm]
    omega

theorem exp_bound (t : ℝ) (ht : 0 ≤ t) : t*Real.exp (-t) ≤ 1/2 := by
  have a : 1+t/2 ≤ Real.exp (t/2) := by linarith [Real.add_one_le_exp (t/2)]
  have b := mul_self_le_mul_self (by linarith : 0 ≤ 1+t/2) a
  have e : Real.exp (t/2) * Real.exp (t/2) = Real.exp t := by
    rw [←Real.exp_add]; congr 1; ring
  rw [e] at b
  rw [Real.exp_neg,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  nlinarith [sq_nonneg (t/2-1)]

end AndreevFloor
namespace AndreevFloor

open BlockHit

/-- Fix d=m. For every m≥8, m≥32c, and any balanced layout, quadratic shrinkage
therefore implies the precise posted shape with k=6 and threshold independent of F. -/
theorem balanced_log_six (m : ℕ) (hm : 8 ≤ m) (c : ℝ) (hc : 0 ≤ c)
    (eventual : 32*c ≤ (m:ℝ)) (n : ℕ) (eqN : n = 2^m)
    (width : Fin m → ℕ) (balanced : ∀ i, n ≤ 2*m*width i)
    (layout : Fin n ≃ (i : Fin m) × Fin (width i))
    (slots : Fin (2*n) ≃ (Fin m → Bool) ⊕ Fin n)
    (F : DMFormula (2*n)) (andreev : ∀ h x, F.eval (board slots h x) = h (bitAddress layout x))
    (shrink : ∀ f : DMFormula n, (∑ r : Draw width,
      (∏ i, allWeight (2*(m:ℝ)^2/n) (r i)) *
      (leastResidual f (fun j => r (layout j).1 (layout j).2) : ℝ)) ≤
      c*((2*(m:ℝ)^2/n)^2*(f.leaves:ℝ)+1)) :
    (n:ℝ)^3/(m:ℝ)^6 ≤ (F.leaves:ℝ) := by
  have hm0 : 0 < m := by omega
  have hn : 0 < n := by rw [eqN]; positivity
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm0
  have a : 2*m^2 ≤ n := by rw [eqN]; exact poly_bound hm
  have enc : 16*m ≤ 2^m := by
    have := Nat.mul_le_mul_right m hm
    nlinarith [poly_bound hm]
  have bt : 2 ≤ 2^m/(2*m) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*m)).mpr
    omega
  let p : ℝ := 2*(m:ℝ)^2/n
  have rates : p*(n:ℝ) = 2*(m:ℝ)*(m:ℝ) := by
    dsimp [p]; field_simp
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have aa : 2*(m:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast a
  have hp1 : p ≤ 1 := (div_le_one hnR).mpr aa
  have covered (i : Fin m) : (m:ℝ) ≤ p*(width i:ℝ) := by
    have bb : (n:ℝ) ≤ 2*(m:ℝ)*(width i:ℝ) := by exact_mod_cast balanced i
    change (m:ℝ) ≤ (2*(m:ℝ)^2/n)*(width i:ℝ)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hnR).mpr
    nlinarith [mul_le_mul_of_nonneg_left bb hmR.le]
  have wide (i : Fin m) : 0 < width i := by
    by_contra! h
    have z : width i = 0 := by omega
    simpa [z,Nat.not_le_of_lt hn] using balanced i
  have large : 8*c*(m:ℝ) ≤ (n:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right eventual hmR.le]
  have ans := finite_balanced_floor n m m eqN hm0 hm0 enc bt width layout slots wide p c hp0 hp1 hc
    rates covered (exp_bound (m:ℝ) hmR.le) large shrink F andreev
  apply (div_le_iff₀ (pow_pos hmR 6)).mpr
  have a2 : 32*c*(m:ℝ)^5 ≤ (m:ℝ)^6 := by
    nlinarith only [mul_le_mul_of_nonneg_right eventual (show 0 ≤ (m:ℝ)^5 by positivity)]
  have a3 := mul_le_mul_of_nonneg_right a2 (Nat.cast_nonneg F.leaves : 0 ≤ (F.leaves:ℝ))
  nlinarith only [ans,a3]

end AndreevFloor

namespace AndreevFloor

/-- Both sides of the physical 2n-bit split have exactly n coordinates. -/
theorem balanced_layout_exists {n m : ℕ} (hm : 0 < m) (eqN : n = 2^m) :
    ∃ width : Fin m → ℕ,
      (∀ i, width i = n/m ∨ width i = n/m+1) ∧
      Nonempty (Fin n ≃ (i : Fin m) × Fin (width i)) ∧
      Nonempty (Fin (2*n) ≃ (Fin m → Bool) ⊕ Fin n) := by
  classical
  let r := n%m
  have hr : r < m := Nat.mod_lt n hm
  let U : Finset (Fin m) := Finset.filter (fun i : Fin m => i.val < r) Finset.univ
  let e : {i : Fin m // i ∈ U} ≃ Fin r := {
    toFun := fun i => ⟨i.1.1,(Finset.mem_filter.mp i.property).2⟩
    invFun := fun j => ⟨⟨j.val,j.isLt.trans hr⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have card : U.card = r := by simpa using Fintype.card_congr e
  let width (i : Fin m) := n/m + if i ∈ U then 1 else 0
  have total : ∑ i, width i = n := by
    calc
      _ = m*(n/m)+U.card := by simp [width,Finset.sum_add_distrib]
      _ = n := by rw [card,Nat.add_comm]; exact Nat.mod_add_div n m
  refine ⟨width,?_,?_,?_⟩
  · intro i
    by_cases h : i ∈ U <;> simp [width,h]
  · apply Fintype.card_eq.mp
    simpa only [Fintype.card_fin,Fintype.card_sigma] using total.symm
  · apply Fintype.card_eq.mp
    simp [Fintype.card_fun,eqN,two_mul]

/-- Every block of floor or ceiling width meets the probability calculation's lower bound. -/
theorem width_lower {n m : ℕ} (hm : 0 < m) (hn : m ≤ n) (w : ℕ)
    (wide : n/m ≤ w) : n ≤ 2*m*w := by
  have one : 1 ≤ n/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using hn)
  have cut : n < (n/m+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  have top : (n/m+1)*m ≤ (2*w)*m := Nat.mul_le_mul_right m (by omega)
  nlinarith only [cut,top]

end AndreevFloor

namespace AndreevFloor

theorem fourth_pow_le_exp {d : ℕ} (ht : 16 ≤ d) : d^4 ≤ 2^d := by
  induction d, ht using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have step : 16*(d+1) ≤ 17*d := by omega
    have powstep := Nat.pow_le_pow_left step 4
    have coefficients : 65536*((d+1)^4) ≤ 83521*(d^4) := by
      simpa only [mul_pow,show (16:ℕ)^4 = 65536 by norm_num,
        show (17:ℕ)^4 = 83521 by norm_num] using powstep
    have adm : (d+1)^4 ≤ 2*d^4 := by omega
    rw [pow_succ (2:ℕ) d]
    omega

/-- Choose the least d with 16m ≤ 2^d; under this explicit threshold its cubic
loss times 32c is at most m. No asymptotic library is needed. -/
theorem logarithmic_choice (m t : ℕ) (c : ℝ) (t16 : 16 ≤ t) (ct : 1024*c ≤ (t:ℝ))
    (mt : 2^t ≤ m) (enc : 16*m ≤ 2^m) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ 16*m ≤ 2^d ∧ 32*c*(d:ℝ)^3 ≤ (m:ℝ) ∧
      (m:ℝ)*Real.exp (-(d:ℝ)) ≤ 1/2 := by
  classical
  have ex : ∃ d : ℕ, 16*m ≤ 2^d := ⟨m,enc⟩
  let d := Nat.find ex
  have lower : 16*m ≤ 2^d := Nat.find_spec ex
  have dm : d ≤ m := Nat.find_min' ex enc
  have td : t ≤ d := by
    by_contra! less
    have pp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt less)
    rw [pow_succ] at pp
    have pos : 0 < (2:ℕ)^d := by positivity
    omega
  have dz : 0 < d := by omega
  have notlow : ¬ 16*m ≤ 2^(d-1) := Nat.find_min ex (show d-1 < d by omega)
  have succform : 2^d = 2^(d-1)*2 := by
    rw [←pow_succ]; congr 1; omega
  have upper : 2^d ≤ 32*m := by omega
  have quart : d^4 ≤ 32*m := (fourth_pow_le_exp (by omega)).trans upper
  have dcast : (t:ℝ) ≤ (d:ℝ) := by exact_mod_cast td
  have qcast : (d:ℝ)^4 ≤ 32*(m:ℝ) := by exact_mod_cast quart
  have price : 32*c*(d:ℝ)^3 ≤ (m:ℝ) := by
    have pos : 0 ≤ (d:ℝ)^3 := by positivity
    nlinarith only [qcast,mul_le_mul_of_nonneg_right (ct.trans dcast) pos]
  refine ⟨d,dz,dm,lower,price,?_⟩
  have expOne : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have en : (2:ℝ)^d ≤ Real.exp (d:ℝ) := by
    calc
      _ ≤ (Real.exp 1)^d := pow_le_pow_left₀ (by norm_num) expOne _
      _ = Real.exp (d:ℝ) := by rw [←Real.exp_nat_mul]; simp
  have cnt : 16*(m:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast lower
  rw [Real.exp_neg,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  linarith [Nat.cast_nonneg m (α:=ℝ)]

end AndreevFloor
namespace AndreevFloor

open BlockHit

theorem balanced_log_three (m t : ℕ) (hm : 8 ≤ m) (c : ℝ) (hc : 0 ≤ c)
    (t16 : 16 ≤ t) (ct : 1024*c ≤ (t:ℝ)) (mt : 2^t ≤ m) (n : ℕ) (eqN : n = 2^m)
    (width : Fin m → ℕ) (balanced : ∀ i, n/m ≤ width i)
    (layout : Fin n ≃ (i : Fin m) × Fin (width i))
    (slots : Fin (2*n) ≃ (Fin m → Bool) ⊕ Fin n)
    (F : DMFormula (2*n)) (andreev : ∀ h x, F.eval (board slots h x) = h (bitAddress layout x))
    (shrink : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ f : DMFormula n, (∑ r : Draw width,
      (∏ i, allWeight p (r i)) * (leastResidual f (fun j => r (layout j).1 (layout j).2) : ℝ)) ≤
      c*(p^2*(f.leaves:ℝ)+1)) :
    (n:ℝ)^3/(m:ℝ)^3 ≤ (F.leaves:ℝ) := by
  have hm0 : 0 < m := by omega
  have hn : 0 < n := by rw [eqN]; positivity
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm0
  have a : 2*m^2 ≤ n := by rw [eqN]; exact poly_bound hm
  have enc : 16*m ≤ 2^m := by
    have := Nat.mul_le_mul_right m hm
    nlinarith [poly_bound hm]
  obtain ⟨d,hd,dm,denc,price,small⟩ := logarithmic_choice m t c t16 ct mt enc
  have bt : 2 ≤ 2^m/(2*d) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*d)).mpr
    omega
  let p : ℝ := 2*(m:ℝ)*(d:ℝ)/n
  have rates : p*(n:ℝ) = 2*(m:ℝ)*(d:ℝ) := by dsimp [p]; field_simp
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have aa : 2*(m:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast a
  have dr : (d:ℝ) ≤ (m:ℝ) := by exact_mod_cast dm
  have hp1 : p ≤ 1 := by
    apply (div_le_one hnR).mpr
    nlinarith [mul_le_mul_of_nonneg_left dr hmR.le]
  have mn : m ≤ n := by omega
  have raw (i : Fin m) := width_lower hm0 mn (width i) (balanced i)
  have covered (i : Fin m) : (d:ℝ) ≤ p*(width i:ℝ) := by
    have bb : (n:ℝ) ≤ 2*(m:ℝ)*(width i:ℝ) := by exact_mod_cast raw i
    change (d:ℝ) ≤ (2*(m:ℝ)*(d:ℝ)/n)*(width i:ℝ)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hnR).mpr
    nlinarith only [mul_le_mul_of_nonneg_left bb (Nat.cast_nonneg d (α:=ℝ))]
  have wide (i : Fin m) : 0 < width i := by
    by_contra! h
    have z : width i = 0 := by omega
    simpa [z,Nat.not_le_of_lt hn] using raw i
  have mc : 32*c ≤ (m:ℝ) := by
    have one : (1:ℝ) ≤ (d:ℝ)^3 := by
      calc
        (1:ℝ) = 1^3 := by norm_num
        _ ≤ (d:ℝ)^3 := by gcongr <;> exact_mod_cast hd
    exact (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left one (show 0 ≤ 32*c by positivity) : 32*c ≤ 32*c*(d:ℝ)^3).trans price
  have large : 8*c*(d:ℝ) ≤ (n:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right mc hmR.le,mul_le_mul_of_nonneg_left dr hc]
  have ans := finite_balanced_floor n m d eqN hm0 hd denc bt width layout slots wide p c hp0 hp1 hc
    rates covered small large (shrink p hp0 hp1) F andreev
  apply (div_le_iff₀ (pow_pos hmR 3)).mpr
  have a2 := mul_le_mul_of_nonneg_right price (sq_nonneg (m:ℝ))
  have a3 := mul_le_mul_of_nonneg_right a2 (Nat.cast_nonneg F.leaves : 0 ≤ (F.leaves:ℝ))
  nlinarith only [ans,a3]

end AndreevFloor
namespace AndreevFloor

/-- The public JOIN hypothesis uses a real exponent G ≥ 2. At every independent
rate in [0,1] it dominates the quadratic estimate in the required direction. -/
theorem shrink_from_exponent {G c p L expected : ℝ} (g : 2 ≤ G) (c0 : 0 ≤ c)
    (lo : 0 ≤ p) (hi : p ≤ 1) (l0 : 0 ≤ L)
    (bound : expected ≤ c*(p^G*L+1)) :
    expected ≤ c*(p^2*L+1) := by
  have cmp : p^G ≤ p^2 := by
    rcases eq_or_lt_of_le lo with h | hp
    · subst p
      rw [Real.zero_rpow (by linarith : G ≠ 0)]
      norm_num
    · have h := Real.rpow_le_rpow_of_exponent_ge hp hi g
      simpa only [Real.rpow_two] using h
  exact bound.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_right cmp l0) _) c0)

open BlockHit

theorem andreev_floor_from_join (m t : ℕ) (hm : 8 ≤ m) (c G : ℝ) (hc : 0 ≤ c) (hg : 2 ≤ G)
    (t16 : 16 ≤ t) (ct : 1024*c ≤ (t:ℝ)) (mt : 2^t ≤ m) (n : ℕ) (eqN : n = 2^m)
    (width : Fin m → ℕ) (balanced : ∀ i, n/m ≤ width i)
    (layout : Fin n ≃ (i : Fin m) × Fin (width i))
    (slots : Fin (2*n) ≃ (Fin m → Bool) ⊕ Fin n)
    (F : DMFormula (2*n)) (andreev : ∀ h x, F.eval (board slots h x) = h (bitAddress layout x))
    (shrink : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ f : DMFormula n, (∑ r : Draw width,
      (∏ i, allWeight p (r i)) * (leastResidual f (fun j => r (layout j).1 (layout j).2) : ℝ)) ≤
      c*(p^G*(f.leaves:ℝ)+1)) :
    (n:ℝ)^3/(m:ℝ)^3 ≤ (F.leaves:ℝ) := by
  apply balanced_log_three m t hm c hc t16 ct mt n eqN width balanced layout slots F andreev
  intro p lo hi f
  exact shrink_from_exponent hg hc lo hi (Nat.cast_nonneg _ (α:=ℝ)) (shrink p lo hi f)

end AndreevFloor
