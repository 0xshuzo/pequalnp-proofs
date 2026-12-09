import Mathlib

/- The signed-tree declarations below reproduce the constructors, leaf convention and
evaluation of PEqualNP.Defs.DeMorganFormula so this adoption question can be read
with Mathlib alone. -/
namespace AndreevFloor

inductive DMFormula (n : ℕ) where
  | lit (i : Fin n) (b : Bool)
  | and (l r : DMFormula n)
  | or (l r : DMFormula n)

def DMFormula.eval : DMFormula n → (Fin n → Bool) → Bool
  | .lit i b, x => if b then x i else !x i
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

def DMFormula.leaves : DMFormula n → ℕ
  | .lit _ _ => 1
  | .and l r | .or l r => l.leaves + r.leaves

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
        simpa [live,pick] using Classical.choose_spec (hit i)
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
