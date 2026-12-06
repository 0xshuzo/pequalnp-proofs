import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2524_aux

open Finset Matrix
open symmDiff

noncomputable section

abbrev R := Polynomial ℚ
abbrev K := FractionRing R
abbrev inc := algebraMap R K
abbrev X := inc Polynomial.X

def Ord (u : K) (v : ℤ) : Prop :=
  ∃ p q : R, p.eval 0 ≠ 0 ∧ q.eval 0 ≠ 0 ∧ u * inc q = X^v * inc p

theorem inc_ne {p : R} (h : p ≠ 0) : inc p ≠ 0 := by
  have hn := (IsFractionRing.injective R K).ne h
  rwa [map_zero] at hn

theorem X_ne : X ≠ 0 := inc_ne Polynomial.X_ne_zero

theorem nonzero_ord {u : K} {v : ℤ} (h : Ord u v) : u ≠ 0 := by
  obtain ⟨p,q,hp,hq,he⟩ := h
  intro h
  rw [h,zero_mul] at he
  have ep : p ≠ 0 := fun h => hp (by rw [h]; simp)
  exact mul_ne_zero (zpow_ne_zero _ X_ne) (inc_ne ep) he.symm

theorem eval_factor (p : R) (h : p ≠ 0) : ∃ n : Nat, ∃ q : R, q.eval 0 ≠ 0 ∧ p = Polynomial.X^n*q := by
  obtain ⟨q,hq,hnd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h (0:ℚ)
  refine ⟨p.rootMultiplicity 0,q,?_,?_⟩
  · intro he
    apply hnd
    rw [Polynomial.C_0,sub_zero,Polynomial.X_dvd_iff]
    exact (Polynomial.coeff_zero_eq_eval_zero q).trans he
  · simpa only [Polynomial.C_0,sub_zero] using hq

theorem some_ord (u : K) (hu : u ≠ 0) : ∃ v : ℤ, Ord u v := by
  obtain ⟨⟨p,q⟩,hpq⟩ := IsLocalization.surj (nonZeroDivisors R) u
  have qn : (q.val : R) ≠ 0 := nonZeroDivisors.ne_zero q.property
  have pn : p ≠ 0 := by
    intro he
    rw [he,map_zero] at hpq
    exact (mul_ne_zero hu (inc_ne qn)) hpq
  obtain ⟨a,p₀,hp,hp₀⟩ := eval_factor p pn
  obtain ⟨b,q₀,hq,hq₀⟩ := eval_factor q.val qn
  refine ⟨(a:ℤ)-b,p₀,q₀,hp,hq,?_⟩
  change u*inc q.val = inc p at hpq
  rw [hp₀,hq₀,map_mul,map_mul,map_pow,map_pow] at hpq
  apply (mul_left_cancel₀ (zpow_ne_zero (b:ℤ) X_ne))
  have hh : X^(b:ℤ) * X^((a:ℤ)-b) = X^(a:ℤ) := by
    rw [←zpow_add₀ X_ne,show (b:ℤ) + ((a:ℤ)-b) = (a:ℤ) by ring]
  calc
    _ = u * (X^(b:ℤ)*inc q₀) := by ring
    _ = X^(a:ℤ)*inc p₀ := by simpa only [zpow_natCast] using hpq
    _ = (X^(b:ℤ)*X^((a:ℤ)-b))*inc p₀ := by rw [hh]
    _ = _ := by ring

theorem ord_mul {u v : K} {a b : ℤ} (h₁ : Ord u a) (h₂ : Ord v b) : Ord (u*v) (a+b) := by
  obtain ⟨p,q,hp,hq,he⟩ := h₁
  obtain ⟨r,s,hr,hs,hf⟩ := h₂
  refine ⟨p*r,q*s,by simpa using mul_ne_zero hp hr,by simpa using mul_ne_zero hq hs,?_⟩
  rw [map_mul,map_mul,zpow_add₀ X_ne]
  calc
    _ = (u*inc q)*(v*inc s) := by ring
    _ = _ := by rw [he,hf]; ring

theorem ord_inv {u : K} {a : ℤ} (h : Ord u a) : Ord u⁻¹ (-a) := by
  have hu := nonzero_ord h
  obtain ⟨p,q,hp,hq,he⟩ := h
  let z : K := X^a
  have hz : z ≠ 0 := zpow_ne_zero _ X_ne
  refine ⟨q,p,hq,hp,?_⟩
  rw [show X^(-a) = (X^a)⁻¹ from zpow_neg X a]
  change u⁻¹ * inc p = z⁻¹ * inc q
  apply mul_left_cancel₀ (mul_ne_zero hu hz)
  calc
    _ = (u*u⁻¹) * z * inc p := by ring
    _ = z*inc p := by rw [mul_inv_cancel₀ hu,one_mul]
    _ = u*inc q := he.symm
    _ = u*(z*z⁻¹)*inc q := by rw [mul_inv_cancel₀ hz,mul_one]
    _ = _ := by ring

def Small (u : K) : Prop := ∃ p q : R, p.eval 0 = 0 ∧ q.eval 0 ≠ 0 ∧ u*inc q = inc p

theorem small_zero : Small 0 := ⟨0,1,by simp,by simp,by simp⟩

theorem small_add {u v : K} (hu : Small u) (hv : Small v) : Small (u+v) := by
  obtain ⟨p,q,hp,hq,he⟩ := hu
  obtain ⟨r,s,hr,hs,hf⟩ := hv
  refine ⟨p*s+r*q,q*s,by simp [hp,hr],by simpa using mul_ne_zero hq hs,?_⟩
  rw [map_add,map_mul,map_mul,map_mul]
  calc
    _ = (u*inc q)*inc s + (v*inc s)*inc q := by ring
    _ = _ := by rw [he,hf]

theorem small_one : ¬ Small (1 : K) := by
  rintro ⟨p,q,hp,hq,he⟩
  have he' : q=p := (IsFractionRing.injective R K) (by simpa only [one_mul] using he)
  exact hq (he'.symm ▸ hp)

theorem ord_small {u : K} {v : ℤ} (h : Ord u v) (hv : 0 < v) : Small u := by
  obtain ⟨p,q,hp,hq,he⟩ := h
  have hn : 0 < v.toNat := by omega
  have hz : v = (v.toNat : ℤ) := (Int.toNat_of_nonneg hv.le).symm
  refine ⟨Polynomial.X^v.toNat*p,q,?_,hq,?_⟩
  · simp [zero_pow hn.ne']
  · rw [map_mul,map_pow]
    rw [hz,zpow_natCast] at he
    exact he

theorem sum_small {α : Type} (s : Finset α) (f : α → K) (h : ∀ j ∈ s, Small (f j)) :
    Small (s.sum f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact small_zero
  | @insert j s hj ih =>
      rw [sum_insert hj]
      exact small_add (h j (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

variable {J : Type} [Fintype J] [DecidableEq J]

def Skew (A : Matrix J J K) : Prop := ∀ i j, A i j = -A j i

theorem skew_diag {A : Matrix J J K} (h : Skew A) (i : J) : A i i = 0 := by
  have he := h i i
  linear_combination he / 2

def cutDet (A : Matrix J J K) (S : Finset J) : K :=
  (A.submatrix (fun i : S => i.val) (fun j : S => j.val)).det

def mix (A : Matrix J J K) (S : Finset J) : Matrix J J K :=
  fun i j => if j∈S then A i j else (1 : Matrix J J K) i j

theorem mix_in {A : Matrix J J K} {S : Finset J} {i j : J} (h : j∈S) : mix A S i j = A i j := by
  simp [mix,h]

theorem mix_out {A : Matrix J J K} {S : Finset J} {i j : J} (h : j∉S) :
    mix A S i j = (1 : Matrix J J K) i j := by simp [mix,h]

theorem det_mix (A : Matrix J J K) (S : Finset J) : (mix A S).det = cutDet A S := by
  let e : (S ⊕ {x : J // x ∉ S}) ≃ J := Equiv.sumCompl (· ∈ S)
  let xx := A.submatrix (fun x : S => x.val) (fun x : S => x.val)
  let yx := A.submatrix (fun x : {x : J // x ∉ S} => x.val) (fun x : S => x.val)
  have he : (mix A S).submatrix e e = Matrix.fromBlocks xx 0 yx 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · exact mix_in j.property
    · rw [Matrix.fromBlocks_apply₁₂]
      change mix A S i.val j.val = 0
      rw [mix_out j.property,Matrix.one_apply]
      have hn : i.val ≠ j.val := fun h => j.property (h ▸ i.property)
      exact ite_eq_right hn
    · exact mix_in j.property
    · rw [Matrix.fromBlocks_apply₂₂]
      change mix A S i.val j.val = (1 : Matrix {x : J // x ∉ S} _ K) i j
      rw [mix_out j.property,Matrix.one_apply,Matrix.one_apply]
      by_cases h : i.val = j.val
      · rw [ite_eq_left h,ite_eq_left (Subtype.ext h)]
      · rw [ite_eq_right h,ite_eq_right (fun e => h (congrArg Subtype.val e))]
  rw [← Matrix.det_submatrix_equiv_self e,he,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]
  rfl

def pivot (A : Matrix J J K) (S : Finset J) : Matrix J J K :=
  (mix A S)⁻¹ * mix A Sᶜ

theorem complementary {A : Matrix J J K} (hA : Skew A) (S : Finset J) :
    mix A S * (mix A Sᶜ)ᵀ = -(mix A Sᶜ * (mix A S)ᵀ) := by
  ext i j
  rw [Matrix.neg_apply]
  have hsum : (mix A S * (mix A Sᶜ)ᵀ) i j + (mix A Sᶜ * (mix A S)ᵀ) i j = 0 := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,←Finset.sum_add_distrib]
    have he (c : J) : mix A S i c * mix A Sᶜ j c + mix A Sᶜ i c * mix A S j c =
        A i c * (1 : Matrix J J K) j c + (1 : Matrix J J K) i c * A j c := by
      by_cases h : c∈S
      · simp [mix,h]
      · simp [mix,h,add_comm]
    rw [sum_congr rfl (fun c _ => he c),Finset.sum_add_distrib]
    have h₁ : (∑ c : J, A i c * (1 : Matrix J J K) j c) = A i j := by
      rw [sum_eq_single j]
      · simp [Matrix.one_apply]
      · intro c _ h
        simp [Matrix.one_apply,Ne.symm h]
      · simp
    have h₂ : (∑ c : J, (1 : Matrix J J K) i c * A j c) = A j i := by
      rw [sum_eq_single i]
      · simp [Matrix.one_apply]
      · intro c _ h
        simp [Matrix.one_apply,Ne.symm h]
      · simp
    rw [h₁,h₂,hA i j]
    exact neg_add_cancel _
  linear_combination hsum

theorem pivot_skew {A : Matrix J J K} (hA : Skew A) (S : Finset J)
    (hs : cutDet A S ≠ 0) : Skew (pivot A S) := by
  let U := mix A S
  let V := mix A Sᶜ
  let B := pivot A S
  have hUnit : IsUnit U.det := by
    rw [show U.det = cutDet A S from det_mix A S]
    exact IsUnit.mk0 _ hs
  have hub : U * B = V := Matrix.mul_nonsing_inv_cancel_left U V hUnit
  have hbu : Bᵀ * Uᵀ = Vᵀ := by
    rw [←Matrix.transpose_mul,hub]
  have h := complementary hA S
  change U * Vᵀ = -(V * Uᵀ) at h
  have mulU : U * Bᵀ * Uᵀ = U * (-B) * Uᵀ := by
    calc
      _ = U * Vᵀ := by rw [mul_assoc,hbu]
      _ = _ := by rw [h,Matrix.mul_neg,Matrix.neg_mul,hub]
  have hu : IsUnit (Uᵀ).det := by rw [Matrix.det_transpose]; exact hUnit
  have eq₁ := congrArg (· * (Uᵀ)⁻¹) mulU
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ hu,Matrix.mul_nonsing_inv_cancel_right _ _ hu] at eq₁
  have eq₂ := congrArg (U⁻¹ * ·) eq₁
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hUnit,Matrix.nonsing_inv_mul_cancel_left _ _ hUnit] at eq₂
  intro i j
  have he := congrArg (fun C : Matrix J J K => C j i) eq₂
  exact he

theorem det_pivot (A : Matrix J J K) (S T : Finset J) (hs : cutDet A S ≠ 0) :
    cutDet A (S ∆ T) = cutDet A S * cutDet (pivot A S) T := by
  let U := mix A S
  let V := mix A Sᶜ
  let B := pivot A S
  have hUnit : IsUnit U.det := by
    rw [show U.det = cutDet A S from det_mix A S]
    exact IsUnit.mk0 _ hs
  have hub : U * B = V := Matrix.mul_nonsing_inv_cancel_left U V hUnit
  have he : U * mix B T = mix A (S ∆ T) := by
    ext i j
    by_cases hT : j ∈ T
    · have hM : (U * mix B T) i j = (U * B) i j := by
        rw [Matrix.mul_apply,Matrix.mul_apply]
        exact sum_congr rfl (fun c _ => congrArg (U i c * ·) (mix_in hT))
      rw [hM,hub]
      change mix A Sᶜ i j = mix A (S ∆ T) i j
      by_cases hS : j∈S <;> simp [mix,Finset.mem_symmDiff,hS,hT]
    · have hM : (U * mix B T) i j = (U * (1 : Matrix J J K)) i j := by
        rw [Matrix.mul_apply,Matrix.mul_apply]
        exact sum_congr rfl (fun c _ => congrArg (U i c * ·) (mix_out hT))
      rw [hM,mul_one]
      change mix A S i j = mix A (S ∆ T) i j
      by_cases hS : j∈S <;> simp [mix,Finset.mem_symmDiff,hS,hT]
  have he' := congrArg Matrix.det he
  rw [Matrix.det_mul,det_mix,det_mix] at he'
  exact (det_mix A (S ∆ T)).symm.trans he'.symm

theorem cut_univ (A : Matrix J J K) : cutDet A univ = A.det := by
  let e : ↥(univ : Finset J) ≃ J := ⟨Subtype.val,fun j => ⟨j,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  exact Matrix.det_submatrix_equiv_self e A

theorem pivot_univ (A : Matrix J J K) : pivot A univ = A⁻¹ := by
  have h : mix A univ = A := by ext i j; exact mix_in (mem_univ _)
  have h' : mix A ((univ : Finset J)ᶜ) = 1 := by ext i j; simp [mix]
  unfold pivot
  rw [h,h',mul_one]

theorem tri_det {A : Matrix J J K} (hA : Skew A) {i j : J} (hij : i≠j) :
    cutDet A {i,j} = (A i j)^2 := by
  let b : Fin 2 → ↥({i,j} : Finset J) :=
    fun k => if k=0 then ⟨i,mem_insert_self _ _⟩ else ⟨j,mem_insert_of_mem (mem_singleton_self _)⟩
  have hinj : Function.Injective b := by
    intro x y h
    fin_cases x <;> fin_cases y
    · rfl
    · exact (hij (congrArg (fun k : ↥({i,j} : Finset J) => k.val) h)).elim
    · exact (hij (congrArg (fun k : ↥({i,j} : Finset J) => k.val) h).symm).elim
    · rfl
  have hsurj : Function.Surjective b := by
    rintro ⟨k,hk⟩
    rcases mem_insert.mp hk with e | e
    · exact ⟨0,Subtype.ext e.symm⟩
    · exact ⟨1,Subtype.ext (mem_singleton.mp e).symm⟩
  let e := Equiv.ofBijective b ⟨hinj,hsurj⟩
  unfold cutDet
  rw [←Matrix.det_submatrix_equiv_self e,Matrix.det_fin_two]
  change A i i * A j j - A i j * A j i = _
  rw [skew_diag hA i,skew_diag hA j,hA j i]
  ring

theorem unit_pair {A : Matrix J J K} (hA : Skew A) (hdet : A.det ≠ 0) (i : J) :
    ∃ j, i≠j ∧ ∃ r s : ℤ, Ord (A i j) r ∧ Ord (A⁻¹ j i) s ∧ r+s ≤ 0 := by
  obtain ⟨j,hj,_⟩ : ∃ j : J, ¬ Small (A i j * A⁻¹ j i) ∧ j ∈ (univ : Finset J) := by
    by_contra he
    have h (j : J) (_ : j ∈ (univ : Finset J)) : Small (A i j * A⁻¹ j i) := by
      by_contra hn
      exact he ⟨j,hn,mem_univ _⟩
    have hh := sum_small _ _ h
    have one : (∑ j : J, A i j*A⁻¹ j i) = 1 := by
      rw [←Matrix.mul_apply,Matrix.mul_nonsing_inv A (IsUnit.mk0 _ hdet),Matrix.one_apply,ite_eq_left rfl]
    rw [one] at hh
    exact small_one hh
  have nz : A i j * A⁻¹ j i ≠ 0 := fun h => hj (h.symm ▸ small_zero)
  have ai : A i j ≠ 0 := fun h => nz (by rw [h,zero_mul])
  have bi : A⁻¹ j i ≠ 0 := fun h => nz (by rw [h,mul_zero])
  have ne : i ≠ j := by
    intro h
    subst j
    exact ai (skew_diag hA _)
  obtain ⟨r,hr⟩ := some_ord _ ai
  obtain ⟨s,hs⟩ := some_ord _ bi
  exact ⟨j,ne,r,s,hr,hs,le_of_not_gt (fun hb => hj (ord_small (ord_mul hr hs) hb))⟩

theorem num_exchange {A : Matrix J J K} (hA : Skew A) {v : ℤ} (hv : Ord A.det v) (i : J) :
    ∃ j, i≠j ∧ ∃ a b : ℤ,
      Ord (cutDet A {i,j}) (2*a) ∧ Ord (cutDet A (univ\{i,j})) (v+2*b) ∧ a+b ≤ 0 := by
  have hA0 := nonzero_ord hv
  obtain ⟨j,hij,a,b,ha,hb,hs⟩ := unit_pair hA hA0 i
  have hv' : cutDet A univ ≠ 0 := by rw [cut_univ]; exact hA0
  have hinv : Skew A⁻¹ := by
    have h := pivot_skew hA univ hv'
    rw [pivot_univ] at h
    exact h
  refine ⟨j,hij,a,b,?_,?_,hs⟩
  · rw [tri_det hA hij,pow_two,two_mul]
    exact ord_mul ha ha
  · have hD : (univ : Finset J) ∆ {j,i} = univ\{i,j} := by
      ext k
      simp [Finset.mem_symmDiff,or_comm]
    have he := det_pivot A univ {j,i} hv'
    rw [hD,cut_univ,pivot_univ,tri_det hinv (Ne.symm hij),pow_two] at he
    rw [he,two_mul]
    exact ord_mul hv (ord_mul hb hb)

def sub (A : Matrix J J K) (S : Finset J) : Matrix S S K :=
  A.submatrix (fun x : S => x.val) (fun x : S => x.val)

def lift (S : Finset J) (T : Finset S) : Finset J :=
  T.map ⟨Subtype.val,Subtype.val_injective⟩

theorem in_lift {S : Finset J} {T : Finset S} {x : J} :
    x ∈ lift S T ↔ ∃ h : x∈S, (⟨x,h⟩ : S) ∈ T := by
  constructor
  · intro h
    obtain ⟨⟨x,hx⟩,ht,rfl⟩ := mem_map.mp h
    exact ⟨hx,ht⟩
  · rintro ⟨h,ht⟩
    exact mem_map.mpr ⟨⟨x,h⟩,ht,rfl⟩

theorem lift_pair (S : Finset J) (i j : S) : lift S {i,j} = {i.val,j.val} := by
  simp [lift,Finset.map_insert,Finset.map_singleton]

theorem lift_compl (S : Finset J) (T : Finset S) : lift S (univ\T) = S\lift S T := by
  ext x
  simp only [in_lift,mem_sdiff,mem_univ,true_and]
  constructor
  · rintro ⟨h,hT⟩
    exact ⟨h,fun ⟨h',hT'⟩ => hT hT'⟩
  · rintro ⟨h,h'⟩
    exact ⟨h,fun hT => h' ⟨h,hT⟩⟩

theorem cut_sub (A : Matrix J J K) (S : Finset J) (T : Finset S) :
    cutDet (sub A S) T = cutDet A (lift S T) := by
  let f : ↥T → ↥(lift S T) :=
    fun x => ⟨x.val.val,in_lift.mpr ⟨x.val.property,x.property⟩⟩
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun a : ↥(lift S T) => a.val) h))
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨hx,hxT⟩ := in_lift.mp x.property
    exact ⟨⟨⟨x.val,hx⟩,hxT⟩,Subtype.ext rfl⟩
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  exact Matrix.det_submatrix_equiv_self e (sub A (lift S T))

theorem delta_twice (A B : Finset J) : A ∆ (A ∆ B) = B := by
  ext x
  simp only [Finset.mem_symmDiff]
  tauto

theorem delta_join (A B T : Finset J) (h : T ⊆ A ∆ B) :
    A ∆ ((A ∆ B)\T) = B ∆ T := by
  ext x
  simp only [Finset.mem_symmDiff,mem_sdiff]
  have ht : x∈T → (x∈A ∧ x∉B ∨ x∈B ∧ x∉A) := fun he => mem_symmDiff.mp (h he)
  tauto

theorem algebra_exchange (A : Matrix J J K) (hA : Skew A) (U V : Finset J)
    (u v : ℤ) (hu : Ord (cutDet A U) (2*u)) (hv : Ord (cutDet A V) (2*v))
    (i : J) (hi : i ∈ U ∆ V) :
    ∃ j ∈ U ∆ V, j≠i ∧ ∃ u' v' : ℤ,
      Ord (cutDet A (U ∆ {i,j})) (2*u') ∧ Ord (cutDet A (V ∆ {i,j})) (2*v') ∧ u'+v'≤u+v := by
  let D := U ∆ V
  let B := pivot A U
  have hU := nonzero_ord hu
  have hb : Skew B := pivot_skew hA U hU
  have eq : cutDet A V = cutDet A U * (sub B D).det := by
    have h := det_pivot A U D hU
    rwa [delta_twice U V] at h
  have hw : Ord (sub B D).det (-(2*u)+2*v) := by
    have he : (cutDet A U)⁻¹ * cutDet A V = (sub B D).det := by
      rw [eq,←mul_assoc,inv_mul_cancel₀ hU,one_mul]
    rw [←he]
    exact ord_mul (ord_inv hu) hv
  have hSub : Skew (sub B D) := fun i j => hb i.val j.val
  obtain ⟨j,hij,a,b,hAB,hBB,hab⟩ := num_exchange hSub hw (⟨i,hi⟩ : D)
  have hIJ : j.val≠i := fun h => hij (Subtype.ext h.symm)
  have he : ({i,j.val} : Finset J) ⊆ D := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · exact h.symm ▸ hi
    · exact (mem_singleton.mp h).symm ▸ j.property
  have e1 : cutDet (sub B D) {⟨i,hi⟩,j} = cutDet B {i,j.val} := by rw [cut_sub,lift_pair]
  have e2 : cutDet (sub B D) (univ\{⟨i,hi⟩,j}) = cutDet B (D\{i,j.val}) := by
    rw [cut_sub,lift_compl,lift_pair]
  rw [e1] at hAB
  rw [e2] at hBB
  refine ⟨j.val,j.property,hIJ,u+a,v+b,?_,?_,by omega⟩
  · rw [det_pivot A U {i,j.val} hU,mul_add]
    exact ord_mul hu hAB
  · rw [←delta_join U V {i,j.val} he,det_pivot A U _ hU,mul_add]
    have h := ord_mul hu hBB
    convert h using 1 <;> ring

variable {t : Nat}

def rawDiff (b x : Fin t → Bool) : Finset (Fin t) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun i => x i ≠ b i)

def use (F : Finset (Fin t)) (i : Option (Fin t)) : Prop :=
  i.elim (F.card % 2 = 1) (fun i => i ∈ F)

def padded (F : Finset (Fin t)) : Finset (Option (Fin t)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (use F)

theorem in_pad (F : Finset (Fin t)) (i : Option (Fin t)) :
    i ∈ padded F ↔ use F i := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  unfold padded
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem in_diff (b x : Fin t → Bool) (i : Fin t) :
    i ∈ rawDiff b x ↔ x i ≠ b i := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  unfold rawDiff
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem delta_card {ι : Type} [DecidableEq ι] (A B : Finset ι) :
    (A ∆ B).card + 2*(A∩B).card = A.card+B.card := by
  have h₁ := card_sdiff_add_card_inter A B
  have h₂ := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h₂
  have hDisj : Disjoint (A\B) (B\A) := Finset.disjoint_left.mpr
    (fun x h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1)
  change ((A\B)∪(B\A)).card + _ = _
  rw [card_union_of_disjoint hDisj]
  omega

theorem pad_delta (A B : Finset (Fin t)) : padded (A ∆ B) = padded A ∆ padded B := by
  ext a
  rw [in_pad,mem_symmDiff,in_pad,in_pad]
  cases a
  · change ((A ∆ B).card % 2 = 1) ↔
      (A.card % 2 = 1 ∧ ¬ B.card % 2 = 1) ∨ (B.card % 2 = 1 ∧ ¬ A.card % 2 = 1)
    have h := delta_card A B
    omega
  · exact mem_symmDiff

theorem raw_delta (b x y : Fin t → Bool) :
    rawDiff b x ∆ rawDiff b y = rawDiff x y := by
  ext i
  rw [mem_symmDiff,in_diff,in_diff,in_diff]
  cases b i <;> cases x i <;> cases y i <;> decide

theorem diff_symm (x y : Fin t → Bool) : rawDiff x y = rawDiff y x := by
  ext i
  rw [in_diff,in_diff]
  exact ne_comm

def woNone (T : Finset (Option (Fin t))) : Finset (Fin t) :=
  univ.filter (fun i => some i ∈ T)

theorem woNone_mem {T : Finset (Option (Fin t))} {i : Fin t} :
    i ∈ woNone T ↔ some i ∈ T := by
  simp [woNone]

theorem pad_pair (i j : Option (Fin t)) (h : j≠i) :
    padded (woNone {i,j}) = {i,j} := by
  have someCase (a : Fin t) : some a ∈ padded (woNone {i,j}) ↔ some a ∈ ({i,j} : Finset _) :=
    (in_pad _ _).trans woNone_mem
  ext z
  cases z with
  | some z => exact someCase z
  | none =>
    rw [in_pad]
    change (woNone {i,j}).card % 2 = 1 ↔ none ∈ ({i,j} : Finset _)
    rcases i with _ | a <;> rcases j with _ | b
    · exact (h rfl).elim
    · have he : woNone ({none,some b} : Finset (Option (Fin t))) = {b} := by
        ext x; simp [woNone_mem]
      simp [he]
    · have he : woNone ({some a,none} : Finset (Option (Fin t))) = {a} := by
        ext x; simp [woNone_mem]
      simp [he]
    · have h' : a ≠ b := fun e => h (congrArg some e.symm)
      have he : woNone ({some a,some b} : Finset (Option (Fin t))) = {a,b} := by
        ext x; simp [woNone_mem]
      simp [he,h']

def toggle (T : Finset (Option (Fin t))) (x : Fin t → Bool) (a : Fin t) :=
  if some a ∈ T then !(x a) else x a

theorem toggle_raw (T : Finset (Option (Fin t))) (b x : Fin t → Bool) :
    rawDiff b (toggle T x) = rawDiff b x ∆ woNone T := by
  ext i
  rw [in_diff,mem_symmDiff,in_diff,woNone_mem]
  unfold toggle
  by_cases h : some i∈T <;> cases hx : x i <;> cases hb : b i <;> simp [h,hx,hb]

theorem toggle_padded (i j : Option (Fin t)) (h : j≠i) (b x : Fin t → Bool) :
    padded (rawDiff b (toggle {i,j} x)) = padded (rawDiff b x) ∆ {i,j} := by
  rw [toggle_raw,pad_delta,pad_pair i j h]

def predDet {I : Type} [Fintype I] (A : Matrix I I K) (p : I → Prop) : K :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Matrix.det (A.submatrix (fun i : {u // p u} => i.val) (fun i : {u // p u} => i.val))

def rawMinor (b x : Fin t → Bool) (A : Matrix (Option (Fin t)) (Option (Fin t)) K) : K :=
  predDet A (use (rawDiff b x))

theorem det_change_instances {I : Type} (A : Matrix I I K)
    (dg dh : DecidableEq I) (fg fh : Fintype I) :
    @Matrix.det I dg fg K _ A = @Matrix.det I dh fh K _ A := by
  rw [Subsingleton.elim dg dh,Subsingleton.elim fg fh]

theorem det_from_finset {I : Type} [DecidableEq I] [Fintype I] (A : Matrix I I K)
    (S : Finset I) :
    predDet A (·∈S) = cutDet A S := by
  unfold predDet cutDet
  dsimp only
  exact det_change_instances (I := ↥S) (A.submatrix Subtype.val Subtype.val) _ _ _ _

theorem minor_det (b x : Fin t → Bool) (A : Matrix (Option (Fin t)) (Option (Fin t)) K) :
    rawMinor b x A =
      cutDet A (padded (rawDiff b x)) := by
  unfold rawMinor
  have e : use (rawDiff b x) = (·∈padded (rawDiff b x)) :=
    funext (fun i => propext (in_pad _ _).symm)
  rw [e,det_from_finset]

theorem word_exchange (b x y : Fin t → Bool) (A : Matrix (Option (Fin t)) (Option (Fin t)) K)
    (hA : Skew A) (u v : ℤ)
    (hx : Ord (cutDet A (padded (rawDiff b x))) (2*u))
    (hy : Ord (cutDet A (padded (rawDiff b y))) (2*v))
    (i : Option (Fin t)) (hi : i ∈ padded (rawDiff x y)) :
    ∃ j ∈ padded (rawDiff x y), j≠i ∧ ∃ u' v' : ℤ,
      Ord (cutDet A (padded (rawDiff b (toggle {i,j} x)))) (2*u') ∧
      Ord (cutDet A (padded (rawDiff b (toggle {i,j} y)))) (2*v') ∧ u'+v' ≤ u+v := by
  let U := padded (rawDiff b x)
  let V := padded (rawDiff b y)
  have hD : U ∆ V = padded (rawDiff x y) := by
    unfold U V
    rw [←pad_delta,raw_delta]
  obtain ⟨j,hm,hn,a,d,ha,hd,hB⟩ := algebra_exchange A hA U V u v hx hy i (hD.symm ▸ hi)
  refine ⟨j,hD ▸ hm,hn,a,d,?_,?_,hB⟩
  · rw [toggle_padded i j hn]
    exact ha
  · rw [toggle_padded i j hn]
    exact hd

def toggleWord (i j : Option (Fin t)) (x : Fin t → Bool) (a : Fin t) : Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if some a = i ∨ some a = j then !(x a) else x a

theorem toggleWord_eq (i j : Option (Fin t)) (x : Fin t → Bool) :
    toggleWord i j x = toggle {i,j} x := by
  funext a
  by_cases h : some a = i ∨ some a = j <;> simp [toggleWord,toggle,h]

theorem exact_word_exchange (b x y : Fin t → Bool) (A : Matrix (Option (Fin t)) (Option (Fin t)) K)
    (hA : Skew A) (u v : ℤ) (hx : Ord (rawMinor b x A) (2*u)) (hy : Ord (rawMinor b y A) (2*v))
    (i : Option (Fin t)) (hi : i ∈ padded (rawDiff y x)) :
    ∃ j ∈ padded (rawDiff y x), j≠i ∧ ∃ a c : ℤ,
      Ord (rawMinor b (toggleWord i j x) A) (2*a) ∧
      Ord (rawMinor b (toggleWord i j y) A) (2*c) ∧ a+c≤u+v := by
  have hx' : Ord (cutDet A (padded (rawDiff b x))) (2*u) :=
    (congrArg (fun z : K => Ord z (2*u)) (minor_det b x A)).mp hx
  have hy' : Ord (cutDet A (padded (rawDiff b y))) (2*v) :=
    (congrArg (fun z : K => Ord z (2*v)) (minor_det b y A)).mp hy
  have hD := diff_symm y x
  obtain ⟨j,hj,hn,a,c,hu,hv,hl⟩ := word_exchange b x y A hA u v hx' hy' i (hD ▸ hi)
  refine ⟨j,hD.symm ▸ hj,hn,a,c,?_,?_,hl⟩
  · exact (congrArg (fun z : K => Ord z (2*a)) ((congrArg (fun w => rawMinor b w A)
      (toggleWord_eq i j x)).trans (minor_det b (toggle {i,j} x) A))).mpr hu
  · exact (congrArg (fun z : K => Ord z (2*c)) ((congrArg (fun w => rawMinor b w A)
      (toggleWord_eq i j y)).trans (minor_det b (toggle {i,j} y) A))).mpr hv

end

end PEqualNP.Outside.L_lib_2524_aux

set_option maxHeartbeats 2500000 in
theorem PEqualNP.Outside.L_lib_2524 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let K := FractionRing (Polynomial ℚ)
  let inc := algebraMap (Polynomial ℚ) K
  let ord := fun (u : K) (v : Int) =>
  ∃ p q : Polynomial ℚ, p.eval 0 ≠ 0 ∧ q.eval 0 ≠ 0 ∧
    u * inc q = (inc Polynomial.X)^v * inc p
  ∀ t : Nat,
  let minor := fun (b x : Fin t → Bool) (A : Matrix (Option (Fin t)) (Option (Fin t)) K) =>
    let diff := Finset.univ.filter (fun i : Fin t => x i ≠ b i)
    let use := fun a : Option (Fin t) => a.elim (diff.card % 2 = 1) (fun i => i ∈ diff)
    Matrix.det (A.submatrix (fun i : {u // use u} => i.val) (fun i : {v // use v} => i.val))
  ∀ (b : Fin t → Bool) (A : Matrix (Option (Fin t)) (Option (Fin t)) K),
  (∀ i j, A i j = -A j i) →
  ∀ (x y : Fin t → Bool) (u v : Int),
  ord (minor b x A) (2*u) → ord (minor b y A) (2*v) →
  let diff := Finset.univ.filter (fun i : Fin t => x i ≠ y i)
  let D := Finset.univ.filter (fun i : Option (Fin t) =>
    i.elim (diff.card % 2 = 1) (fun j => j ∈ diff))
  ∀ i ∈ D, ∃ j ∈ D, j ≠ i ∧ ∃ u' v' : Int,
    let toggle := fun (w : Fin t → Bool) (a : Fin t) =>
      if some a = i ∨ some a = j then !(w a) else w a
    ord (minor b (toggle x) A) (2*u') ∧ ord (minor b (toggle y) A) (2*v') ∧
    u'+v' ≤ u+v := by
  dsimp only
  intro t b A ha x y u v hu hv i hi
  exact PEqualNP.Outside.L_lib_2524_aux.exact_word_exchange b x y A ha u v hu hv i hi
