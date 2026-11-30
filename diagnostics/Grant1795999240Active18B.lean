import PEqualNP.Outside.L_meta_10006
namespace RawProfile
open Finset PEqualNP.Outside.L_meta_10006
open scoped BigOperators

set_option maxRecDepth 8192 in
private theorem diagonal : ∀ p q : V, ∑ j, (zeroEntry matrix p j:ℤ)*code q j
    = if p=q then 25 else 0 := by
  intro p
  fin_cases p <;> decide +kernel

def hit {k : ℕ} (R : Fin k → Box) (p q : V) : ℕ :=
  ∑ j, if matrix q j then extra matrix R p j else 0

theorem hit_le {k : ℕ} (R : Fin k → Box) (p q : V) : hit R p q ≤ rowLoad matrix R p := by
  apply Finset.sum_le_sum
  intro j _
  split <;> omega

theorem own {k : ℕ} (R : Fin k → Box) (good : ∀ t, plain (R t)) (p : V) : hit R p p=0 := by
  apply Finset.sum_eq_zero
  intro j _
  cases h : matrix p j with
  | false => simp [h]
  | true =>
    have z : multiplicity R p j=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨hp,hj⟩ := (Finset.mem_filter.mp ht).2
      have := good t p hp j hj
      simp_all
    simp [h,extra,z]

def left {k : ℕ} (R : Fin k → Box) (p : V) (t : Fin k) : ℤ := if p∈(R t).1 then 1 else 0
def right {k : ℕ} (R : Fin k → Box) (t : Fin k) (q : V) : ℤ :=
  ∑ j, if j∈(R t).2 then code q j else 0

theorem slots {k : ℕ} (R : Fin k → Box) (p q : V) :
    ∑ t, left R p t * right R t q = ∑ j, (multiplicity R p j:ℤ)*code q j := by
  unfold right
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [multiplicity,Finset.card_filter,Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  by_cases a : p∈(R t).1 <;> by_cases b : j∈(R t).2 <;> simp [left,a,b]

theorem profile {k : ℕ} (R : Fin k → Box) (good : ∀ t, plain (R t))
    (covers : ∀ i j, matrix i j = false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2)
    (p q : V) : ∑ t, left R p t*right R t q =
    (if p=q then 25 else 0)+(rowLoad matrix R p:ℤ)-5*(hit R p q:ℤ) := by
  rw [slots]
  simp_rw [multiplicity_eq matrix R good covers,Nat.cast_add,add_mul]
  rw [Finset.sum_add_distrib,diagonal]
  have ee : ∑ j, (extra matrix R p j:ℤ)*code q j =
      (rowLoad matrix R p:ℤ)-5*(hit R p q:ℤ) := by
    simp only [rowLoad,hit,Nat.cast_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases h : matrix q j <;> simp [PEqualNP.Outside.L_meta_10006.code,h] <;> ring
  rw [ee]
  ring
end RawProfile
namespace CleanBlock
open Finset LinearMap Module Submodule
theorem factor_of_rank_le {n m K : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (h : A.rank ≤ K) :
    ∃ (rowVec : Fin K → Fin n → ℝ) (colVec : Fin K → Fin m → ℝ),
      ∀ i j, A i j = ∑ k : Fin K, rowVec k i * colVec k j := by
  let r := A.rank
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range A.mulVecLin)
    (rfl : Module.finrank ℝ (LinearMap.range A.mulVecLin) = r)
  have hcol : ∀ j : Fin m, (fun i => A i j) ∈ LinearMap.range A.mulVecLin := by
    intro j
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp [Matrix.mulVec_single]
  let rowVec : Fin K → Fin n → ℝ := fun k i =>
    if hk : k.val < r then (b ⟨k.val, hk⟩).val i else 0
  let colVec : Fin K → Fin m → ℝ := fun k j =>
    if hk : k.val < r then b.repr ⟨fun i => A i j, hcol j⟩ ⟨k.val, hk⟩ else 0
  refine ⟨rowVec, colVec, fun i j => ?_⟩
  have hrepr : ∑ t : Fin r, (b.repr ⟨fun i => A i j, hcol j⟩ t) • (b t) =
      ⟨fun i => A i j, hcol j⟩ := b.sum_repr ⟨fun i => A i j, hcol j⟩
  have heval : A i j = ∑ t : Fin r, (b t).val i * b.repr ⟨fun i => A i j, hcol j⟩ t := by
    have h1 := congrArg (fun (v : LinearMap.range A.mulVecLin) => v.val i) hrepr
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun t _ => mul_comm _ _
  rw [heval]
  symm
  have hfilt : ∑ k : Fin K, rowVec k i * colVec k j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin K => k.val < r), rowVec k i * colVec k j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hnk
    rw [Finset.mem_filter] at hnk
    have hge : ¬ k.val < r := fun hk => hnk ⟨Finset.mem_univ k, hk⟩
    simp [rowVec, colVec, hge]
  rw [hfilt]
  refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro k1 _ k2 _ heq
    exact Fin.ext (Fin.mk.inj heq)
  · intro t _
    refine ⟨⟨t.val, Nat.lt_of_lt_of_le t.isLt h⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩
  · intro k hk
    have hlt : k.val < r := (Finset.mem_filter.mp hk).2
    simp only [rowVec, colVec, hlt, dite_true]
    rfl


abbrev X := Fin 17 → ℝ
abbrev Y := Fin 14 → ℝ
abbrev W := X × Y

variable {K : Type*} [Field K]
theorem injected {A B : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B] (f : A →ₗ[K] B)
    (inj : Function.Injective f) : finrank K A ≤ finrank K B := by
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr inj] at h
  have le := Submodule.finrank_mono (show LinearMap.range f ≤ (⊤ : Submodule K B) from le_top)
  have eqn : finrank K (LinearMap.range f) = finrank K A := by simpa using h
  rw [eqn] at le
  simpa using le


set_option backward.isDefEq.respectTransparency false in
theorem activeRank (F : W →ₗ[ℝ] W) (A : Matrix (Fin 17) (Fin 17) ℝ)
    (budget : finrank ℝ (range F) ≤ 17)
    (bottom : ∀ x : W, (F x).2 = (25:ℝ) • x.2)
    (corner : ∀ x : X, (F (x,0)).1 = A.mulVecLin x) : A.rank ≤ 3 := by
  let g : range F →ₗ[ℝ] Y := (LinearMap.snd ℝ X Y).comp (range F).subtype
  have onto : Function.Surjective g := by
    intro y
    let z : W := (0,(1/25:ℝ) • y)
    refine ⟨⟨F z, ⟨z,rfl⟩⟩,?_⟩
    change (F z).2=y
    rw [bottom]
    simp [z,smul_smul]
  have im : finrank ℝ (range g)=14 := by
    rw [LinearMap.range_eq_top.mpr onto]
    simp [Y,Module.finrank_pi]
  have member (y : range A.mulVecLin) : ((y.val,0) : W) ∈ range F := by
    obtain ⟨x,hx⟩ := y.property
    refine ⟨(x,0), Prod.ext ?_ ?_⟩
    · exact (corner x).trans hx
    · simp [bottom]
  let lift : range A.mulVecLin →ₗ[ℝ] ker g :=
    { toFun := fun y => ⟨⟨(y.val,0),member y⟩,rfl⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change (0:Y)=0+0
          simp
      map_smul' := by
        intro m y
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change (0:Y)=m • 0
          simp }
  have inj : Function.Injective lift := by
    intro a b h
    exact Subtype.ext (congrArg (fun t : ker g => t.val.val.1) h)
  have l : A.rank ≤ finrank ℝ (ker g) := injected (K:=ℝ) lift inj
  have d := g.finrank_range_add_finrank_ker
  omega
theorem coordinates (F : W →ₗ[ℝ] W) (A : Matrix (Fin 17) (Fin 17) ℝ)
    (budget : finrank ℝ (range F) ≤ 17) (bottom : ∀ x : W, (F x).2=(25:ℝ) • x.2)
    (corner : ∀ x : X, (F (x,0)).1 = A.mulVecLin x) :
    ∃ x y : Fin 17 → Fin 3 → ℝ, ∀ i j, ∑ t, x i t*y j t = A i j := by
  obtain ⟨u,v,rep⟩ := factor_of_rank_le A (activeRank F A budget bottom corner)
  exact ⟨fun i t => u t i,fun j t => v t j,fun i j => (rep i j).symm⟩
end CleanBlock
namespace PEqualNP.Outside.PeakFeatures
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
abbrev V := Fin 17
abbrev E := EuclideanSpace ℝ V
abbrev Box := Finset V × Finset V
noncomputable def basisVector (j : V) : E := EuclideanSpace.basisFun V ℝ j
theorem basis_apply (j k : V) : basisVector j k = if k=j then 1 else 0 := by
  simp [basisVector,EuclideanSpace.basisFun_apply,PiLp.single_apply,eq_comm]
theorem trace_reflect (K : Submodule ℝ E) :
    ∑ j : V, (K.reflection (basisVector j)) j = 2*(Module.finrank ℝ K : ℝ)-17 := by
  classical
  let P := K.orthogonalProjectionOnto.toLinearMap
  have comp : P.comp K.subtype = LinearMap.id := by
    ext x
    simp [P]
  have fe : K.reflection.toLinearEquiv.toLinearMap = (2:ℝ) • (K.subtype.comp P) - LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (2 : ℕ) • K.starProjection x - x = (2 : ℝ) • (K.orthogonalProjectionOnto x : E) - x
    rw [two_smul,two_smul]
    rfl
  have tr := LinearMap.trace_comp_comm' P K.subtype
  rw [comp,LinearMap.trace_id] at tr
  have diagon : ∀ (f : E →ₗ[ℝ] E), (∑ j : V, (f (basisVector j)) j) = LinearMap.trace ℝ E f := by
    intro f
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun V ℝ).toBasis]
    simp [Matrix.trace,Matrix.diag,LinearMap.toMatrix_apply,basisVector]
  change (∑ j : V, (K.reflection.toLinearEquiv.toLinearMap (basisVector j)) j) = _
  rw [diagon K.reflection.toLinearEquiv.toLinearMap,fe]
  simp [tr,LinearMap.trace_id]
theorem basis_inner (j : V) (x : E) : ⟪basisVector j, x⟫ = x j := by
  simp [basisVector, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

theorem trace_projection (K : Submodule ℝ E) :
    ∑ j : V, (K.starProjection (basisVector j)) j = Module.finrank ℝ K := by
  classical
  have h := trace_reflect K
  have entry (j : V) : (K.reflection (basisVector j)) j =
      2 * (K.starProjection (basisVector j)) j - 1 := by
    rw [K.reflection_apply]
    simp [PiLp.sub_apply, PiLp.smul_apply, basis_apply, nsmul_eq_mul]
  simp_rw [entry] at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  norm_num at h
  linarith

theorem coord_sq_le (K : Submodule ℝ E) (j : V) {x : E} (hx : x ∈ K) :
    (x j)^2 ≤ (K.starProjection (basisVector j)) j * ‖x‖^2 := by
  let b := basisVector j
  have eq : x j = ⟪K.starProjection b, x⟫ := by
    have h := K.starProjection_inner_eq_zero b x hx
    rwa [inner_sub_left, sub_eq_zero, show ⟪b, x⟫ = x j from basis_inner j x] at h
  have diag : ‖K.starProjection b‖^2 = (K.starProjection b) j := by
    have h := K.starProjection_inner_eq_zero b (K.starProjection b) (K.starProjection_apply_mem b)
    rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq,
        show ⟪b, K.starProjection b⟫ = (K.starProjection b) j from basis_inner j _] at h
    exact h.symm
  calc
    (x j)^2 = |⟪K.starProjection b, x⟫|^2 := by rw [sq_abs, ← eq]
    _ ≤ (‖K.starProjection b‖ * ‖x‖)^2 := by
      gcongr
      exact abs_real_inner_le_norm _ _
    _ = _ := by rw [mul_pow, diag]


def ev (j : V) : E →ₗ[ℝ] ℝ := (EuclideanSpace.basisFun V ℝ).toBasis.coord j
theorem ev_apply (j : V) (v : E) : ev j v = v j := rfl
def mon (b : Fin 3 → ℝ) : Fin 10 → ℝ := ![1,b 0,b 1,b 2,(b 0)^2,(b 1)^2,(b 2)^2,
  b 0*b 1,b 0*b 2,b 1*b 2]
def poly (d z : ℝ) : ℝ := 2*((3*d+2*z)/5)^2-d^2
def weights (d : ℝ) (a : Fin 3 → ℝ) : Fin 10 → ℝ :=
  ![poly d 0, 24*d*a 0/25, 24*d*a 1/25, 24*d*a 2/25,
    8*(a 0)^2/25, 8*(a 1)^2/25, 8*(a 2)^2/25,
    16*a 0*a 1/25, 16*a 0*a 2/25, 16*a 1*a 2/25]
theorem polynomial (d : ℝ) (a b : Fin 3 → ℝ) :
    ∑ t, weights d a t * mon b t = poly d (∑ j, a j * b j) := by
  simp [weights,mon,poly,Fin.sum_univ_succ]
  <;> ring
def feature (y : V → Fin 3 → ℝ) (t : Fin 10) : E := WithLp.toLp 2 (fun j => mon (y j) t)
def signal (y : V → Fin 3 → ℝ) (d : ℝ) (a : Fin 3 → ℝ) : E :=
  ∑ t, weights d a t • feature y t
theorem signal_apply (y : V → Fin 3 → ℝ) (d : ℝ) (a : Fin 3 → ℝ) (j : V) :
    signal y d a j = poly d (∑ t, a t * y j t) := by
  change ev j (∑ t, weights d a t • feature y t) = _
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,ev_apply]
  exact polynomial d a (y j)

theorem projection (y x : V → Fin 3 → ℝ) (d : V → ℕ)
    (diag : ∀ i, poly (d i) (∑ t, x i t*y i t) = ((d i:ℝ)^2+40*(d i:ℝ)+200))
    (off : ∀ i j, i≠j → (poly (d i) (∑ t, x i t*y j t))^2 ≤ (d i:ℝ)^4) :
    ∃ v : V → ℝ, (∑ i, v i) ≤ 10 ∧ ∀ i,
      ((d i:ℝ)^2+40*(d i:ℝ)+200)^2 ≤ v i * (((d i:ℝ)^2+40*(d i:ℝ)+200)^2+16*(d i:ℝ)^4) := by
  classical
  let K := Submodule.span ℝ (Set.range (feature y))
  let v : V → ℝ := fun i => (K.starProjection (basisVector i)) i
  have dim : Module.finrank ℝ K ≤ 10 := by
    simpa [K,Set.finrank] using (finrank_range_le_card (R:=ℝ) (feature y))
  refine ⟨v,?_,?_⟩
  · change (∑ i, (K.starProjection (basisVector i)) i) ≤ 10
    rw [trace_projection]
    exact_mod_cast dim
  · intro i
    let z := signal y (d i) (x i)
    have mem : z∈K := Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self t))
    have zi : z i=(d i:ℝ)^2+40*(d i:ℝ)+200 := (signal_apply _ _ _ _).trans (diag i)
    have fee := coord_sq_le K i mem
    change (z i)^2 ≤ v i * ‖z‖^2 at fee
    have nonneg : 0 ≤ v i := by
      by_contra! neg
      have h := mul_nonpos_of_nonpos_of_nonneg (le_of_lt neg) (sq_nonneg ‖z‖)
      have zpos : 0 < (z i)^2 := by rw [zi]; positivity
      linarith
    have part := Finset.sum_erase_add (univ : Finset V) (fun j => (z j)^2) (mem_univ i)
    have subs : (∑ j ∈ (univ : Finset V).erase i, (z j)^2) ≤ 16*(d i:ℝ)^4 := by
      calc _ ≤ ∑ _j ∈ (univ : Finset V).erase i, (d i:ℝ)^4 := by
              apply sum_le_sum
              intro j hj
              simpa only [z,signal_apply] using off i j (Ne.symm (Finset.ne_of_mem_erase hj))
           _ = _ := by simp [Finset.card_erase_of_mem,nsmul_eq_mul,V]
    have ns : ‖z‖^2 ≤ ((d i:ℝ)^2+40*(d i:ℝ)+200)^2+16*(d i:ℝ)^4 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs,sq_abs,Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (z j))]
      rw [zi] at part
      linarith
    rw [zi] at fee
    exact fee.trans (mul_le_mul_of_nonneg_left ns nonneg)
end
end PEqualNP.Outside.PeakFeatures

namespace PEqualNP.Outside.PeakPrice
open Finset
open scoped BigOperators
def peak (d : ℕ) := d*d+40*d+200
def denominator (d : ℕ) := (peak d)^2+16*d^4
def tariff (d : ℕ) := 100000-2913*d

private theorem table (d : Fin 246) :
    tariff d.val * denominator d.val ≤ 100000 * (peak d.val)^2 := by
  revert d
  decide +kernel

theorem localFee (d : ℕ) (h : d ≤ 245) (v : ℝ)
    (project : ((peak d : ℕ) : ℝ)^2 ≤ v*(denominator d : ℝ)) :
    100000 - 2913*(d : ℝ) ≤ 100000*v := by
  have n := table ⟨d,by omega⟩
  change tariff d * denominator d ≤ 100000*(peak d)^2 at n
  have nr : (tariff d : ℝ)*(denominator d : ℝ) ≤ 100000*((peak d : ℕ) : ℝ)^2 := by exact_mod_cast n
  have nu : 100000 ≤ tariff d + 2913*d := by unfold tariff; omega
  have ru : (100000:ℝ) ≤ (tariff d : ℝ)+2913*(d : ℝ) := by exact_mod_cast nu
  have posN : 0 < denominator d := by unfold denominator peak; positivity
  have pos : (0:ℝ) < denominator d := by exact_mod_cast posN
  have bound : (tariff d : ℝ) ≤ 100000*v := by
    apply le_of_mul_le_mul_right _ pos
    nlinarith only [nr,project]
  linarith

theorem seventeen (d : Fin 17 → ℕ) (v : Fin 17 → ℝ) (mass : ∑ i, d i ≤ 240)
    (project : ∀ i, ((peak (d i) : ℕ) : ℝ)^2 ≤ v i*(denominator (d i) : ℝ)) :
    10 < ∑ i, v i := by
  have le (i : Fin 17) : d i ≤ 245 := by
    have := Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have total := Finset.sum_le_sum (s:=univ) (fun (i : Fin 17) _ => localFee (d i) (le i) (v i) (project i))
  have m : (∑ i, (d i : ℝ)) ≤ 240 := by exact_mod_cast mass
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at total
  norm_num at total
  linarith

theorem offDiagonal (d h : ℝ) (lo : 0 ≤ h) (hi : h ≤ d) :
    (2*(d-2*h)^2-d^2)^2 ≤ d^4 := by
  have u : 0 ≤ h*(d-h) := mul_nonneg lo (by linarith)
  have p : 0 ≤ (d-2*h)^2 := sq_nonneg _
  have a : -d^2 ≤ 2*(d-2*h)^2-d^2 := by linarith
  have b : 2*(d-2*h)^2-d^2 ≤ d^2 := by nlinarith only [u]
  nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
end PEqualNP.Outside.PeakPrice

namespace PEqualNP.Outside.PeakCollision
open Finset PEqualNP.Outside.PeakFeatures
open scoped BigOperators
theorem cannotFactor (x y : Fin 17 → Fin 3 → ℝ) (d : Fin 17 → ℕ)
    (h : Fin 17 → Fin 17 → ℝ) (mass : ∑ i, d i ≤ 240)
    (nonneg : ∀ i j, 0 ≤ h i j) (upper : ∀ i j, h i j ≤ (d i:ℝ)) (own : ∀ i, h i i=0)
    (values : ∀ i j, ∑ t, x i t*y j t = (if i=j then 25 else 0)+(d i:ℝ)-5*h i j) : False := by
  have diag (i : Fin 17) : poly (d i) (∑ t, x i t*y i t)=(d i:ℝ)^2+40*(d i:ℝ)+200 := by
    rw [values,if_pos rfl,own]
    unfold poly
    ring
  have off (i j : Fin 17) (ne : i≠j) : (poly (d i) (∑ t, x i t*y j t))^2 ≤ (d i:ℝ)^4 := by
    rw [values,if_neg ne,zero_add]
    convert PeakPrice.offDiagonal (d i) (h i j) (nonneg i j) (upper i j) using 1 <;> unfold poly <;> ring
  obtain ⟨v,top,fees⟩ := projection y x d diag off
  have tax := PeakPrice.seventeen d v mass (fun i => by
    simpa [PeakPrice.peak,PeakPrice.denominator,pow_two] using fees i)
  linarith
end PEqualNP.Outside.PeakCollision

namespace DenseParity
open Finset PEqualNP.Outside.L_meta_10006
open scoped BigOperators

def minCaps (a b : ℕ) : Prop :=
  (a=1 → b≤25) ∧ (a=2 → b≤20) ∧ (a=3 → b≤16) ∧ (a=4 → b≤13) ∧ (a=5 → b≤11)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem data : ∀ a b : Fin 32, minCaps a.val b.val → minCaps b.val a.val →
    56 ≤ a.val*b.val → a.val*b.val ≤ 60 →
    a.val*(b.val % 2) ≤ 2*(60-a.val*b.val) := by
  unfold minCaps
  decide +kernel

theorem parityFee (A B : Finset V) (good : Area.Moments.EmptyRectangle matrix A B)
    (large : 56 ≤ A.card*B.card) : A.card*(B.card%2) ≤ 2*(60-A.card*B.card) := by
  have get {I : V → V → Bool} (X Y : Finset V) (deg : Area.Moments.rowDegree I)
      (join : Area.Moments.uniqueJoin I) (rect : Area.Moments.EmptyRectangle I X Y) :
      minCaps X.card Y.card := by
    obtain ⟨a,b,c,d,e,_⟩ := Area.Moments.cap_small I X Y deg join rect
    exact ⟨a,b,c,d,e⟩
  have smallA : A.card < 32 := by have := Finset.card_le_univ A; simpa using (Nat.lt_succ_of_le this)
  have smallB : B.card < 32 := by have := Finset.card_le_univ B; simpa using (Nat.lt_succ_of_le this)
  exact data ⟨A.card,smallA⟩ ⟨B.card,smallB⟩
    (get A B Area.matrix_row_degree Area.matrix_row_join good)
    (get B A Area.matrix_col_degree Area.matrix_col_join (fun i hi j hj => good j hj i hi))
    large (Area.matrix_area_le_60 A B good)

theorem dense {k : ℕ} (R : Fin k → Box) (cap : k ≤ 17) (good : ∀ t, plain (R t))
    (covers : ∀ i j, matrix i j = false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2)
    (high : 241 ≤ ∑ i, rowLoad matrix R i) : evenCount matrix R ≤ 8 := by
  have total := total_deficit R good
  have load := row_total_load R good covers row_counts
  have budget : (∑ t, deficit (boxSize (R t))) ≤ 4 := by omega
  have fees (t : Fin k) : (R t).1.card*((R t).2.card%2) ≤ 2*deficit (boxSize (R t)) := by
    have b := Finset.single_le_sum (f:=fun u => deficit (boxSize (R u))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    change 60-(R t).1.card*(R t).2.card ≤ _ at b
    exact parityFee _ _ (good t) (by omega)
  have sumFee := Finset.sum_le_sum (s:=univ) (fun t _ => fees t)
  rw [← Finset.mul_sum] at sumFee
  have bound := even_count_le matrix R (row_load R good covers row_counts)
  omega
end DenseParity

namespace SeventeenSites
open Finset LinearMap Module PEqualNP.Outside.L_meta_10006
open scoped BigOperators
theorem stacked {k : ℕ} (h : k ≤ 17) (L : Matrix (Fin 17) (Fin k) ℝ)
    (C : Matrix (Fin 14) (Fin k) ℝ) (T : Matrix (Fin k) (Fin 17) ℝ)
    (D : Matrix (Fin k) (Fin 14) ℝ) (zero : C*T = 0) (identity : C*D = (25:ℝ) • 1) :
    ∃ x y : Fin 17 → Fin 3 → ℝ, ∀ i j, ∑ t, x i t*y j t = (L*T) i j := by
  let inp : CleanBlock.W →ₗ[ℝ] (Fin k → ℝ) :=
    T.mulVecLin.comp (LinearMap.fst ℝ _ _) + D.mulVecLin.comp (LinearMap.snd ℝ _ _)
  let out : (Fin k → ℝ) →ₗ[ℝ] CleanBlock.W := L.mulVecLin.prod C.mulVecLin
  let F := out.comp inp
  have budget : finrank ℝ (range F) ≤ 17 := by
    have sub : range F ≤ range out := by rintro z ⟨a,rfl⟩; exact ⟨inp a,rfl⟩
    have b := (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le out)
    simpa [Module.finrank_pi] using b.trans (by simpa [Module.finrank_pi] using h)
  apply CleanBlock.coordinates F (L*T) budget
  · intro w
    change C.mulVecLin (T.mulVecLin w.1 + D.mulVecLin w.2) = _
    rw [map_add,←LinearMap.comp_apply,←Matrix.mulVecLin_mul,zero]
    have hh : C.mulVecLin (D.mulVecLin w.2) = ((25:ℝ) • (1 : Matrix (Fin 14) (Fin 14) ℝ)).mulVecLin w.2 := by
      rw [←identity,Matrix.mulVecLin_mul,LinearMap.comp_apply]
    rw [hh]
    simp
  · intro x
    change L.mulVecLin (T.mulVecLin x + D.mulVecLin 0) = _
    simp [Matrix.mulVecLin_mul]

private theorem subsum {n : ℕ} (f : Fin n ↪ V) (w : V → ℕ) :
    ∑ i, w (f i) ≤ ∑ p, w p := by
  have b := Finset.sum_le_sum_of_subset (f:=w)
      (show (univ : Finset (Fin n)).image f ⊆ univ from Finset.subset_univ _)
  rw [Finset.sum_image (fun _ _ _ _ h => f.injective h)] at b
  exact b

theorem noClean14 {k : ℕ} (R : Fin k → Box) (cap : k ≤ 17) (good : ∀ t, plain (R t))
    (covers : ∀ i j, matrix i j = false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2)
    (a : Fin 17 ↪ V) (c : Fin 14 ↪ V) (dis : ∀ i j, c i ≠ a j)
    (clean : ∀ i, rowLoad matrix R (c i)=0) : False := by
  classical
  let d := rowLoad matrix R
  have mass : ∑ i, d i ≤ 240 := by
    by_contra! high
    have bound := DenseParity.dense R cap good covers (by omega)
    let p : V → ℕ := fun i => if d i % 2 = 0 then 1 else 0
    have cnt := subsum c p
    change _ ≤ evenCount matrix R at cnt
    have each (j : Fin 14) : p (c j) = 1 := by simp [p,d,clean]
    simp only [each,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at cnt
    omega
  let ll {n : ℕ} (v : Fin n → V) : Matrix (Fin n) (Fin k) ℝ :=
    fun i t => (RawProfile.left R (v i) t : ℝ)
  let rr {n : ℕ} (v : Fin n → V) : Matrix (Fin k) (Fin n) ℝ :=
    fun t i => (RawProfile.right R t (v i) : ℝ)
  have rec {n m : ℕ} (v : Fin n → V) (w : Fin m → V) (i j) :
      (ll v*rr w) i j = (if v i=w j then (25:ℝ) else 0)+(d (v i):ℝ)-5*(RawProfile.hit R (v i) (w j):ℝ) := by
    change ∑ t, (RawProfile.left R (v i) t:ℝ)*(RawProfile.right R t (w j):ℝ) = _
    have h := RawProfile.profile R good covers (v i) (w j)
    by_cases e : v i=w j <;> simp only [e,if_true,if_false] at h ⊢ <;> exact_mod_cast h
  have cz (i : Fin 14) (q : V) : RawProfile.hit R (c i) q=0 := by
    have h := RawProfile.hit_le R (c i) q
    rw [clean] at h
    omega
  have zero : ll c*rr a=0 := by
    ext i j
    simp [rec,dis,cz,d,clean]
  have diag : ll c*rr c=(25:ℝ) • 1 := by
    ext i j
    by_cases eq : i=j <;> simp [rec,cz,d,clean,Matrix.one_apply,eq,c.injective.eq_iff]
  obtain ⟨x,y,fact⟩ := stacked cap (ll a) (ll c) (rr a) (rr c) zero diag
  apply PEqualNP.Outside.PeakCollision.cannotFactor x y (fun i => d (a i))
    (fun i j => (RawProfile.hit R (a i) (a j):ℝ)) ((subsum a d).trans mass)
  · intros; positivity
  · intro i j; exact_mod_cast RawProfile.hit_le R (a i) (a j)
  · intro i; simp [RawProfile.own R good]
  · intro i j; simpa only [fact,rec,a.injective.eq_iff]
end SeventeenSites
namespace SeventeenSites
open Finset PEqualNP.Outside.L_meta_10006

theorem activeEighteen {k : ℕ} (R : Fin k → Box) (cap : k ≤ 17) (good : ∀ t, plain (R t))
    (covers : ∀ i j, matrix i j = false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2) :
    18 ≤ (univ.filter (fun i : V => 0 < rowLoad matrix R i)).card := by
  classical
  let S := univ.filter (fun i : V => 0 < rowLoad matrix R i)
  change 18 ≤ S.card
  by_contra! small
  have large : 14 ≤ Sᶜ.card := by
    rw [Finset.card_compl]
    have card : Fintype.card V=31 := Fintype.card_fin _
    omega
  obtain ⟨C,subC,sizeC⟩ := Finset.exists_subset_card_eq large
  have sizeA : Cᶜ.card=17 := by simp [Finset.card_compl,sizeC,V]
  let cc : Fin 14 ≃ ↥C := (Fintype.equivFinOfCardEq (by simpa using sizeC)).symm
  let aa : Fin 17 ≃ ↥(Cᶜ) := (Fintype.equivFinOfCardEq (by simpa using sizeA)).symm
  let c : Fin 14 ↪ V := cc.toEmbedding.trans (Function.Embedding.subtype _)
  let a : Fin 17 ↪ V := aa.toEmbedding.trans (Function.Embedding.subtype _)
  have dis (i : Fin 14) (j : Fin 17) : c i ≠ a j := by
    have hh := (cc i).property
    have nh := Finset.mem_compl.mp (aa j).property
    exact fun h => nh (h ▸ hh)
  have clean (i : Fin 14) : rowLoad matrix R (c i) = 0 := by
    have nope := Finset.mem_compl.mp (subC (cc i).property)
    have ne : ¬ 0 < rowLoad matrix R (c i) := fun h => nope (Finset.mem_filter.mpr ⟨mem_univ _,h⟩)
    omega
  exact noClean14 R cap good covers a c dis clean
end SeventeenSites
