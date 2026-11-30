import Mathlib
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
