import PEqualNP.Outside.L_meta_10006

namespace PEqualNP.Outside.L_meta_10008.CommonSpan
open PEqualNP.Outside.L_meta_10006 Finset
open scoped BigOperators

theorem ledger {k : ℕ} (T : (V → ℝ) →ₗ[ℝ] E) (basis : Fin k → V → ℝ)
    (gain : Fin k → V → ℝ) (cost : V → ℝ)
    (Y : V → E) (hy : ∀ j, Y j = T (∑ t, gain t j • basis t))
    (nz : ∀ j, 0 < ‖Y j‖^2)
    (charge : ∀ j, cost j * ‖Y j‖^2 ≤ ((Y j) j)^2) :
    (∑ j, cost j) ≤ (k : ℝ) := by
  let K := Submodule.span ℝ (Set.range (fun t => T (basis t)))
  have mem (j : V) : Y j ∈ K := by
    rw [hy, map_sum]
    simp only [map_smul]
    exact Submodule.sum_mem K (fun t _ => Submodule.smul_mem K _ (Submodule.subset_span (Set.mem_range_self t)))
  have each (j : V) : cost j ≤ (K.starProjection (basisVector j)) j := by
    have pr := coord_sq_le K j (mem j)
    change ((Y j) j)^2 ≤ (K.starProjection (basisVector j)) j * ‖Y j‖^2 at pr
    exact le_of_mul_le_mul_right ((charge j).trans pr) (nz j)
  have bd := sum_le_sum (fun j (_ : j ∈ (univ : Finset V)) => each j)
  rw [trace_projection] at bd
  have dim : Module.finrank ℝ K ≤ k := by
    simpa [K,Set.finrank] using (finrank_range_le_card (R:=ℝ) (fun t : Fin k => T (basis t)))
  exact bd.trans (by exact_mod_cast dim)

end PEqualNP.Outside.L_meta_10008.CommonSpan
