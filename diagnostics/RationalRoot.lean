import PEqualNP.Defs

open Polynomial

namespace PEqualNP.Outside.L_gct_239.RationalRoot

/-- A root costing more than half of the total degree has algebraic degree one. -/
theorem rational_of_pressure (x : ℝ) (hx : IsIntegral ℚ x) (qdeg m : ℕ)
    (price : (minpoly ℚ x).natDegree * m ≤ qdeg) (large : qdeg < 2 * m) :
    ∃ r : ℚ, (r : ℝ) = x := by
  let d := minpoly ℚ x
  have pos : 0 < d.natDegree := minpoly.natDegree_pos hx
  have deg : d.natDegree = 1 := by
    by_contra no
    have low : 2 ≤ d.natDegree := by omega
    have h := Nat.mul_le_mul_right m low
    change d.natDegree * m ≤ qdeg at price
    omega
  have lin : d = C (d.coeff 0) + C (d.coeff 1) * X := by
    conv_lhs => rw [d.as_sum_range_C_mul_X_pow,deg]
    norm_num [Finset.sum_range_succ]
  have monic : d.coeff 1=1 := by
    rw [← deg]
    exact minpoly.monic hx
  have ev : aeval x d = 0 := minpoly.aeval ℚ x
  rw [lin] at ev
  simp only [map_add,map_mul,aeval_C,aeval_X,monic,map_one,one_mul] at ev
  refine ⟨-d.coeff 0,?_⟩
  push_cast
  change (d.coeff 0 : ℝ) + x = 0 at ev
  linarith

end PEqualNP.Outside.L_gct_239.RationalRoot
