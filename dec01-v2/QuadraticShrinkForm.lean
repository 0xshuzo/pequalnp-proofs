import Mathlib

namespace AndreevFloor

/-- The expected shrinkage law with a standard-deviation term implies the
hypothesis used by the balanced-cubic join, with a universal change in c. -/
theorem quadratic_from_sqrt {c p L expected : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L)
    (bound : expected ≤ c*(p^2*L + p*Real.sqrt L)) :
    expected ≤ (2*c)*(p^2*L+1) := by
  have t := sq_nonneg (p*Real.sqrt L-1)
  have e : (p*Real.sqrt L)^2 = p^2*L := by rw [mul_pow,Real.sq_sqrt hL]
  have z : 0 ≤ (p*Real.sqrt L)^2 - 2*(p*Real.sqrt L)+1 := by nlinarith only [t]
  rw [e] at z
  have easier : p^2*L+p*Real.sqrt L ≤ 2*(p^2*L+1) := by
    nlinarith [mul_nonneg (sq_nonneg p) hL]
  calc
    _ ≤ _ := bound
    _ ≤ c*(2*(p^2*L+1)) := mul_le_mul_of_nonneg_left easier hc
    _ = _ := by ring

end AndreevFloor
