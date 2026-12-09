import Mathlib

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
