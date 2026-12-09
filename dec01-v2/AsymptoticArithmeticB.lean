import Mathlib

namespace MatchingRectangleFloor

/-- The fixed-size corruption estimate and the established linear theorem together give
asymptotic coefficient 1280, with only a logarithmic additive term. -/
theorem logarithmic_refinement (m d : ℕ) (coarse : m ≤ 3400*d+13000)
    (loss : 16 ≤ m → 2^(m/16/80) ≤ 540 * 2^d * (2*(m/16)+1)) :
    m ≤ 1280*d + 1280*Nat.log 2 (d+1) + 26879 := by
  by_cases small : m < 16
  · omega
  let k := Nat.log 2 (d+1)
  have width : 2*(m/16)+1 ≤ 1626*(d+1) := by omega
  have zoom : d+1 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have p : 0 < (2:ℕ)^d := by positivity
  have room : (540*1626:ℕ)<2^20 := by decide
  have estimate : 2^(m/16/80) < 2^(d+k+21) := calc
    2^(m/16/80) ≤ 540 * 2^d * (2*(m/16)+1) := loss (by omega)
    _ ≤ 540 * 2^d * (1626*(d+1)) := Nat.mul_le_mul_left _ width
    _ = (540*1626) * (2^d*(d+1)) := by ring
    _ < 2^20 * (2^d*(d+1)) := Nat.mul_lt_mul_of_pos_right room (by positivity)
    _ ≤ 2^20 * (2^d*2^(k+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ zoom.le)
    _ = 2^(d+k+21) := by rw [show d+k+21=20+(d+(k+1)) by omega, pow_add 2 20 (d+(k+1)), pow_add 2 d (k+1)]
  have limit : m/16/80 < d+k+21 := by
    by_contra reverse
    have ge := Nat.pow_le_pow_right (by decide : 0<2) (by omega : d+k+21 ≤ m/16/80)
    omega
  change m ≤ 1280*d + 1280*k + 26879
  omega

end MatchingRectangleFloor
