import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_416

theorem choose_bound (n r : ℕ) : n.choose r ≤ n ^ r / r.factorial := by
  rw [Nat.le_div_iff_mul_le (Nat.factorial_pos r)]
  have h := Nat.descFactorial_le_pow n r
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at h
  exact h

theorem log_q : Nat.log 2 (2 ^ 61 - 1) = 60 :=
  Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)

end PEqualNP.Outside.L_clb_416

theorem PEqualNP.Outside.L_clb_416 : (
  2 * 2597718617669180392 * 1023381044231475828 ≤ (2 ^ 61 - 1) ^ 2 * ((2 ^ 61 - 1) ^ 2 - 1) / ((2 ^ 61 - 1) * ((2 ^ 61 - 1) - 1)) ∧
    16 * 2597718617669180392 < (2 ^ 61 - 1) ^ 2 * ((2 ^ 61 - 1) ^ 2 - 1) / ((2 ^ 61 - 1) * ((2 ^ 61 - 1) - 1)) ∧
    4 * ((2 ^ 61 - 1) ^ 2) ^ 2 * (((2 ^ 61 - 1) ^ 2 - 1) / ((2 ^ 61 - 1) - 1)) * (2 ^ 61 - 1).choose 64 < 2597718617669180392 ^ 64 ∧
    4 * ((2 ^ 61 - 1) ^ 2) ^ 2 * ((2 ^ 61 - 1) ^ 2 * ((2 ^ 61 - 1) ^ 2 - 1) / ((2 ^ 61 - 1) * ((2 ^ 61 - 1) - 1))) * (2 ^ 61 - 1).choose 6 < 2597718617669180392 ^ (2 * 6)
  ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  · rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
