
import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24478 : ∀ (n y : ℕ), (n.choose y : ℝ) * (y : ℝ) ^ y ≤ Real.exp 1 ^ y * (n : ℝ) ^ y := by
  intro n y
  have hc : (n.choose y : ℝ) ≤ (n : ℝ) ^ y / (y.factorial : ℝ) := Nat.choose_le_pow_div y n
  have he : (y : ℝ) ^ y / (y.factorial : ℝ) ≤ Real.exp (y : ℝ) :=
    Real.pow_div_factorial_le_exp (x := (y : ℝ)) (Nat.cast_nonneg y) y
  have hf : (0 : ℝ) < (y.factorial : ℝ) := by exact_mod_cast y.factorial_pos
  have hyy : (0 : ℝ) ≤ (y : ℝ) ^ y := pow_nonneg (Nat.cast_nonneg y) y
  have hny : (0 : ℝ) ≤ (n : ℝ) ^ y := pow_nonneg (Nat.cast_nonneg n) y
  rw [← Real.exp_nat_mul, mul_one]
  calc (n.choose y : ℝ) * (y : ℝ) ^ y
      ≤ (n : ℝ) ^ y / (y.factorial : ℝ) * (y : ℝ) ^ y := mul_le_mul_of_nonneg_right hc hyy
    _ = (y : ℝ) ^ y / (y.factorial : ℝ) * (n : ℝ) ^ y := by ring
    _ ≤ Real.exp (y : ℝ) * (n : ℝ) ^ y := mul_le_mul_of_nonneg_right he hny
