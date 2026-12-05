import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_421 :
  634 * ((8 - 1) * (8 - 2) / 2) ≤ 239 * (239 - 1) / 2 - 239 * (64 - 1) ∧
    4 * ((2 ^ 61 - 1) ^ 3) ^ 2 * ((2 ^ 61 - 1) ^ 3).choose 239 < 255839247600277016850 ^ 634 := by
  repeat rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel
