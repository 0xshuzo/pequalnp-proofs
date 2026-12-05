import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_417 :
  319 * ((6 - 1) * (6 - 2) / 2) ≤ 166 * (166 - 1) / 2 - 166 * (64 - 1) ∧
    4 * ((2 ^ 61 - 1) ^ 2) ^ 2 * ((2 ^ 61 - 1) ^ 2).choose 166 < 2597718617669180392 ^ 319 := by
  repeat rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel
