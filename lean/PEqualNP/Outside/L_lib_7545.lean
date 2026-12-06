import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7545 : let num4 : ℚ → ℚ := fun p => (1 - p) ^ 3 - (1 - 2 * p) ^ 3
let den4 : ℚ → ℚ := fun p => 3 * (1 - p) ^ 4 - 3 * (1 - 2 * p) ^ 4 + (1 - 3 * p) ^ 4
let P3 : ℚ → ℚ := fun p =>
  (1 - 3 * p) * (1 - p) ^ 3 - (2 - 3 * p) * (1 - 2 * p) ^ 3 + (1 - p) * (1 - 3 * p) ^ 3
2 * num4 (1 / 4) / den4 (1 / 4) = 38 / 49 ∧
(38 : ℚ) / 49 < 4 / 5 ∧
2 * num4 (1 / 3) / den4 (1 / 3) = 14 / 15 ∧
(14 : ℚ) / 15 < 1 ∧
P3 (1 / 3) = -(1 : ℚ) / 27 ∧
P3 (1 / 3) < 0 := by
  norm_num
