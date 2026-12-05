import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_425 : (536 * ((8 - 1) * (8 - 2) / 2) ≤ 185 * (185 - 1) / 2 - 185 * (32 - 1) ∧
  4 * ((2 ^ 61 - 1) ^ 4) ^ 2 * ((2 ^ 61 - 1) ^ 4).choose 185 < 9969528128903323976910096 ^ 536) := by
  refine ⟨by norm_num, ?_⟩
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel
