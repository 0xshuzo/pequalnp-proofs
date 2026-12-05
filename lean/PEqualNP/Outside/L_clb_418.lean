import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_418 :
  2 ^ 59 ≤ 1023381044231475828 ∧
    166 < 1727 ∧
    40 * (40 - 1) ≤ 1727 - 166 ∧
    2 ^ 520 ≤ ((2 ^ 61 - 1) / (16 * 1727 * 40 ^ 4 * (Nat.log 2 (2 ^ 61 - 1) + 1) ^ 2)) ^ 40 := by
  have hlog : Nat.log 2 (2 ^ 61 - 1) = 60 := by
    rw [Nat.log_eq_iff (by norm_num)]
    norm_num
  rw [hlog]
  decide +kernel
