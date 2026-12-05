import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_386 : (
  2 ^ 2 * (2 * 6) + 2 ^ 3 * (2 * 9) + 2 ^ 4 * (2 * 6) + 2 ^ 5 * (2 * 1) = 448
  ∧ 2 ^ 2 * (2 * 6) * Nat.factorial 3 * 2 ^ Nat.choose 3 2 = 2304
  ∧ 2 ^ 3 * (2 * 9) * Nat.factorial 4 * 2 ^ Nat.choose 4 2 = 221184
  ∧ 2 ^ 4 * (2 * 6) * Nat.factorial 5 * 2 ^ Nat.choose 5 2 = 23592960
  ∧ 2 ^ 5 * (2 * 1) * Nat.factorial 6 * 2 ^ Nat.choose 6 2 = 1509949440
  ) := by
  decide +kernel
