import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_415 : (Nat.Prime (2 ^ 61 - 1)) := by
  have h : (mersenne 61).Prime := lucas_lehmer_sufficiency _ (by norm_num) (by norm_num)
  simpa [mersenne] using h
