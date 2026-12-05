import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_368 : (∀ b s : ℤ, (b - 3) * (b - 4) - 2 * (s - 3) * (b - 4) + (s - 3) * (s - 4) = (b - s) * (b - s - 1)) := by
  intros; subst_vars; ring
