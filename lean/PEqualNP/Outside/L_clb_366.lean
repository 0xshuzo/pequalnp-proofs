import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_366 : (∃ M : Fin 4 → Finset (Fin 8), (∀ i, (M i).card = 2) ∧ ∀ i j, i ≠ j → Disjoint (M i) (M j)) := by
  exact ⟨![{0,1},{2,3},{4,5},{6,7}], by decide, by decide⟩
