import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_lib_26247 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 3), (0, 4), (0, 6), (0, 7), (1, 4), (1, 6), (1, 8), (2, 3), (2, 8), (3, 5), (3, 6), (3, 7), (4, 7), (5, 7), (5, 9), (6, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  simp_all; omega
