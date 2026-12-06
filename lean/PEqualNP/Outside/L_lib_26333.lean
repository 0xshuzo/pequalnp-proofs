import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_lib_26333 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 5), (3, 7), (3, 9), (4, 6), (4, 8), (5, 6), (5, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  simp_all; omega
