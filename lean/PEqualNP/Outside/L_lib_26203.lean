import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_lib_26203 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(6, 8), (0, 7), (3, 10), (0, 6), (0, 2), (7, 10), (5, 7), (1, 8), (1, 2), (3, 5), (4, 7), (4, 8), (5, 9), (2, 3), (1, 7), (4, 9), (3, 8), (6, 9), (2, 9), (6, 10)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  simp_all; omega
