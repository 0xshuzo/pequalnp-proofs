import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_lib_26210 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 6), (0, 7), (1, 4), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (4, 5), (6, 7)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  simp_all; omega
