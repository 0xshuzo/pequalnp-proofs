import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_lib_26177 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 6), (0, 8), (0, 16), (1, 6), (1, 7), (1, 9), (1, 10), (1, 13), (2, 10), (2, 13), (2, 14), (3, 7), (3, 11), (3, 13), (3, 15), (4, 6), (4, 12), (4, 14), (4, 16), (5, 6), (5, 10), (5, 14), (5, 17), (6, 15), (7, 12), (8, 13), (8, 14), (8, 15), (9, 12), (9, 14), (9, 15), (10, 12), (11, 12), (11, 16), (11, 17)] →
    ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  refine ⟨fun n => if n < 6 then 0 else if n < 12 then 1 else 2, ?_⟩
  decide
