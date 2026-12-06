import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26193 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 9), (3, 10), (3, 11), (4, 11), (4, 12), (5, 6), (5, 12), (5, 13), (6, 10), (7, 10), (7, 11), (7, 14), (8, 14), (9, 13), (9, 14), (10, 13), (11, 15), (12, 15), (13, 15), (14, 15)] →
    ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact ⟨fun i => ([0, 0, 2, 1, 1, 1, 2, 1, 1, 0, 0, 0, 0, 2, 2, 1] : List (Fin 3)).getD i 0, by decide +kernel⟩
