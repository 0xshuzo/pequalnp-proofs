import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26176 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 6), (0, 7), (0, 11), (1, 4), (1, 5), (1, 10), (2, 6), (2, 8), (2, 9), (2, 11), (3, 4), (3, 8), (3, 10), (3, 11), (4, 9), (5, 9), (5, 11), (6, 10), (7, 8), (7, 9), (7, 10)] →
    ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact ⟨fun i => ([0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2] : List (Fin 3)).getD i 0, by decide +kernel⟩
