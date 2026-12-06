import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26183 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 3), (0, 4), (1, 3), (1, 5), (2, 4), (2, 6), (3, 5), (4, 6), (5, 6)] →
    ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  exact ⟨fun i => ([0, 0, 1, 1, 2, 2, 0] : List (Fin 3)).getD i 0, by decide +kernel⟩
