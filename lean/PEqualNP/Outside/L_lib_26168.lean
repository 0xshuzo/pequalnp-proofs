import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26168 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 5), (1, 2), (1, 5), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)] →
    ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst E
  refine ⟨fun v => if v = 5 then 2 else if v = 2 ∨ v = 4 then 1 else 0, ?_⟩
  decide
