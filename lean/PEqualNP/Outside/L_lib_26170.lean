import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_lib_26170 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 5), (1, 3), (1, 4), (2, 5), (2, 6), (3, 4), (3, 6), (4, 6), (5, 6)] →
    ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  refine ⟨(fun n => if n = 2 ∨ n = 3 then (0 : Fin 3) else if n = 4 ∨ n = 5 then 1 else 2), ?_⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
