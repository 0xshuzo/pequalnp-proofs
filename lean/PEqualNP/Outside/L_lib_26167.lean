import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26167_aux

def color : ℕ → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | _ => 0

end PEqualNP.Outside.L_lib_26167_aux

theorem PEqualNP.Outside.L_lib_26167 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 4), (0, 5), (1, 2), (1, 5), (2, 3), (2, 5), (3, 4)] →
  ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst E
  refine ⟨PEqualNP.Outside.L_lib_26167_aux.color, ?_⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
