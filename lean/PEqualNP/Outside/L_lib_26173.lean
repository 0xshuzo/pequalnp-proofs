import PEqualNP.Defs

set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_26173 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 6), (0, 7), (1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (2, 5), (2, 7), (3, 6), (4, 7), (5, 6), (5, 7)] →
  ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  refine ⟨fun v => ([2, 2, 2, 1, 1, 1, 0, 0] : List (Fin 3)).getD v 0, ?_⟩
  decide +kernel
