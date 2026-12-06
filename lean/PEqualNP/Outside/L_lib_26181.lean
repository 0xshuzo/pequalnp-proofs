import PEqualNP.Defs

set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_26181 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (2, 5), (3, 4), (3, 6), (4, 6), (5, 7), (6, 8), (6, 9), (7, 10), (7, 11), (8, 12), (8, 13), (9, 14), (9, 15), (10, 11), (10, 15), (11, 15), (12, 13), (12, 14), (13, 14), (14, 15)] →
  ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  refine ⟨fun v => ([0, 0, 2, 2, 1, 1, 0, 0, 1, 2, 2, 1, 2, 0, 1, 0] : List (Fin 3)).getD v 0, ?_⟩
  decide +kernel
