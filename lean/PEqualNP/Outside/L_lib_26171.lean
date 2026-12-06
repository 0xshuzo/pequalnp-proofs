import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26171 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 6), (1, 3), (1, 5), (2, 4), (2, 6), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)] →
  ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact ⟨fun v => ([2, 2, 1, 0, 2, 1, 0] : List (Fin 3)).getD v 0, by decide +kernel⟩
