import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26169 :
∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 5), (1, 2), (1, 5), (1, 6), (2, 3), (2, 6), (3, 4), (4, 5), (4, 6), (5, 6)] →
  ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  exact ⟨fun v => ([2, 1, 0, 2, 1, 0, 2] : List (Fin 3)).getD v 0, by decide +kernel⟩
