import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26290 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 2), (0, 7), (0, 8), (0, 9), (1, 4), (1, 5), (1, 6), (1, 9), (2, 6), (2, 8), (3, 5), (3, 7), (3, 8), (4, 6), (4, 9), (5, 6), (6, 7)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ a0 : Fin 3, ∀ a1 : Fin 3, a0 ≠ a1 → ∀ a9 : Fin 3, a0 ≠ a9 → a1 ≠ a9 → ∀ a4 : Fin 3, a1 ≠ a4 → a4 ≠ a9 → ∀ a6 : Fin 3, a1 ≠ a6 → a4 ≠ a6 → ∀ a2 : Fin 3, a0 ≠ a2 → a2 ≠ a6 → ∀ a8 : Fin 3, a0 ≠ a8 → a2 ≠ a8 → ∀ a5 : Fin 3, a1 ≠ a5 → a5 ≠ a6 → ∀ a7 : Fin 3, a0 ≠ a7 → a6 ≠ a7 → ∀ a3 : Fin 3, a3 ≠ a5 → a3 ≠ a7 → a3 ≠ a8 → False := by
    decide
  exact key (col 0) (col 1) (h (0, 1) (by simp)) (col 9) (h (0, 9) (by simp)) (h (1, 9) (by simp)) (col 4) (h (1, 4) (by simp)) (h (4, 9) (by simp)) (col 6) (h (1, 6) (by simp)) (h (4, 6) (by simp)) (col 2) (h (0, 2) (by simp)) (h (2, 6) (by simp)) (col 8) (h (0, 8) (by simp)) (h (2, 8) (by simp)) (col 5) (h (1, 5) (by simp)) (h (5, 6) (by simp)) (col 7) (h (0, 7) (by simp)) (h (6, 7) (by simp)) (col 3) (h (3, 5) (by simp)) (h (3, 7) (by simp)) (h (3, 8) (by simp))
