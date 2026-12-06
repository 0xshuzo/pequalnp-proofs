import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26246 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 5), (0, 9), (1, 2), (1, 3), (1, 4), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (2, 8), (3, 4), (4, 6), (4, 7), (5, 6), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have key : ∀ a1 : Fin 3, ∀ a2 : Fin 3, a1 ≠ a2 → ∀ a4 : Fin 3, a1 ≠ a4 → a2 ≠ a4 → ∀ a3 : Fin 3, a1 ≠ a3 → a3 ≠ a4 → ∀ a7 : Fin 3, a1 ≠ a7 → a4 ≠ a7 → ∀ a8 : Fin 3, a1 ≠ a8 → a2 ≠ a8 → ∀ a6 : Fin 3, a2 ≠ a6 → a4 ≠ a6 → ∀ a5 : Fin 3, a2 ≠ a5 → a5 ≠ a6 → ∀ a0 : Fin 3, a0 ≠ a3 → a0 ≠ a5 → ∀ a9 : Fin 3, a0 ≠ a9 → a7 ≠ a9 → a8 ≠ a9 → False := by
    decide +kernel
  exact key _ _ (h (1, 2) (by simp)) _ (h (1, 4) (by simp)) (h (2, 4) (by simp)) _ (h (1, 3) (by simp)) (h (3, 4) (by simp)) _ (h (1, 7) (by simp)) (h (4, 7) (by simp)) _ (h (1, 8) (by simp)) (h (2, 8) (by simp)) _ (h (2, 6) (by simp)) (h (4, 6) (by simp)) _ (h (2, 5) (by simp)) (h (5, 6) (by simp)) _ (h (0, 3) (by simp)) (h (0, 5) (by simp)) _ (h (0, 9) (by simp)) (h (7, 9) (by simp)) (h (8, 9) (by simp))
