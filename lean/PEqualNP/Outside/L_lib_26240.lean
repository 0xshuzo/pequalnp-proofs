import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26240 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 7), (0, 8), (1, 2), (1, 3), (1, 5), (1, 7), (2, 3), (2, 6), (2, 8), (3, 4), (4, 5), (4, 6), (5, 9), (6, 9), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have key : ∀ a0 : Fin 3, ∀ a1 : Fin 3, a0 ≠ a1 → ∀ a2 : Fin 3, a0 ≠ a2 → a1 ≠ a2 → ∀ a7 : Fin 3, a0 ≠ a7 → a1 ≠ a7 → ∀ a8 : Fin 3, a0 ≠ a8 → a2 ≠ a8 → ∀ a3 : Fin 3, a1 ≠ a3 → a2 ≠ a3 → ∀ a9 : Fin 3, a7 ≠ a9 → a8 ≠ a9 → ∀ a5 : Fin 3, a1 ≠ a5 → a5 ≠ a9 → ∀ a6 : Fin 3, a2 ≠ a6 → a6 ≠ a9 → ∀ a4 : Fin 3, a3 ≠ a4 → a4 ≠ a5 → a4 ≠ a6 → False := by
    decide +kernel
  exact key _ _ (h (0, 1) (by simp)) _ (h (0, 2) (by simp)) (h (1, 2) (by simp)) _ (h (0, 7) (by simp)) (h (1, 7) (by simp)) _ (h (0, 8) (by simp)) (h (2, 8) (by simp)) _ (h (1, 3) (by simp)) (h (2, 3) (by simp)) _ (h (7, 9) (by simp)) (h (8, 9) (by simp)) _ (h (1, 5) (by simp)) (h (5, 9) (by simp)) _ (h (2, 6) (by simp)) (h (6, 9) (by simp)) _ (h (3, 4) (by simp)) (h (4, 5) (by simp)) (h (4, 6) (by simp))
