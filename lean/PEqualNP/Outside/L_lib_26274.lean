import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26274 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 6), (0, 8), (1, 2), (1, 7), (1, 8), (1, 9), (2, 9), (3, 4), (3, 5), (3, 6), (3, 8), (3, 9), (4, 5), (4, 7), (5, 7), (6, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have key : ∀ a1 : Fin 3, ∀ a2 : Fin 3, a1 ≠ a2 → ∀ a9 : Fin 3, a1 ≠ a9 → a2 ≠ a9 → ∀ a0 : Fin 3, a0 ≠ a2 → ∀ a8 : Fin 3, a0 ≠ a8 → a1 ≠ a8 → ∀ a6 : Fin 3, a0 ≠ a6 → a6 ≠ a9 → ∀ a3 : Fin 3, a3 ≠ a6 → a3 ≠ a8 → a3 ≠ a9 → ∀ a7 : Fin 3, a1 ≠ a7 → ∀ a4 : Fin 3, a3 ≠ a4 → a4 ≠ a7 → ∀ a5 : Fin 3, a3 ≠ a5 → a4 ≠ a5 → a5 ≠ a7 → False := by
    decide +kernel
  exact key _ _ (h (1, 2) (by simp)) _ (h (1, 9) (by simp)) (h (2, 9) (by simp)) _ (h (0, 2) (by simp)) _ (h (0, 8) (by simp)) (h (1, 8) (by simp)) _ (h (0, 6) (by simp)) (h (6, 9) (by simp)) _ (h (3, 6) (by simp)) (h (3, 8) (by simp)) (h (3, 9) (by simp)) _ (h (1, 7) (by simp)) _ (h (3, 4) (by simp)) (h (4, 7) (by simp)) _ (h (3, 5) (by simp)) (h (4, 5) (by simp)) (h (5, 7) (by simp))
