import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26205 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 3), (0, 5), (1, 4), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 5), (4, 6)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have key : ∀ a0 : Fin 3, ∀ a3 : Fin 3, a0 ≠ a3 → ∀ a5 : Fin 3, a0 ≠ a5 → a3 ≠ a5 → ∀ a2 : Fin 3, a2 ≠ a3 → a2 ≠ a5 → ∀ a1 : Fin 3, a0 ≠ a1 → ∀ a4 : Fin 3, a1 ≠ a4 → a2 ≠ a4 → ∀ a6 : Fin 3, a1 ≠ a6 → a2 ≠ a6 → a4 ≠ a6 → False := by
    decide +kernel
  exact key _ _ (h (0, 3) (by simp)) _ (h (0, 5) (by simp)) (h (3, 5) (by simp)) _ (h (2, 3) (by simp)) (h (2, 5) (by simp)) _ (h (0, 1) (by simp)) _ (h (1, 4) (by simp)) (h (2, 4) (by simp)) _ (h (1, 6) (by simp)) (h (2, 6) (by simp)) (h (4, 6) (by simp))
