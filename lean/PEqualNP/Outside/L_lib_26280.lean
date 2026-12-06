import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26280 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 5), (0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 3), (2, 4), (2, 5), (2, 7), (3, 4), (3, 6), (3, 8), (4, 5), (4, 9), (5, 9), (6, 7), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have key : ∀ x2 : Fin 3, ∀ x3 : Fin 3, x2 ≠ x3 → ∀ x4 : Fin 3, x2 ≠ x4 → x3 ≠ x4 → ∀ x5 : Fin 3, x2 ≠ x5 → x4 ≠ x5 → ∀ x9 : Fin 3, x4 ≠ x9 → x5 ≠ x9 → ∀ x8 : Fin 3, x3 ≠ x8 → x8 ≠ x9 → ∀ x0 : Fin 3, x0 ≠ x5 → x0 ≠ x8 → ∀ x1 : Fin 3, x1 ≠ x9 → x1 ≠ x8 → ∀ x6 : Fin 3, x3 ≠ x6 → x0 ≠ x6 → ∀ x7 : Fin 3, x2 ≠ x7 → x1 ≠ x7 → x6 ≠ x7 → False := by decide
  exact key (col 2) (col 3) (h (2, 3) (by simp)) (col 4) (h (2, 4) (by simp)) (h (3, 4) (by simp)) (col 5) (h (2, 5) (by simp)) (h (4, 5) (by simp)) (col 9) (h (4, 9) (by simp)) (h (5, 9) (by simp)) (col 8) (h (3, 8) (by simp)) (h (8, 9) (by simp)) (col 0) (h (0, 5) (by simp)) (h (0, 8) (by simp)) (col 1) (h (1, 9) (by simp)) (h (1, 8) (by simp)) (col 6) (h (3, 6) (by simp)) (h (0, 6) (by simp)) (col 7) (h (2, 7) (by simp)) (h (1, 7) (by simp)) (h (6, 7) (by simp))
