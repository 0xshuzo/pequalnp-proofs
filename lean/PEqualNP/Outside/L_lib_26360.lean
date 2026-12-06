import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26360 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 4), (0, 8), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 5), (2, 9), (3, 4), (3, 7), (4, 7), (5, 8), (5, 9), (6, 7), (6, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have key : ∀ x2 : Fin 3, ∀ x3 : Fin 3, x2 ≠ x3 → ∀ x4 : Fin 3, x2 ≠ x4 → x3 ≠ x4 → ∀ x7 : Fin 3, x3 ≠ x7 → x4 ≠ x7 → ∀ x0 : Fin 3, x0 ≠ x3 → x0 ≠ x4 → ∀ x1 : Fin 3, x1 ≠ x7 → ∀ x6 : Fin 3, x6 ≠ x7 → x1 ≠ x6 → ∀ x8 : Fin 3, x0 ≠ x8 → x1 ≠ x8 → ∀ x5 : Fin 3, x2 ≠ x5 → x5 ≠ x8 → ∀ x9 : Fin 3, x2 ≠ x9 → x6 ≠ x9 → x5 ≠ x9 → False := by decide
  exact key (col 2) (col 3) (h (2, 3) (by simp)) (col 4) (h (2, 4) (by simp)) (h (3, 4) (by simp)) (col 7) (h (3, 7) (by simp)) (h (4, 7) (by simp)) (col 0) (h (0, 3) (by simp)) (h (0, 4) (by simp)) (col 1) (h (1, 7) (by simp)) (col 6) (h (6, 7) (by simp)) (h (1, 6) (by simp)) (col 8) (h (0, 8) (by simp)) (h (1, 8) (by simp)) (col 5) (h (2, 5) (by simp)) (h (5, 8) (by simp)) (col 9) (h (2, 9) (by simp)) (h (6, 9) (by simp)) (h (5, 9) (by simp))
