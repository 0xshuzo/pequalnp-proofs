import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26226 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 7), (2, 8), (3, 7), (4, 8), (5, 6), (7, 8)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have key : ∀ x1 : Fin 3, ∀ x0 : Fin 3, x0 ≠ x1 → ∀ x3 : Fin 3, x1 ≠ x3 → x0 ≠ x3 → ∀ x4 : Fin 3, x1 ≠ x4 → x0 ≠ x4 → ∀ x5 : Fin 3, x1 ≠ x5 → ∀ x6 : Fin 3, x1 ≠ x6 → x5 ≠ x6 → ∀ x2 : Fin 3, x2 ≠ x5 → x2 ≠ x6 → ∀ x7 : Fin 3, x3 ≠ x7 → x2 ≠ x7 → ∀ x8 : Fin 3, x4 ≠ x8 → x2 ≠ x8 → x7 ≠ x8 → ∀ x9 : Fin 3, False := by decide
  exact key (col 1) (col 0) (h (0, 1) (by simp)) (col 3) (h (1, 3) (by simp)) (h (0, 3) (by simp)) (col 4) (h (1, 4) (by simp)) (h (0, 4) (by simp)) (col 5) (h (1, 5) (by simp)) (col 6) (h (1, 6) (by simp)) (h (5, 6) (by simp)) (col 2) (h (2, 5) (by simp)) (h (2, 6) (by simp)) (col 7) (h (3, 7) (by simp)) (h (2, 7) (by simp)) (col 8) (h (4, 8) (by simp)) (h (2, 8) (by simp)) (h (7, 8) (by simp)) (col 9)
