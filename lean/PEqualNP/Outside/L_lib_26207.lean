import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26207 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 5), (2, 5), (2, 6), (3, 6), (3, 7), (4, 7)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have key : ∀ x0 : Fin 3, ∀ x1 : Fin 3, x0 ≠ x1 → ∀ x4 : Fin 3, x0 ≠ x4 → x1 ≠ x4 → ∀ x5 : Fin 3, x0 ≠ x5 → x1 ≠ x5 → ∀ x2 : Fin 3, x0 ≠ x2 → x2 ≠ x5 → ∀ x6 : Fin 3, x0 ≠ x6 → x2 ≠ x6 → ∀ x3 : Fin 3, x0 ≠ x3 → x3 ≠ x6 → ∀ x7 : Fin 3, x0 ≠ x7 → x4 ≠ x7 → x3 ≠ x7 → False := by decide
  exact key (col 0) (col 1) (h (0, 1) (by simp)) (col 4) (h (0, 4) (by simp)) (h (1, 4) (by simp)) (col 5) (h (0, 5) (by simp)) (h (1, 5) (by simp)) (col 2) (h (0, 2) (by simp)) (h (2, 5) (by simp)) (col 6) (h (0, 6) (by simp)) (h (2, 6) (by simp)) (col 3) (h (0, 3) (by simp)) (h (3, 6) (by simp)) (col 7) (h (0, 7) (by simp)) (h (4, 7) (by simp)) (h (3, 7) (by simp))
