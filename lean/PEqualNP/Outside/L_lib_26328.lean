import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26328 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 5), (0, 8), (1, 2), (1, 6), (1, 8), (2, 3), (2, 4), (2, 7), (3, 7), (3, 9), (4, 7), (4, 8), (5, 6), (5, 7), (6, 7), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, h⟩
  have key : ∀ c0 c1 c2 c3 c4 : Fin 3, decide (∀ c5 c6 c7 c8 c9 : Fin 3, ¬ (c0 ≠ c2 ∧ c0 ≠ c5 ∧ c0 ≠ c8 ∧ c1 ≠ c2 ∧ c1 ≠ c6 ∧ c1 ≠ c8 ∧ c2 ≠ c3 ∧ c2 ≠ c4 ∧ c2 ≠ c7 ∧ c3 ≠ c7 ∧ c3 ≠ c9 ∧ c4 ≠ c7 ∧ c4 ≠ c8 ∧ c5 ≠ c6 ∧ c5 ≠ c7 ∧ c6 ≠ c7 ∧ c7 ≠ c9 ∧ c8 ≠ c9)) = true := by decide +kernel
  exact of_decide_eq_true (key (col 0) (col 1) (col 2) (col 3) (col 4)) (col 5) (col 6) (col 7) (col 8) (col 9) ⟨h (0, 2) (by simp), h (0, 5) (by simp), h (0, 8) (by simp), h (1, 2) (by simp), h (1, 6) (by simp), h (1, 8) (by simp), h (2, 3) (by simp), h (2, 4) (by simp), h (2, 7) (by simp), h (3, 7) (by simp), h (3, 9) (by simp), h (4, 7) (by simp), h (4, 8) (by simp), h (5, 6) (by simp), h (5, 7) (by simp), h (6, 7) (by simp), h (7, 9) (by simp), h (8, 9) (by simp)⟩
