import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_lib_26362 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 7), (1, 9), (2, 3), (2, 8), (2, 9), (3, 5), (3, 6), (4, 6), (4, 7), (4, 9), (5, 6), (5, 8)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  rintro ⟨col, h⟩
  subst hE
  have key : ∀ c0 c4 : Fin 3, c0 ≠ c4 → ∀ c6 : Fin 3, c0 ≠ c6 → c4 ≠ c6 →
      ∀ c7 : Fin 3, c0 ≠ c7 → c4 ≠ c7 → ∀ c8 : Fin 3, c0 ≠ c8 →
      ∀ c5 : Fin 3, c5 ≠ c6 → c5 ≠ c8 → ∀ c3 : Fin 3, c3 ≠ c5 → c3 ≠ c6 →
      ∀ c1 : Fin 3, c1 ≠ c3 → c1 ≠ c7 → ∀ c2 : Fin 3, c2 ≠ c3 → c1 ≠ c2 → c2 ≠ c8 →
      ∀ c9 : Fin 3, c1 ≠ c9 → c2 ≠ c9 → c4 ≠ c9 → False := by
    decide
  exact key (col 0) (col 4) (h (0,4) (by simp)) (col 6) (h (0,6) (by simp)) (h (4,6) (by simp))
    (col 7) (h (0,7) (by simp)) (h (4,7) (by simp)) (col 8) (h (0,8) (by simp))
    (col 5) (h (5,6) (by simp)) (h (5,8) (by simp)) (col 3) (h (3,5) (by simp)) (h (3,6) (by simp))
    (col 1) (h (1,3) (by simp)) (h (1,7) (by simp)) (col 2) (h (2,3) (by simp)) (h (1,2) (by simp)) (h (2,8) (by simp))
    (col 9) (h (1,9) (by simp)) (h (2,9) (by simp)) (h (4,9) (by simp))
