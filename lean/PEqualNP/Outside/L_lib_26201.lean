import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26201 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 7), (3, 4), (3, 8), (3, 9), (4, 10), (4, 11), (5, 6), (5, 8), (5, 11), (6, 7), (7, 9), (7, 10), (8, 9), (8, 10), (9, 11)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c0 : Fin 3, ∀ c3 : Fin 3, c0 ≠ c3 → ∀ c4 : Fin 3, c3 ≠ c4 → c0 ≠ c4 → ∀ c8 : Fin 3, c3 ≠ c8 → ∀ c9 : Fin 3, c8 ≠ c9 → c3 ≠ c9 → ∀ c10 : Fin 3, c4 ≠ c10 → c8 ≠ c10 → ∀ c7 : Fin 3, c7 ≠ c10 → c7 ≠ c9 → ∀ c2 : Fin 3, c0 ≠ c2 → c2 ≠ c7 → ∀ c6 : Fin 3, c6 ≠ c7 → c2 ≠ c6 → ∀ c5 : Fin 3, c5 ≠ c6 → c5 ≠ c8 → ∀ c1 : Fin 3, c1 ≠ c6 → c0 ≠ c1 → c1 ≠ c5 → ∀ c11 : Fin 3, c9 ≠ c11 → c4 ≠ c11 → c5 ≠ c11 → False := by decide +kernel
  exact key (col 0) (col 3) (hcol (0, 3) (by simp)) (col 4) (hcol (3, 4) (by simp)) (hcol (0, 4) (by simp)) (col 8) (hcol (3, 8) (by simp)) (col 9) (hcol (8, 9) (by simp)) (hcol (3, 9) (by simp)) (col 10) (hcol (4, 10) (by simp)) (hcol (8, 10) (by simp)) (col 7) (hcol (7, 10) (by simp)) (hcol (7, 9) (by simp)) (col 2) (hcol (0, 2) (by simp)) (hcol (2, 7) (by simp)) (col 6) (hcol (6, 7) (by simp)) (hcol (2, 6) (by simp)) (col 5) (hcol (5, 6) (by simp)) (hcol (5, 8) (by simp)) (col 1) (hcol (1, 6) (by simp)) (hcol (0, 1) (by simp)) (hcol (1, 5) (by simp)) (col 11) (hcol (9, 11) (by simp)) (hcol (4, 11) (by simp)) (hcol (5, 11) (by simp))
