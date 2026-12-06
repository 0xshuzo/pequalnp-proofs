import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26235 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 6), (0, 7), (0, 8), (0, 9), (1, 4), (1, 5), (1, 8), (2, 3), (2, 4), (2, 9), (3, 5), (3, 9), (4, 6), (5, 7), (6, 9), (7, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c9 : Fin 3, ∀ c0 : Fin 3, c0 ≠ c9 → ∀ c6 : Fin 3, c0 ≠ c6 → c6 ≠ c9 → ∀ c7 : Fin 3, c0 ≠ c7 → c7 ≠ c9 → ∀ c8 : Fin 3, c8 ≠ c9 → c0 ≠ c8 → ∀ c1 : Fin 3, c0 ≠ c1 → c1 ≠ c8 → ∀ c4 : Fin 3, c4 ≠ c6 → c1 ≠ c4 → ∀ c5 : Fin 3, c1 ≠ c5 → c5 ≠ c7 → ∀ c2 : Fin 3, c2 ≠ c4 → c2 ≠ c9 → ∀ c3 : Fin 3, c2 ≠ c3 → c3 ≠ c9 → c3 ≠ c5 → False := by decide +kernel
  exact key (col 9) (col 0) (hcol (0, 9) (by simp)) (col 6) (hcol (0, 6) (by simp)) (hcol (6, 9) (by simp)) (col 7) (hcol (0, 7) (by simp)) (hcol (7, 9) (by simp)) (col 8) (hcol (8, 9) (by simp)) (hcol (0, 8) (by simp)) (col 1) (hcol (0, 1) (by simp)) (hcol (1, 8) (by simp)) (col 4) (hcol (4, 6) (by simp)) (hcol (1, 4) (by simp)) (col 5) (hcol (1, 5) (by simp)) (hcol (5, 7) (by simp)) (col 2) (hcol (2, 4) (by simp)) (hcol (2, 9) (by simp)) (col 3) (hcol (2, 3) (by simp)) (hcol (3, 9) (by simp)) (hcol (3, 5) (by simp))
