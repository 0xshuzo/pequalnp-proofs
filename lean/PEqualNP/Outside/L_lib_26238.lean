import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26238 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 2), (0, 8), (1, 3), (1, 8), (2, 6), (2, 7), (3, 6), (3, 7), (4, 5), (4, 6), (4, 9), (5, 7), (5, 9), (6, 9), (7, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c9 : Fin 3, ∀ c6 : Fin 3, c6 ≠ c9 → ∀ c4 : Fin 3, c4 ≠ c9 → c4 ≠ c6 → ∀ c5 : Fin 3, c4 ≠ c5 → c5 ≠ c9 → ∀ c7 : Fin 3, c5 ≠ c7 → c7 ≠ c9 → ∀ c2 : Fin 3, c2 ≠ c7 → c2 ≠ c6 → ∀ c3 : Fin 3, c3 ≠ c7 → c3 ≠ c6 → ∀ c0 : Fin 3, c0 ≠ c2 → ∀ c1 : Fin 3, c0 ≠ c1 → c1 ≠ c3 → ∀ c8 : Fin 3, c1 ≠ c8 → c8 ≠ c9 → c0 ≠ c8 → False := by decide +kernel
  exact key (col 9) (col 6) (hcol (6, 9) (by simp)) (col 4) (hcol (4, 9) (by simp)) (hcol (4, 6) (by simp)) (col 5) (hcol (4, 5) (by simp)) (hcol (5, 9) (by simp)) (col 7) (hcol (5, 7) (by simp)) (hcol (7, 9) (by simp)) (col 2) (hcol (2, 7) (by simp)) (hcol (2, 6) (by simp)) (col 3) (hcol (3, 7) (by simp)) (hcol (3, 6) (by simp)) (col 0) (hcol (0, 2) (by simp)) (col 1) (hcol (0, 1) (by simp)) (hcol (1, 3) (by simp)) (col 8) (hcol (1, 8) (by simp)) (hcol (8, 9) (by simp)) (hcol (0, 8) (by simp))
