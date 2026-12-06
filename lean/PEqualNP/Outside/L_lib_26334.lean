import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26334 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 5), (0, 7), (1, 2), (1, 6), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 4), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c2 : Fin 3, ∀ c9 : Fin 3, c2 ≠ c9 → ∀ c5 : Fin 3, c5 ≠ c9 → c2 ≠ c5 → ∀ c0 : Fin 3, c0 ≠ c2 → c0 ≠ c5 → ∀ c7 : Fin 3, c0 ≠ c7 → c2 ≠ c7 → ∀ c6 : Fin 3, c2 ≠ c6 → c6 ≠ c9 → ∀ c1 : Fin 3, c1 ≠ c2 → c1 ≠ c6 → ∀ c8 : Fin 3, c1 ≠ c8 → c2 ≠ c8 → ∀ c3 : Fin 3, c3 ≠ c7 → c3 ≠ c9 → ∀ c4 : Fin 3, c3 ≠ c4 → c4 ≠ c9 → c4 ≠ c8 → False := by decide +kernel
  exact key (col 2) (col 9) (hcol (2, 9) (by simp)) (col 5) (hcol (5, 9) (by simp)) (hcol (2, 5) (by simp)) (col 0) (hcol (0, 2) (by simp)) (hcol (0, 5) (by simp)) (col 7) (hcol (0, 7) (by simp)) (hcol (2, 7) (by simp)) (col 6) (hcol (2, 6) (by simp)) (hcol (6, 9) (by simp)) (col 1) (hcol (1, 2) (by simp)) (hcol (1, 6) (by simp)) (col 8) (hcol (1, 8) (by simp)) (hcol (2, 8) (by simp)) (col 3) (hcol (3, 7) (by simp)) (hcol (3, 9) (by simp)) (col 4) (hcol (3, 4) (by simp)) (hcol (4, 9) (by simp)) (hcol (4, 8) (by simp))
