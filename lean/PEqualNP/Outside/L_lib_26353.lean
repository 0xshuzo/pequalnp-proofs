import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26353 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 6), (0, 9), (1, 3), (1, 5), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (3, 7), (4, 7), (4, 9), (5, 8), (5, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c5 : Fin 3, ∀ c9 : Fin 3, c5 ≠ c9 → ∀ c8 : Fin 3, c5 ≠ c8 → c8 ≠ c9 → ∀ c1 : Fin 3, c1 ≠ c5 → c1 ≠ c8 → ∀ c3 : Fin 3, c1 ≠ c3 → c3 ≠ c5 → ∀ c7 : Fin 3, c3 ≠ c7 → c1 ≠ c7 → ∀ c4 : Fin 3, c4 ≠ c9 → c4 ≠ c7 → ∀ c0 : Fin 3, c0 ≠ c4 → c0 ≠ c9 → ∀ c6 : Fin 3, c0 ≠ c6 → c3 ≠ c6 → ∀ c2 : Fin 3, c2 ≠ c4 → c2 ≠ c6 → c2 ≠ c5 → False := by decide +kernel
  exact key (col 5) (col 9) (hcol (5, 9) (by simp)) (col 8) (hcol (5, 8) (by simp)) (hcol (8, 9) (by simp)) (col 1) (hcol (1, 5) (by simp)) (hcol (1, 8) (by simp)) (col 3) (hcol (1, 3) (by simp)) (hcol (3, 5) (by simp)) (col 7) (hcol (3, 7) (by simp)) (hcol (1, 7) (by simp)) (col 4) (hcol (4, 9) (by simp)) (hcol (4, 7) (by simp)) (col 0) (hcol (0, 4) (by simp)) (hcol (0, 9) (by simp)) (col 6) (hcol (0, 6) (by simp)) (hcol (3, 6) (by simp)) (col 2) (hcol (2, 4) (by simp)) (hcol (2, 6) (by simp)) (hcol (2, 5) (by simp))
