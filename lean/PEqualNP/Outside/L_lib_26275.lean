import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26275 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 7), (0, 8), (1, 5), (1, 6), (1, 8), (1, 9), (2, 3), (2, 4), (2, 5), (2, 6), (3, 6), (3, 8), (4, 5), (4, 9), (5, 6), (6, 7), (7, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c5 : Fin 3, ∀ c6 : Fin 3, c5 ≠ c6 → ∀ c1 : Fin 3, c1 ≠ c5 → c1 ≠ c6 → ∀ c2 : Fin 3, c2 ≠ c6 → c2 ≠ c5 → ∀ c3 : Fin 3, c2 ≠ c3 → c3 ≠ c6 → ∀ c8 : Fin 3, c3 ≠ c8 → c1 ≠ c8 → ∀ c0 : Fin 3, c0 ≠ c5 → c0 ≠ c8 → ∀ c7 : Fin 3, c0 ≠ c7 → c6 ≠ c7 → ∀ c9 : Fin 3, c7 ≠ c9 → c1 ≠ c9 → ∀ c4 : Fin 3, c2 ≠ c4 → c4 ≠ c9 → c4 ≠ c5 → False := by decide +kernel
  exact key (col 5) (col 6) (hcol (5, 6) (by simp)) (col 1) (hcol (1, 5) (by simp)) (hcol (1, 6) (by simp)) (col 2) (hcol (2, 6) (by simp)) (hcol (2, 5) (by simp)) (col 3) (hcol (2, 3) (by simp)) (hcol (3, 6) (by simp)) (col 8) (hcol (3, 8) (by simp)) (hcol (1, 8) (by simp)) (col 0) (hcol (0, 5) (by simp)) (hcol (0, 8) (by simp)) (col 7) (hcol (0, 7) (by simp)) (hcol (6, 7) (by simp)) (col 9) (hcol (7, 9) (by simp)) (hcol (1, 9) (by simp)) (col 4) (hcol (2, 4) (by simp)) (hcol (4, 9) (by simp)) (hcol (4, 5) (by simp))
