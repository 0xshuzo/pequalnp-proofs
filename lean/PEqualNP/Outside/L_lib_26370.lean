import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26370 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 3), (0, 4), (0, 7), (0, 8), (1, 3), (1, 5), (1, 6), (1, 7), (2, 7), (2, 9), (3, 5), (3, 6), (3, 8), (4, 8), (4, 9), (5, 8), (6, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c0 : Fin 3, ∀ c3 : Fin 3, c0 ≠ c3 → ∀ c8 : Fin 3, c3 ≠ c8 → c0 ≠ c8 → ∀ c4 : Fin 3, c0 ≠ c4 → c4 ≠ c8 → ∀ c5 : Fin 3, c5 ≠ c8 → c3 ≠ c5 → ∀ c1 : Fin 3, c1 ≠ c5 → c1 ≠ c3 → ∀ c7 : Fin 3, c0 ≠ c7 → c1 ≠ c7 → ∀ c2 : Fin 3, c2 ≠ c7 → c0 ≠ c2 → ∀ c6 : Fin 3, c3 ≠ c6 → c1 ≠ c6 → ∀ c9 : Fin 3, c4 ≠ c9 → c6 ≠ c9 → c2 ≠ c9 → False := by decide +kernel
  exact key (col 0) (col 3) (hcol (0, 3) (by simp)) (col 8) (hcol (3, 8) (by simp)) (hcol (0, 8) (by simp)) (col 4) (hcol (0, 4) (by simp)) (hcol (4, 8) (by simp)) (col 5) (hcol (5, 8) (by simp)) (hcol (3, 5) (by simp)) (col 1) (hcol (1, 5) (by simp)) (hcol (1, 3) (by simp)) (col 7) (hcol (0, 7) (by simp)) (hcol (1, 7) (by simp)) (col 2) (hcol (2, 7) (by simp)) (hcol (0, 2) (by simp)) (col 6) (hcol (3, 6) (by simp)) (hcol (1, 6) (by simp)) (col 9) (hcol (4, 9) (by simp)) (hcol (6, 9) (by simp)) (hcol (2, 9) (by simp))
