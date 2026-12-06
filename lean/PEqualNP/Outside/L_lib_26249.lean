import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26249 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 3), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (3, 9), (4, 5), (4, 6), (4, 7), (4, 9), (5, 6), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c0 : Fin 3, ∀ c1 : Fin 3, c0 ≠ c1 → ∀ c8 : Fin 3, c1 ≠ c8 → c0 ≠ c8 → ∀ c9 : Fin 3, c0 ≠ c9 → c8 ≠ c9 → ∀ c3 : Fin 3, c0 ≠ c3 → c3 ≠ c9 → ∀ c6 : Fin 3, c3 ≠ c6 → c1 ≠ c6 → ∀ c4 : Fin 3, c4 ≠ c9 → c4 ≠ c6 → ∀ c7 : Fin 3, c1 ≠ c7 → c4 ≠ c7 → ∀ c2 : Fin 3, c2 ≠ c7 → c2 ≠ c8 → ∀ c5 : Fin 3, c4 ≠ c5 → c5 ≠ c6 → c2 ≠ c5 → False := by decide +kernel
  exact key (col 0) (col 1) (hcol (0, 1) (by simp)) (col 8) (hcol (1, 8) (by simp)) (hcol (0, 8) (by simp)) (col 9) (hcol (0, 9) (by simp)) (hcol (8, 9) (by simp)) (col 3) (hcol (0, 3) (by simp)) (hcol (3, 9) (by simp)) (col 6) (hcol (3, 6) (by simp)) (hcol (1, 6) (by simp)) (col 4) (hcol (4, 9) (by simp)) (hcol (4, 6) (by simp)) (col 7) (hcol (1, 7) (by simp)) (hcol (4, 7) (by simp)) (col 2) (hcol (2, 7) (by simp)) (hcol (2, 8) (by simp)) (col 5) (hcol (4, 5) (by simp)) (hcol (5, 6) (by simp)) (hcol (2, 5) (by simp))
