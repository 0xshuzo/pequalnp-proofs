import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26262 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 6), (0, 8), (0, 9), (1, 2), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (6, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c6 : Fin 3, ∀ c2 : Fin 3, c2 ≠ c6 → ∀ c4 : Fin 3, c2 ≠ c4 → c4 ≠ c6 → ∀ c1 : Fin 3, c1 ≠ c2 → c1 ≠ c6 → ∀ c5 : Fin 3, c4 ≠ c5 → c2 ≠ c5 → ∀ c7 : Fin 3, c5 ≠ c7 → c1 ≠ c7 → ∀ c3 : Fin 3, c3 ≠ c4 → c3 ≠ c7 → ∀ c0 : Fin 3, c0 ≠ c6 → ∀ c8 : Fin 3, c3 ≠ c8 → c0 ≠ c8 → ∀ c9 : Fin 3, c0 ≠ c9 → c8 ≠ c9 → c6 ≠ c9 → False := by decide +kernel
  exact key (col 6) (col 2) (hcol (2, 6) (by simp)) (col 4) (hcol (2, 4) (by simp)) (hcol (4, 6) (by simp)) (col 1) (hcol (1, 2) (by simp)) (hcol (1, 6) (by simp)) (col 5) (hcol (4, 5) (by simp)) (hcol (2, 5) (by simp)) (col 7) (hcol (5, 7) (by simp)) (hcol (1, 7) (by simp)) (col 3) (hcol (3, 4) (by simp)) (hcol (3, 7) (by simp)) (col 0) (hcol (0, 6) (by simp)) (col 8) (hcol (3, 8) (by simp)) (hcol (0, 8) (by simp)) (col 9) (hcol (0, 9) (by simp)) (hcol (8, 9) (by simp)) (hcol (6, 9) (by simp))
