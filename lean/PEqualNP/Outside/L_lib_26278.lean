import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26278 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 3), (2, 4), (2, 5), (2, 7), (3, 4), (3, 6), (3, 8), (4, 5), (4, 9), (5, 9), (6, 7), (6, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c5 : Fin 3, ∀ c9 : Fin 3, c5 ≠ c9 → ∀ c4 : Fin 3, c4 ≠ c9 → c4 ≠ c5 → ∀ c2 : Fin 3, c2 ≠ c4 → c2 ≠ c5 → ∀ c3 : Fin 3, c3 ≠ c4 → c2 ≠ c3 → ∀ c6 : Fin 3, c3 ≠ c6 → c6 ≠ c9 → ∀ c0 : Fin 3, c0 ≠ c6 → c0 ≠ c5 → ∀ c8 : Fin 3, c3 ≠ c8 → c0 ≠ c8 → ∀ c1 : Fin 3, c1 ≠ c8 → c1 ≠ c9 → ∀ c7 : Fin 3, c2 ≠ c7 → c6 ≠ c7 → c1 ≠ c7 → False := by decide +kernel
  exact key (col 5) (col 9) (hcol (5, 9) (by simp)) (col 4) (hcol (4, 9) (by simp)) (hcol (4, 5) (by simp)) (col 2) (hcol (2, 4) (by simp)) (hcol (2, 5) (by simp)) (col 3) (hcol (3, 4) (by simp)) (hcol (2, 3) (by simp)) (col 6) (hcol (3, 6) (by simp)) (hcol (6, 9) (by simp)) (col 0) (hcol (0, 6) (by simp)) (hcol (0, 5) (by simp)) (col 8) (hcol (3, 8) (by simp)) (hcol (0, 8) (by simp)) (col 1) (hcol (1, 8) (by simp)) (hcol (1, 9) (by simp)) (col 7) (hcol (2, 7) (by simp)) (hcol (6, 7) (by simp)) (hcol (1, 7) (by simp))
