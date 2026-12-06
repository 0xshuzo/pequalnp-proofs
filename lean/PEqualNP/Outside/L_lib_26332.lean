import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26332 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 5), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9), (5, 6)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c0 : Fin 3, ∀ c5 : Fin 3, c0 ≠ c5 → ∀ c6 : Fin 3, c0 ≠ c6 → c5 ≠ c6 → ∀ c1 : Fin 3, c1 ≠ c5 → c1 ≠ c6 → ∀ c3 : Fin 3, c1 ≠ c3 → c3 ≠ c5 → ∀ c4 : Fin 3, c4 ≠ c6 → c1 ≠ c4 → ∀ c7 : Fin 3, c0 ≠ c7 → c3 ≠ c7 → ∀ c8 : Fin 3, c4 ≠ c8 → c0 ≠ c8 → ∀ c2 : Fin 3, c2 ≠ c7 → c2 ≠ c8 → ∀ c9 : Fin 3, c4 ≠ c9 → c2 ≠ c9 → c3 ≠ c9 → False := by decide +kernel
  exact key (col 0) (col 5) (hcol (0, 5) (by simp)) (col 6) (hcol (0, 6) (by simp)) (hcol (5, 6) (by simp)) (col 1) (hcol (1, 5) (by simp)) (hcol (1, 6) (by simp)) (col 3) (hcol (1, 3) (by simp)) (hcol (3, 5) (by simp)) (col 4) (hcol (4, 6) (by simp)) (hcol (1, 4) (by simp)) (col 7) (hcol (0, 7) (by simp)) (hcol (3, 7) (by simp)) (col 8) (hcol (4, 8) (by simp)) (hcol (0, 8) (by simp)) (col 2) (hcol (2, 7) (by simp)) (hcol (2, 8) (by simp)) (col 9) (hcol (4, 9) (by simp)) (hcol (2, 9) (by simp)) (hcol (3, 9) (by simp))
