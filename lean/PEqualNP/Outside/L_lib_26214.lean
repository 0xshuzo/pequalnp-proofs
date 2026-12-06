import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26214 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 4), (0, 6), (0, 7), (1, 5), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 7), (5, 8), (6, 7)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c5 : Fin 3, ∀ c3 : Fin 3, c3 ≠ c5 → ∀ c0 : Fin 3, c0 ≠ c3 → ∀ c6 : Fin 3, c0 ≠ c6 → c3 ≠ c6 → ∀ c7 : Fin 3, c0 ≠ c7 → c6 ≠ c7 → ∀ c4 : Fin 3, c0 ≠ c4 → c4 ≠ c5 → c4 ≠ c7 → ∀ c1 : Fin 3, c1 ≠ c5 → c1 ≠ c6 → ∀ c8 : Fin 3, c5 ≠ c8 → c1 ≠ c8 → ∀ c2 : Fin 3, c2 ≠ c7 → c2 ≠ c5 → c2 ≠ c8 → False := by decide +kernel
  exact key (col 5) (col 3) (hcol (3, 5) (by simp)) (col 0) (hcol (0, 3) (by simp)) (col 6) (hcol (0, 6) (by simp)) (hcol (3, 6) (by simp)) (col 7) (hcol (0, 7) (by simp)) (hcol (6, 7) (by simp)) (col 4) (hcol (0, 4) (by simp)) (hcol (4, 5) (by simp)) (hcol (4, 7) (by simp)) (col 1) (hcol (1, 5) (by simp)) (hcol (1, 6) (by simp)) (col 8) (hcol (5, 8) (by simp)) (hcol (1, 8) (by simp)) (col 2) (hcol (2, 7) (by simp)) (hcol (2, 5) (by simp)) (hcol (2, 8) (by simp))
