import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26211 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 3), (0, 6), (1, 2), (1, 4), (1, 5), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (4, 6), (5, 7), (6, 7)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c2 : Fin 3, ∀ c6 : Fin 3, c2 ≠ c6 → ∀ c0 : Fin 3, c0 ≠ c6 → c0 ≠ c2 → ∀ c7 : Fin 3, c2 ≠ c7 → c6 ≠ c7 → ∀ c5 : Fin 3, c5 ≠ c7 → c2 ≠ c5 → ∀ c3 : Fin 3, c0 ≠ c3 → c3 ≠ c5 → ∀ c1 : Fin 3, c1 ≠ c2 → c1 ≠ c5 → ∀ c4 : Fin 3, c3 ≠ c4 → c4 ≠ c6 → c1 ≠ c4 → False := by decide +kernel
  exact key (col 2) (col 6) (hcol (2, 6) (by simp)) (col 0) (hcol (0, 6) (by simp)) (hcol (0, 2) (by simp)) (col 7) (hcol (2, 7) (by simp)) (hcol (6, 7) (by simp)) (col 5) (hcol (5, 7) (by simp)) (hcol (2, 5) (by simp)) (col 3) (hcol (0, 3) (by simp)) (hcol (3, 5) (by simp)) (col 1) (hcol (1, 2) (by simp)) (hcol (1, 5) (by simp)) (col 4) (hcol (3, 4) (by simp)) (hcol (4, 6) (by simp)) (hcol (1, 4) (by simp))
