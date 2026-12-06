import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26209 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 4), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 6), (5, 7)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c2 : Fin 3, ∀ c3 : Fin 3, c2 ≠ c3 → ∀ c6 : Fin 3, c2 ≠ c6 → c3 ≠ c6 → ∀ c4 : Fin 3, c2 ≠ c4 → c4 ≠ c6 → ∀ c0 : Fin 3, c0 ≠ c4 → c0 ≠ c2 → ∀ c1 : Fin 3, c0 ≠ c1 → c1 ≠ c3 → ∀ c5 : Fin 3, c1 ≠ c5 → c3 ≠ c5 → ∀ c7 : Fin 3, c2 ≠ c7 → c3 ≠ c7 → c5 ≠ c7 → False := by decide +kernel
  exact key (col 2) (col 3) (hcol (2, 3) (by simp)) (col 6) (hcol (2, 6) (by simp)) (hcol (3, 6) (by simp)) (col 4) (hcol (2, 4) (by simp)) (hcol (4, 6) (by simp)) (col 0) (hcol (0, 4) (by simp)) (hcol (0, 2) (by simp)) (col 1) (hcol (0, 1) (by simp)) (hcol (1, 3) (by simp)) (col 5) (hcol (1, 5) (by simp)) (hcol (3, 5) (by simp)) (col 7) (hcol (2, 7) (by simp)) (hcol (3, 7) (by simp)) (hcol (5, 7) (by simp))
