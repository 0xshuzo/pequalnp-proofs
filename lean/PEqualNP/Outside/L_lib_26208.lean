import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26208 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 6), (0, 7), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 6), (3, 4), (3, 5), (3, 7), (4, 6), (4, 7)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c3 : Fin 3, ∀ c4 : Fin 3, c3 ≠ c4 → ∀ c7 : Fin 3, c3 ≠ c7 → c4 ≠ c7 → ∀ c1 : Fin 3, c1 ≠ c4 → c1 ≠ c3 → ∀ c5 : Fin 3, c1 ≠ c5 → c3 ≠ c5 → ∀ c0 : Fin 3, c0 ≠ c7 → c0 ≠ c5 → ∀ c6 : Fin 3, c4 ≠ c6 → c0 ≠ c6 → ∀ c2 : Fin 3, c2 ≠ c4 → c2 ≠ c3 → c2 ≠ c6 → False := by decide +kernel
  exact key (col 3) (col 4) (hcol (3, 4) (by simp)) (col 7) (hcol (3, 7) (by simp)) (hcol (4, 7) (by simp)) (col 1) (hcol (1, 4) (by simp)) (hcol (1, 3) (by simp)) (col 5) (hcol (1, 5) (by simp)) (hcol (3, 5) (by simp)) (col 0) (hcol (0, 7) (by simp)) (hcol (0, 5) (by simp)) (col 6) (hcol (4, 6) (by simp)) (hcol (0, 6) (by simp)) (col 2) (hcol (2, 4) (by simp)) (hcol (2, 3) (by simp)) (hcol (2, 6) (by simp))
