import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26217 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 4), (0, 5), (0, 8), (1, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 6), (2, 7), (3, 4), (3, 7), (3, 8), (5, 7), (6, 8)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c0 : Fin 3, ∀ c2 : Fin 3, c0 ≠ c2 → ∀ c4 : Fin 3, c2 ≠ c4 → c0 ≠ c4 → ∀ c1 : Fin 3, c1 ≠ c4 → ∀ c3 : Fin 3, c3 ≠ c4 → c1 ≠ c3 → ∀ c5 : Fin 3, c1 ≠ c5 → c0 ≠ c5 → ∀ c7 : Fin 3, c2 ≠ c7 → c3 ≠ c7 → c5 ≠ c7 → ∀ c8 : Fin 3, c3 ≠ c8 → c0 ≠ c8 → ∀ c6 : Fin 3, c6 ≠ c8 → c2 ≠ c6 → c1 ≠ c6 → False := by decide +kernel
  exact key (col 0) (col 2) (hcol (0, 2) (by simp)) (col 4) (hcol (2, 4) (by simp)) (hcol (0, 4) (by simp)) (col 1) (hcol (1, 4) (by simp)) (col 3) (hcol (3, 4) (by simp)) (hcol (1, 3) (by simp)) (col 5) (hcol (1, 5) (by simp)) (hcol (0, 5) (by simp)) (col 7) (hcol (2, 7) (by simp)) (hcol (3, 7) (by simp)) (hcol (5, 7) (by simp)) (col 8) (hcol (3, 8) (by simp)) (hcol (0, 8) (by simp)) (col 6) (hcol (6, 8) (by simp)) (hcol (2, 6) (by simp)) (hcol (1, 6) (by simp))
