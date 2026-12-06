import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26229 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 8), (4, 7), (5, 8), (7, 8)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have key : ∀ c0 : Fin 3, ∀ c7 : Fin 3, c0 ≠ c7 → ∀ c8 : Fin 3, c0 ≠ c8 → c7 ≠ c8 → ∀ c4 : Fin 3, c0 ≠ c4 → c4 ≠ c7 → ∀ c5 : Fin 3, c5 ≠ c8 → c0 ≠ c5 → ∀ c1 : Fin 3, c1 ≠ c5 → c1 ≠ c4 → ∀ c2 : Fin 3, c1 ≠ c2 → c2 ≠ c7 → ∀ c6 : Fin 3, c0 ≠ c6 → c2 ≠ c6 → ∀ c3 : Fin 3, c3 ≠ c8 → c3 ≠ c6 → c1 ≠ c3 → False := by decide +kernel
  exact key (col 0) (col 7) (hcol (0, 7) (by simp)) (col 8) (hcol (0, 8) (by simp)) (hcol (7, 8) (by simp)) (col 4) (hcol (0, 4) (by simp)) (hcol (4, 7) (by simp)) (col 5) (hcol (5, 8) (by simp)) (hcol (0, 5) (by simp)) (col 1) (hcol (1, 5) (by simp)) (hcol (1, 4) (by simp)) (col 2) (hcol (1, 2) (by simp)) (hcol (2, 7) (by simp)) (col 6) (hcol (0, 6) (by simp)) (hcol (2, 6) (by simp)) (col 3) (hcol (3, 8) (by simp)) (hcol (3, 6) (by simp)) (hcol (1, 3) (by simp))
