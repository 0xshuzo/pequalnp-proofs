import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_26345 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 2), (0, 4), (0, 5), (0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 3), (2, 6), (3, 8), (3, 9), (4, 5), (4, 8), (5, 6), (5, 7), (5, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c0 : Fin 3, ∀ c5 : Fin 3, c0 ≠ c5 → ∀ c4 : Fin 3, c0 ≠ c4 → c4 ≠ c5 → ∀ c6 : Fin 3, c0 ≠ c6 → c5 ≠ c6 → ∀ c2 : Fin 3, c0 ≠ c2 → c2 ≠ c6 → ∀ c7 : Fin 3, c0 ≠ c7 → c5 ≠ c7 → ∀ c1 : Fin 3, c0 ≠ c1 → c1 ≠ c7 → ∀ c8 : Fin 3, c4 ≠ c8 → c1 ≠ c8 → ∀ c3 : Fin 3, c2 ≠ c3 → c3 ≠ c8 → ∀ c9 : Fin 3, c0 ≠ c9 → c5 ≠ c9 → c3 ≠ c9 → False := by decide +kernel
  exact key (col 0) (col 5) (h (0, 5) (by decide)) (col 4) (h (0, 4) (by decide)) (h (4, 5) (by decide)) (col 6) (h (0, 6) (by decide)) (h (5, 6) (by decide)) (col 2) (h (0, 2) (by decide)) (h (2, 6) (by decide)) (col 7) (h (0, 7) (by decide)) (h (5, 7) (by decide)) (col 1) (h (0, 1) (by decide)) (h (1, 7) (by decide)) (col 8) (h (4, 8) (by decide)) (h (1, 8) (by decide)) (col 3) (h (2, 3) (by decide)) (h (3, 8) (by decide)) (col 9) (h (0, 9) (by decide)) (h (5, 9) (by decide)) (h (3, 9) (by decide))
