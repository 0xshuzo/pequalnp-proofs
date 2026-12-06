import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_26339 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 8), (0, 9), (1, 2), (1, 6), (1, 7), (1, 9), (2, 4), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 8), (4, 7), (4, 8), (5, 6), (6, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c1 : Fin 3, ∀ c2 : Fin 3, c1 ≠ c2 → ∀ c6 : Fin 3, c1 ≠ c6 → c2 ≠ c6 → ∀ c5 : Fin 3, c2 ≠ c5 → c5 ≠ c6 → ∀ c3 : Fin 3, c3 ≠ c6 → c3 ≠ c5 → ∀ c7 : Fin 3, c1 ≠ c7 → c2 ≠ c7 → ∀ c4 : Fin 3, c2 ≠ c4 → c4 ≠ c7 → ∀ c8 : Fin 3, c3 ≠ c8 → c4 ≠ c8 → ∀ c0 : Fin 3, c0 ≠ c1 → c0 ≠ c8 → ∀ c9 : Fin 3, c1 ≠ c9 → c6 ≠ c9 → c0 ≠ c9 → False := by decide +kernel
  exact key (col 1) (col 2) (h (1, 2) (by decide)) (col 6) (h (1, 6) (by decide)) (h (2, 6) (by decide)) (col 5) (h (2, 5) (by decide)) (h (5, 6) (by decide)) (col 3) (h (3, 6) (by decide)) (h (3, 5) (by decide)) (col 7) (h (1, 7) (by decide)) (h (2, 7) (by decide)) (col 4) (h (2, 4) (by decide)) (h (4, 7) (by decide)) (col 8) (h (3, 8) (by decide)) (h (4, 8) (by decide)) (col 0) (h (0, 1) (by decide)) (h (0, 8) (by decide)) (col 9) (h (1, 9) (by decide)) (h (6, 9) (by decide)) (h (0, 9) (by decide))
