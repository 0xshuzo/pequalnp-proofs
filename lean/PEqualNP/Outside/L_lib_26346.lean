import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_26346 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 7), (0, 9), (1, 2), (1, 5), (1, 6), (1, 8), (2, 5), (2, 6), (3, 4), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 7), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c1 : Fin 3, ∀ c8 : Fin 3, c1 ≠ c8 → ∀ c3 : Fin 3, c3 ≠ c8 → ∀ c4 : Fin 3, c4 ≠ c8 → c3 ≠ c4 → ∀ c7 : Fin 3, c3 ≠ c7 → c4 ≠ c7 → ∀ c0 : Fin 3, c0 ≠ c1 → c0 ≠ c7 → ∀ c9 : Fin 3, c8 ≠ c9 → c3 ≠ c9 → c0 ≠ c9 → ∀ c5 : Fin 3, c1 ≠ c5 → c5 ≠ c7 → ∀ c2 : Fin 3, c1 ≠ c2 → c2 ≠ c5 → ∀ c6 : Fin 3, c1 ≠ c6 → c3 ≠ c6 → c2 ≠ c6 → False := by decide +kernel
  exact key (col 1) (col 8) (h (1, 8) (by decide)) (col 3) (h (3, 8) (by decide)) (col 4) (h (4, 8) (by decide)) (h (3, 4) (by decide)) (col 7) (h (3, 7) (by decide)) (h (4, 7) (by decide)) (col 0) (h (0, 1) (by decide)) (h (0, 7) (by decide)) (col 9) (h (8, 9) (by decide)) (h (3, 9) (by decide)) (h (0, 9) (by decide)) (col 5) (h (1, 5) (by decide)) (h (5, 7) (by decide)) (col 2) (h (1, 2) (by decide)) (h (2, 5) (by decide)) (col 6) (h (1, 6) (by decide)) (h (3, 6) (by decide)) (h (2, 6) (by decide))
