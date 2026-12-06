import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_26367 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 4), (0, 6), (1, 3), (1, 7), (1, 9), (2, 5), (2, 7), (2, 8), (3, 4), (3, 5), (3, 8), (4, 7), (5, 6), (5, 7), (5, 8), (6, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c5 : Fin 3, ∀ c2 : Fin 3, c2 ≠ c5 → ∀ c7 : Fin 3, c5 ≠ c7 → c2 ≠ c7 → ∀ c8 : Fin 3, c5 ≠ c8 → c2 ≠ c8 → ∀ c3 : Fin 3, c3 ≠ c5 → c3 ≠ c8 → ∀ c1 : Fin 3, c1 ≠ c7 → c1 ≠ c3 → ∀ c4 : Fin 3, c4 ≠ c7 → c3 ≠ c4 → ∀ c0 : Fin 3, c0 ≠ c2 → c0 ≠ c4 → ∀ c6 : Fin 3, c5 ≠ c6 → c0 ≠ c6 → ∀ c9 : Fin 3, c8 ≠ c9 → c1 ≠ c9 → c6 ≠ c9 → False := by decide +kernel
  exact key (col 5) (col 2) (h (2, 5) (by decide)) (col 7) (h (5, 7) (by decide)) (h (2, 7) (by decide)) (col 8) (h (5, 8) (by decide)) (h (2, 8) (by decide)) (col 3) (h (3, 5) (by decide)) (h (3, 8) (by decide)) (col 1) (h (1, 7) (by decide)) (h (1, 3) (by decide)) (col 4) (h (4, 7) (by decide)) (h (3, 4) (by decide)) (col 0) (h (0, 2) (by decide)) (h (0, 4) (by decide)) (col 6) (h (5, 6) (by decide)) (h (0, 6) (by decide)) (col 9) (h (8, 9) (by decide)) (h (1, 9) (by decide)) (h (6, 9) (by decide))
