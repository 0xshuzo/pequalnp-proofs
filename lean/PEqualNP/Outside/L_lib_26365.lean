import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_26365 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 6), (0, 8), (0, 9), (1, 4), (1, 6), (1, 9), (2, 3), (2, 4), (2, 5), (2, 7), (3, 5), (3, 8), (4, 5), (5, 6), (5, 7), (5, 8), (7, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c5 : Fin 3, ∀ c2 : Fin 3, c2 ≠ c5 → ∀ c3 : Fin 3, c3 ≠ c5 → c2 ≠ c3 → ∀ c8 : Fin 3, c5 ≠ c8 → c3 ≠ c8 → ∀ c4 : Fin 3, c4 ≠ c5 → c2 ≠ c4 → ∀ c7 : Fin 3, c5 ≠ c7 → c2 ≠ c7 → ∀ c9 : Fin 3, c8 ≠ c9 → c7 ≠ c9 → ∀ c0 : Fin 3, c0 ≠ c8 → c0 ≠ c9 → ∀ c1 : Fin 3, c1 ≠ c4 → c1 ≠ c9 → ∀ c6 : Fin 3, c5 ≠ c6 → c0 ≠ c6 → c1 ≠ c6 → False := by decide +kernel
  exact key (col 5) (col 2) (h (2, 5) (by decide)) (col 3) (h (3, 5) (by decide)) (h (2, 3) (by decide)) (col 8) (h (5, 8) (by decide)) (h (3, 8) (by decide)) (col 4) (h (4, 5) (by decide)) (h (2, 4) (by decide)) (col 7) (h (5, 7) (by decide)) (h (2, 7) (by decide)) (col 9) (h (8, 9) (by decide)) (h (7, 9) (by decide)) (col 0) (h (0, 8) (by decide)) (h (0, 9) (by decide)) (col 1) (h (1, 4) (by decide)) (h (1, 9) (by decide)) (col 6) (h (5, 6) (by decide)) (h (0, 6) (by decide)) (h (1, 6) (by decide))
