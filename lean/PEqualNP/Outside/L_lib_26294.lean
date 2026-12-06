import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_26294 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 5), (0, 7), (1, 3), (1, 4), (1, 6), (1, 8), (2, 3), (2, 5), (2, 7), (2, 8), (2, 9), (3, 4), (3, 7), (3, 8), (4, 9), (5, 6), (6, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c2 : Fin 3, ∀ c3 : Fin 3, c2 ≠ c3 → ∀ c7 : Fin 3, c2 ≠ c7 → c3 ≠ c7 → ∀ c0 : Fin 3, c0 ≠ c2 → c0 ≠ c7 → ∀ c5 : Fin 3, c2 ≠ c5 → c0 ≠ c5 → ∀ c8 : Fin 3, c2 ≠ c8 → c3 ≠ c8 → ∀ c1 : Fin 3, c1 ≠ c3 → c1 ≠ c8 → ∀ c4 : Fin 3, c3 ≠ c4 → c1 ≠ c4 → ∀ c6 : Fin 3, c5 ≠ c6 → c1 ≠ c6 → ∀ c9 : Fin 3, c2 ≠ c9 → c4 ≠ c9 → c6 ≠ c9 → False := by decide +kernel
  exact key (col 2) (col 3) (h (2, 3) (by decide)) (col 7) (h (2, 7) (by decide)) (h (3, 7) (by decide)) (col 0) (h (0, 2) (by decide)) (h (0, 7) (by decide)) (col 5) (h (2, 5) (by decide)) (h (0, 5) (by decide)) (col 8) (h (2, 8) (by decide)) (h (3, 8) (by decide)) (col 1) (h (1, 3) (by decide)) (h (1, 8) (by decide)) (col 4) (h (3, 4) (by decide)) (h (1, 4) (by decide)) (col 6) (h (5, 6) (by decide)) (h (1, 6) (by decide)) (col 9) (h (2, 9) (by decide)) (h (4, 9) (by decide)) (h (6, 9) (by decide))
