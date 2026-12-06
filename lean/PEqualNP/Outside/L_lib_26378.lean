import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_26378 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 2), (0, 4), (0, 9), (1, 3), (1, 5), (1, 9), (2, 4), (2, 7), (3, 5), (3, 8), (4, 7), (5, 8), (6, 7), (6, 8), (6, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c0 : Fin 3, ∀ c1 : Fin 3, c0 ≠ c1 → ∀ c9 : Fin 3, c0 ≠ c9 → c1 ≠ c9 → ∀ c2 : Fin 3, c0 ≠ c2 → ∀ c4 : Fin 3, c0 ≠ c4 → c2 ≠ c4 → ∀ c7 : Fin 3, c2 ≠ c7 → c4 ≠ c7 → ∀ c6 : Fin 3, c6 ≠ c9 → c6 ≠ c7 → ∀ c3 : Fin 3, c1 ≠ c3 → ∀ c5 : Fin 3, c1 ≠ c5 → c3 ≠ c5 → ∀ c8 : Fin 3, c6 ≠ c8 → c3 ≠ c8 → c5 ≠ c8 → False := by decide +kernel
  exact key (col 0) (col 1) (h (0, 1) (by decide)) (col 9) (h (0, 9) (by decide)) (h (1, 9) (by decide)) (col 2) (h (0, 2) (by decide)) (col 4) (h (0, 4) (by decide)) (h (2, 4) (by decide)) (col 7) (h (2, 7) (by decide)) (h (4, 7) (by decide)) (col 6) (h (6, 9) (by decide)) (h (6, 7) (by decide)) (col 3) (h (1, 3) (by decide)) (col 5) (h (1, 5) (by decide)) (h (3, 5) (by decide)) (col 8) (h (6, 8) (by decide)) (h (3, 8) (by decide)) (h (5, 8) (by decide))
