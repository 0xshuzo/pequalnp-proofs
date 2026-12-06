import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_27118 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 5), (0, 9), (0, 12), (1, 4), (1, 5), (1, 13), (2, 3), (2, 6), (2, 7), (2, 11), (2, 13), (3, 7), (3, 10), (4, 5), (4, 12), (5, 9), (6, 8), (6, 9), (7, 11), (8, 10), (8, 14), (10, 14), (11, 13), (11, 14), (12, 13)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c2 : Fin 3, ∀ c11 : Fin 3, c2 ≠ c11 → ∀ c13 : Fin 3, c2 ≠ c13 → c11 ≠ c13 → ∀ c7 : Fin 3, c2 ≠ c7 → c7 ≠ c11 → ∀ c3 : Fin 3, c2 ≠ c3 → c3 ≠ c7 → ∀ c1 : Fin 3, c1 ≠ c13 → ∀ c4 : Fin 3, c1 ≠ c4 → ∀ c5 : Fin 3, c1 ≠ c5 → c4 ≠ c5 → ∀ c0 : Fin 3, c0 ≠ c4 → c0 ≠ c5 → ∀ c12 : Fin 3, c12 ≠ c13 → c4 ≠ c12 → c0 ≠ c12 → ∀ c9 : Fin 3, c5 ≠ c9 → c0 ≠ c9 → ∀ c6 : Fin 3, c2 ≠ c6 → c6 ≠ c9 → ∀ c8 : Fin 3, c6 ≠ c8 → ∀ c10 : Fin 3, c3 ≠ c10 → c8 ≠ c10 → ∀ c14 : Fin 3, c11 ≠ c14 → c8 ≠ c14 → c10 ≠ c14 → False := by decide +kernel
  exact key (col 2) (col 11) (h (2, 11) (by decide)) (col 13) (h (2, 13) (by decide)) (h (11, 13) (by decide)) (col 7) (h (2, 7) (by decide)) (h (7, 11) (by decide)) (col 3) (h (2, 3) (by decide)) (h (3, 7) (by decide)) (col 1) (h (1, 13) (by decide)) (col 4) (h (1, 4) (by decide)) (col 5) (h (1, 5) (by decide)) (h (4, 5) (by decide)) (col 0) (h (0, 4) (by decide)) (h (0, 5) (by decide)) (col 12) (h (12, 13) (by decide)) (h (4, 12) (by decide)) (h (0, 12) (by decide)) (col 9) (h (5, 9) (by decide)) (h (0, 9) (by decide)) (col 6) (h (2, 6) (by decide)) (h (6, 9) (by decide)) (col 8) (h (6, 8) (by decide)) (col 10) (h (3, 10) (by decide)) (h (8, 10) (by decide)) (col 14) (h (11, 14) (by decide)) (h (8, 14) (by decide)) (h (10, 14) (by decide))
