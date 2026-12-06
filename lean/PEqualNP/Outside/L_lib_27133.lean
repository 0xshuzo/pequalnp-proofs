import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_27133 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 5), (0, 6), (1, 6), (1, 9), (2, 13), (2, 14), (2, 15), (3, 5), (3, 11), (3, 12), (4, 10), (4, 14), (4, 15), (5, 6), (5, 11), (5, 15), (6, 8), (6, 9), (7, 9), (7, 10), (7, 13), (8, 11), (8, 12), (9, 12), (10, 13), (10, 14), (11, 15), (13, 14)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c5 : Fin 3, ∀ c6 : Fin 3, c5 ≠ c6 → ∀ c0 : Fin 3, c0 ≠ c5 → c0 ≠ c6 → ∀ c1 : Fin 3, c1 ≠ c6 → c0 ≠ c1 → ∀ c9 : Fin 3, c6 ≠ c9 → c1 ≠ c9 → ∀ c11 : Fin 3, c5 ≠ c11 → ∀ c15 : Fin 3, c5 ≠ c15 → c11 ≠ c15 → ∀ c3 : Fin 3, c3 ≠ c5 → c3 ≠ c11 → ∀ c8 : Fin 3, c6 ≠ c8 → c8 ≠ c11 → ∀ c12 : Fin 3, c9 ≠ c12 → c3 ≠ c12 → c8 ≠ c12 → ∀ c2 : Fin 3, c2 ≠ c15 → ∀ c13 : Fin 3, c2 ≠ c13 → ∀ c14 : Fin 3, c2 ≠ c14 → c13 ≠ c14 → ∀ c10 : Fin 3, c10 ≠ c13 → c10 ≠ c14 → ∀ c4 : Fin 3, c4 ≠ c15 → c4 ≠ c14 → c4 ≠ c10 → ∀ c7 : Fin 3, c7 ≠ c9 → c7 ≠ c13 → c7 ≠ c10 → False := by decide +kernel
  exact key (col 5) (col 6) (h (5, 6) (by decide)) (col 0) (h (0, 5) (by decide)) (h (0, 6) (by decide)) (col 1) (h (1, 6) (by decide)) (h (0, 1) (by decide)) (col 9) (h (6, 9) (by decide)) (h (1, 9) (by decide)) (col 11) (h (5, 11) (by decide)) (col 15) (h (5, 15) (by decide)) (h (11, 15) (by decide)) (col 3) (h (3, 5) (by decide)) (h (3, 11) (by decide)) (col 8) (h (6, 8) (by decide)) (h (8, 11) (by decide)) (col 12) (h (9, 12) (by decide)) (h (3, 12) (by decide)) (h (8, 12) (by decide)) (col 2) (h (2, 15) (by decide)) (col 13) (h (2, 13) (by decide)) (col 14) (h (2, 14) (by decide)) (h (13, 14) (by decide)) (col 10) (h (10, 13) (by decide)) (h (10, 14) (by decide)) (col 4) (h (4, 15) (by decide)) (h (4, 14) (by decide)) (h (4, 10) (by decide)) (col 7) (h (7, 9) (by decide)) (h (7, 13) (by decide)) (h (7, 10) (by decide))
