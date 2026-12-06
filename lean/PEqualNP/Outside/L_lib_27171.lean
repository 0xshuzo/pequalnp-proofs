import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_27171 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 6), (1, 2), (1, 11), (1, 12), (1, 14), (1, 15), (1, 17), (2, 3), (2, 5), (2, 8), (2, 10), (2, 12), (3, 6), (3, 8), (3, 9), (3, 13), (3, 15), (4, 7), (4, 9), (4, 11), (4, 15), (5, 7), (5, 9), (5, 14), (6, 13), (6, 14), (6, 15), (7, 10), (7, 12), (7, 16), (8, 15), (9, 13), (10, 11), (10, 13), (10, 14), (10, 15), (11, 16), (12, 13), (12, 17), (13, 14), (13, 15), (15, 16), (16, 17)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c15 : Fin 3, ∀ c1 : Fin 3, c1 ≠ c15 → ∀ c13 : Fin 3, c13 ≠ c15 → ∀ c3 : Fin 3, c3 ≠ c15 → c3 ≠ c13 → ∀ c6 : Fin 3, c6 ≠ c15 → c6 ≠ c13 → c3 ≠ c6 → ∀ c14 : Fin 3, c1 ≠ c14 → c13 ≠ c14 → c6 ≠ c14 → ∀ c10 : Fin 3, c10 ≠ c15 → c10 ≠ c13 → c10 ≠ c14 → ∀ c2 : Fin 3, c1 ≠ c2 → c2 ≠ c3 → c2 ≠ c10 → ∀ c12 : Fin 3, c1 ≠ c12 → c12 ≠ c13 → c2 ≠ c12 → ∀ c8 : Fin 3, c8 ≠ c15 → c3 ≠ c8 → c2 ≠ c8 → ∀ c7 : Fin 3, c7 ≠ c10 → c7 ≠ c12 → ∀ c5 : Fin 3, c5 ≠ c14 → c2 ≠ c5 → c5 ≠ c7 → ∀ c9 : Fin 3, c9 ≠ c13 → c3 ≠ c9 → c5 ≠ c9 → ∀ c4 : Fin 3, c4 ≠ c15 → c4 ≠ c7 → c4 ≠ c9 → ∀ c11 : Fin 3, c1 ≠ c11 → c10 ≠ c11 → c4 ≠ c11 → ∀ c16 : Fin 3, c15 ≠ c16 → c7 ≠ c16 → c11 ≠ c16 → ∀ c17 : Fin 3, c1 ≠ c17 → c12 ≠ c17 → c16 ≠ c17 → ∀ c0 : Fin 3, c0 ≠ c1 → c0 ≠ c6 → False := by decide +kernel
  exact key (col 15) (col 1) (h (1, 15) (by decide)) (col 13) (h (13, 15) (by decide)) (col 3) (h (3, 15) (by decide)) (h (3, 13) (by decide)) (col 6) (h (6, 15) (by decide)) (h (6, 13) (by decide)) (h (3, 6) (by decide)) (col 14) (h (1, 14) (by decide)) (h (13, 14) (by decide)) (h (6, 14) (by decide)) (col 10) (h (10, 15) (by decide)) (h (10, 13) (by decide)) (h (10, 14) (by decide)) (col 2) (h (1, 2) (by decide)) (h (2, 3) (by decide)) (h (2, 10) (by decide)) (col 12) (h (1, 12) (by decide)) (h (12, 13) (by decide)) (h (2, 12) (by decide)) (col 8) (h (8, 15) (by decide)) (h (3, 8) (by decide)) (h (2, 8) (by decide)) (col 7) (h (7, 10) (by decide)) (h (7, 12) (by decide)) (col 5) (h (5, 14) (by decide)) (h (2, 5) (by decide)) (h (5, 7) (by decide)) (col 9) (h (9, 13) (by decide)) (h (3, 9) (by decide)) (h (5, 9) (by decide)) (col 4) (h (4, 15) (by decide)) (h (4, 7) (by decide)) (h (4, 9) (by decide)) (col 11) (h (1, 11) (by decide)) (h (10, 11) (by decide)) (h (4, 11) (by decide)) (col 16) (h (15, 16) (by decide)) (h (7, 16) (by decide)) (h (11, 16) (by decide)) (col 17) (h (1, 17) (by decide)) (h (12, 17) (by decide)) (h (16, 17) (by decide)) (col 0) (h (0, 1) (by decide)) (h (0, 6) (by decide))
