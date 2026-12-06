import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_27233 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 10), (0, 17), (1, 4), (1, 5), (1, 7), (1, 12), (1, 15), (1, 16), (1, 18), (1, 21), (2, 3), (2, 5), (2, 7), (2, 11), (3, 12), (3, 13), (3, 18), (4, 8), (4, 14), (4, 19), (4, 20), (5, 13), (6, 12), (6, 13), (6, 14), (6, 15), (7, 17), (8, 10), (8, 17), (8, 21), (9, 14), (9, 22), (10, 14), (10, 15), (11, 17), (11, 18), (11, 21), (13, 16), (14, 16), (14, 22), (19, 20)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c1 : Fin 3, ∀ c4 : Fin 3, c1 ≠ c4 → ∀ c14 : Fin 3, c4 ≠ c14 → ∀ c16 : Fin 3, c1 ≠ c16 → c14 ≠ c16 → ∀ c6 : Fin 3, c6 ≠ c14 → ∀ c13 : Fin 3, c13 ≠ c16 → c6 ≠ c13 → ∀ c5 : Fin 3, c1 ≠ c5 → c5 ≠ c13 → ∀ c12 : Fin 3, c1 ≠ c12 → c6 ≠ c12 → ∀ c3 : Fin 3, c3 ≠ c13 → c3 ≠ c12 → ∀ c2 : Fin 3, c2 ≠ c5 → c2 ≠ c3 → ∀ c7 : Fin 3, c1 ≠ c7 → c2 ≠ c7 → ∀ c15 : Fin 3, c1 ≠ c15 → c6 ≠ c15 → ∀ c10 : Fin 3, c10 ≠ c14 → c10 ≠ c15 → ∀ c8 : Fin 3, c4 ≠ c8 → c8 ≠ c10 → ∀ c17 : Fin 3, c7 ≠ c17 → c8 ≠ c17 → ∀ c0 : Fin 3, c0 ≠ c1 → c0 ≠ c10 → c0 ≠ c17 → ∀ c11 : Fin 3, c2 ≠ c11 → c11 ≠ c17 → ∀ c18 : Fin 3, c1 ≠ c18 → c3 ≠ c18 → c11 ≠ c18 → ∀ c21 : Fin 3, c1 ≠ c21 → c8 ≠ c21 → c11 ≠ c21 → ∀ c9 : Fin 3, c9 ≠ c14 → ∀ c22 : Fin 3, c14 ≠ c22 → c9 ≠ c22 → ∀ c19 : Fin 3, c4 ≠ c19 → ∀ c20 : Fin 3, c4 ≠ c20 → c19 ≠ c20 → False := by decide +kernel
  exact key (col 1) (col 4) (h (1, 4) (by decide)) (col 14) (h (4, 14) (by decide)) (col 16) (h (1, 16) (by decide)) (h (14, 16) (by decide)) (col 6) (h (6, 14) (by decide)) (col 13) (h (13, 16) (by decide)) (h (6, 13) (by decide)) (col 5) (h (1, 5) (by decide)) (h (5, 13) (by decide)) (col 12) (h (1, 12) (by decide)) (h (6, 12) (by decide)) (col 3) (h (3, 13) (by decide)) (h (3, 12) (by decide)) (col 2) (h (2, 5) (by decide)) (h (2, 3) (by decide)) (col 7) (h (1, 7) (by decide)) (h (2, 7) (by decide)) (col 15) (h (1, 15) (by decide)) (h (6, 15) (by decide)) (col 10) (h (10, 14) (by decide)) (h (10, 15) (by decide)) (col 8) (h (4, 8) (by decide)) (h (8, 10) (by decide)) (col 17) (h (7, 17) (by decide)) (h (8, 17) (by decide)) (col 0) (h (0, 1) (by decide)) (h (0, 10) (by decide)) (h (0, 17) (by decide)) (col 11) (h (2, 11) (by decide)) (h (11, 17) (by decide)) (col 18) (h (1, 18) (by decide)) (h (3, 18) (by decide)) (h (11, 18) (by decide)) (col 21) (h (1, 21) (by decide)) (h (8, 21) (by decide)) (h (11, 21) (by decide)) (col 9) (h (9, 14) (by decide)) (col 22) (h (14, 22) (by decide)) (h (9, 22) (by decide)) (col 19) (h (4, 19) (by decide)) (col 20) (h (4, 20) (by decide)) (h (19, 20) (by decide))
