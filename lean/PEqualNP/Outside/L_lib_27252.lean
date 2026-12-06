import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_27252 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 8), (0, 9), (0, 15), (1, 11), (1, 17), (1, 18), (2, 4), (2, 10), (2, 12), (2, 23), (3, 15), (3, 19), (3, 21), (3, 23), (4, 11), (4, 17), (4, 22), (5, 7), (5, 9), (5, 15), (5, 19), (6, 7), (6, 11), (6, 18), (6, 19), (6, 20), (6, 21), (6, 22), (7, 10), (8, 12), (8, 18), (8, 20), (9, 10), (9, 12), (10, 22), (12, 14), (13, 16), (13, 23), (14, 20), (14, 21), (14, 23), (15, 17), (16, 23), (17, 23)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c6 : Fin 3, ∀ c7 : Fin 3, c6 ≠ c7 → ∀ c5 : Fin 3, c5 ≠ c7 → ∀ c19 : Fin 3, c6 ≠ c19 → c5 ≠ c19 → ∀ c3 : Fin 3, c3 ≠ c19 → ∀ c15 : Fin 3, c5 ≠ c15 → c3 ≠ c15 → ∀ c21 : Fin 3, c6 ≠ c21 → c3 ≠ c21 → ∀ c23 : Fin 3, c3 ≠ c23 → ∀ c14 : Fin 3, c14 ≠ c21 → c14 ≠ c23 → ∀ c17 : Fin 3, c15 ≠ c17 → c17 ≠ c23 → ∀ c20 : Fin 3, c6 ≠ c20 → c14 ≠ c20 → ∀ c0 : Fin 3, c0 ≠ c15 → ∀ c1 : Fin 3, c1 ≠ c17 → c0 ≠ c1 → ∀ c8 : Fin 3, c8 ≠ c20 → c0 ≠ c8 → ∀ c18 : Fin 3, c6 ≠ c18 → c1 ≠ c18 → c8 ≠ c18 → ∀ c9 : Fin 3, c5 ≠ c9 → c0 ≠ c9 → ∀ c12 : Fin 3, c12 ≠ c14 → c8 ≠ c12 → c9 ≠ c12 → ∀ c2 : Fin 3, c2 ≠ c23 → c2 ≠ c12 → ∀ c10 : Fin 3, c7 ≠ c10 → c9 ≠ c10 → c2 ≠ c10 → ∀ c4 : Fin 3, c4 ≠ c17 → c2 ≠ c4 → ∀ c11 : Fin 3, c6 ≠ c11 → c1 ≠ c11 → c4 ≠ c11 → ∀ c22 : Fin 3, c6 ≠ c22 → c10 ≠ c22 → c4 ≠ c22 → ∀ c13 : Fin 3, c13 ≠ c23 → ∀ c16 : Fin 3, c16 ≠ c23 → c13 ≠ c16 → False := by decide +kernel
  exact key (col 6) (col 7) (h (6, 7) (by decide)) (col 5) (h (5, 7) (by decide)) (col 19) (h (6, 19) (by decide)) (h (5, 19) (by decide)) (col 3) (h (3, 19) (by decide)) (col 15) (h (5, 15) (by decide)) (h (3, 15) (by decide)) (col 21) (h (6, 21) (by decide)) (h (3, 21) (by decide)) (col 23) (h (3, 23) (by decide)) (col 14) (h (14, 21) (by decide)) (h (14, 23) (by decide)) (col 17) (h (15, 17) (by decide)) (h (17, 23) (by decide)) (col 20) (h (6, 20) (by decide)) (h (14, 20) (by decide)) (col 0) (h (0, 15) (by decide)) (col 1) (h (1, 17) (by decide)) (h (0, 1) (by decide)) (col 8) (h (8, 20) (by decide)) (h (0, 8) (by decide)) (col 18) (h (6, 18) (by decide)) (h (1, 18) (by decide)) (h (8, 18) (by decide)) (col 9) (h (5, 9) (by decide)) (h (0, 9) (by decide)) (col 12) (h (12, 14) (by decide)) (h (8, 12) (by decide)) (h (9, 12) (by decide)) (col 2) (h (2, 23) (by decide)) (h (2, 12) (by decide)) (col 10) (h (7, 10) (by decide)) (h (9, 10) (by decide)) (h (2, 10) (by decide)) (col 4) (h (4, 17) (by decide)) (h (2, 4) (by decide)) (col 11) (h (6, 11) (by decide)) (h (1, 11) (by decide)) (h (4, 11) (by decide)) (col 22) (h (6, 22) (by decide)) (h (10, 22) (by decide)) (h (4, 22) (by decide)) (col 13) (h (13, 23) (by decide)) (col 16) (h (16, 23) (by decide)) (h (13, 16) (by decide))
