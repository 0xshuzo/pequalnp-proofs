import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_27245 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 12), (0, 18), (1, 3), (1, 10), (1, 16), (2, 4), (2, 8), (2, 12), (3, 7), (3, 14), (3, 18), (3, 21), (4, 7), (4, 13), (4, 21), (5, 6), (5, 9), (5, 15), (5, 22), (6, 11), (6, 13), (6, 14), (6, 21), (7, 8), (7, 16), (8, 19), (8, 22), (9, 18), (9, 20), (9, 21), (10, 12), (10, 15), (11, 12), (11, 15), (12, 13), (12, 17), (12, 19), (14, 22), (15, 16), (16, 22), (17, 18), (17, 20), (19, 20), (20, 22)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c12 : Fin 3, ∀ c0 : Fin 3, c0 ≠ c12 → ∀ c1 : Fin 3, c0 ≠ c1 → ∀ c10 : Fin 3, c10 ≠ c12 → c1 ≠ c10 → ∀ c3 : Fin 3, c1 ≠ c3 → ∀ c18 : Fin 3, c0 ≠ c18 → c3 ≠ c18 → ∀ c17 : Fin 3, c12 ≠ c17 → c17 ≠ c18 → ∀ c7 : Fin 3, c3 ≠ c7 → ∀ c16 : Fin 3, c1 ≠ c16 → c7 ≠ c16 → ∀ c15 : Fin 3, c10 ≠ c15 → c15 ≠ c16 → ∀ c11 : Fin 3, c11 ≠ c12 → c11 ≠ c15 → ∀ c6 : Fin 3, c6 ≠ c11 → ∀ c5 : Fin 3, c5 ≠ c15 → c5 ≠ c6 → ∀ c22 : Fin 3, c16 ≠ c22 → c5 ≠ c22 → ∀ c14 : Fin 3, c3 ≠ c14 → c6 ≠ c14 → c14 ≠ c22 → ∀ c8 : Fin 3, c7 ≠ c8 → c8 ≠ c22 → ∀ c9 : Fin 3, c9 ≠ c18 → c5 ≠ c9 → ∀ c20 : Fin 3, c17 ≠ c20 → c20 ≠ c22 → c9 ≠ c20 → ∀ c21 : Fin 3, c3 ≠ c21 → c6 ≠ c21 → c9 ≠ c21 → ∀ c19 : Fin 3, c12 ≠ c19 → c8 ≠ c19 → c19 ≠ c20 → ∀ c4 : Fin 3, c4 ≠ c7 → c4 ≠ c21 → ∀ c2 : Fin 3, c2 ≠ c12 → c2 ≠ c8 → c2 ≠ c4 → ∀ c13 : Fin 3, c12 ≠ c13 → c6 ≠ c13 → c4 ≠ c13 → False := by decide +kernel
  exact key (col 12) (col 0) (h (0, 12) (by decide)) (col 1) (h (0, 1) (by decide)) (col 10) (h (10, 12) (by decide)) (h (1, 10) (by decide)) (col 3) (h (1, 3) (by decide)) (col 18) (h (0, 18) (by decide)) (h (3, 18) (by decide)) (col 17) (h (12, 17) (by decide)) (h (17, 18) (by decide)) (col 7) (h (3, 7) (by decide)) (col 16) (h (1, 16) (by decide)) (h (7, 16) (by decide)) (col 15) (h (10, 15) (by decide)) (h (15, 16) (by decide)) (col 11) (h (11, 12) (by decide)) (h (11, 15) (by decide)) (col 6) (h (6, 11) (by decide)) (col 5) (h (5, 15) (by decide)) (h (5, 6) (by decide)) (col 22) (h (16, 22) (by decide)) (h (5, 22) (by decide)) (col 14) (h (3, 14) (by decide)) (h (6, 14) (by decide)) (h (14, 22) (by decide)) (col 8) (h (7, 8) (by decide)) (h (8, 22) (by decide)) (col 9) (h (9, 18) (by decide)) (h (5, 9) (by decide)) (col 20) (h (17, 20) (by decide)) (h (20, 22) (by decide)) (h (9, 20) (by decide)) (col 21) (h (3, 21) (by decide)) (h (6, 21) (by decide)) (h (9, 21) (by decide)) (col 19) (h (12, 19) (by decide)) (h (8, 19) (by decide)) (h (19, 20) (by decide)) (col 4) (h (4, 7) (by decide)) (h (4, 21) (by decide)) (col 2) (h (2, 12) (by decide)) (h (2, 8) (by decide)) (h (2, 4) (by decide)) (col 13) (h (12, 13) (by decide)) (h (6, 13) (by decide)) (h (4, 13) (by decide))
