import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_27235 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 6), (0, 11), (0, 15), (0, 21), (1, 3), (1, 12), (1, 13), (2, 4), (2, 14), (2, 19), (2, 22), (3, 12), (3, 13), (4, 15), (4, 18), (5, 8), (5, 16), (5, 20), (6, 10), (6, 18), (7, 18), (7, 21), (7, 22), (8, 13), (8, 16), (9, 15), (9, 18), (9, 21), (10, 14), (10, 21), (10, 22), (11, 13), (11, 19), (12, 16), (14, 18), (15, 19), (16, 18), (16, 20), (17, 18), (17, 19), (17, 22), (18, 20)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c18 : Fin 3, ∀ c16 : Fin 3, c16 ≠ c18 → ∀ c20 : Fin 3, c18 ≠ c20 → c16 ≠ c20 → ∀ c5 : Fin 3, c5 ≠ c16 → c5 ≠ c20 → ∀ c8 : Fin 3, c8 ≠ c16 → c5 ≠ c8 → ∀ c13 : Fin 3, c8 ≠ c13 → ∀ c1 : Fin 3, c1 ≠ c13 → ∀ c3 : Fin 3, c3 ≠ c13 → c1 ≠ c3 → ∀ c12 : Fin 3, c12 ≠ c16 → c1 ≠ c12 → c3 ≠ c12 → ∀ c4 : Fin 3, c4 ≠ c18 → ∀ c2 : Fin 3, c2 ≠ c4 → ∀ c14 : Fin 3, c14 ≠ c18 → c2 ≠ c14 → ∀ c10 : Fin 3, c10 ≠ c14 → ∀ c22 : Fin 3, c2 ≠ c22 → c10 ≠ c22 → ∀ c6 : Fin 3, c6 ≠ c18 → c6 ≠ c10 → ∀ c7 : Fin 3, c7 ≠ c18 → c7 ≠ c22 → ∀ c21 : Fin 3, c10 ≠ c21 → c7 ≠ c21 → ∀ c0 : Fin 3, c0 ≠ c6 → c0 ≠ c21 → ∀ c15 : Fin 3, c4 ≠ c15 → c0 ≠ c15 → ∀ c9 : Fin 3, c9 ≠ c18 → c9 ≠ c21 → c9 ≠ c15 → ∀ c19 : Fin 3, c2 ≠ c19 → c15 ≠ c19 → ∀ c11 : Fin 3, c11 ≠ c13 → c0 ≠ c11 → c11 ≠ c19 → ∀ c17 : Fin 3, c17 ≠ c18 → c17 ≠ c22 → c17 ≠ c19 → False := by decide +kernel
  exact key (col 18) (col 16) (h (16, 18) (by decide)) (col 20) (h (18, 20) (by decide)) (h (16, 20) (by decide)) (col 5) (h (5, 16) (by decide)) (h (5, 20) (by decide)) (col 8) (h (8, 16) (by decide)) (h (5, 8) (by decide)) (col 13) (h (8, 13) (by decide)) (col 1) (h (1, 13) (by decide)) (col 3) (h (3, 13) (by decide)) (h (1, 3) (by decide)) (col 12) (h (12, 16) (by decide)) (h (1, 12) (by decide)) (h (3, 12) (by decide)) (col 4) (h (4, 18) (by decide)) (col 2) (h (2, 4) (by decide)) (col 14) (h (14, 18) (by decide)) (h (2, 14) (by decide)) (col 10) (h (10, 14) (by decide)) (col 22) (h (2, 22) (by decide)) (h (10, 22) (by decide)) (col 6) (h (6, 18) (by decide)) (h (6, 10) (by decide)) (col 7) (h (7, 18) (by decide)) (h (7, 22) (by decide)) (col 21) (h (10, 21) (by decide)) (h (7, 21) (by decide)) (col 0) (h (0, 6) (by decide)) (h (0, 21) (by decide)) (col 15) (h (4, 15) (by decide)) (h (0, 15) (by decide)) (col 9) (h (9, 18) (by decide)) (h (9, 21) (by decide)) (h (9, 15) (by decide)) (col 19) (h (2, 19) (by decide)) (h (15, 19) (by decide)) (col 11) (h (11, 13) (by decide)) (h (0, 11) (by decide)) (h (11, 19) (by decide)) (col 17) (h (17, 18) (by decide)) (h (17, 22) (by decide)) (h (17, 19) (by decide))
