import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_27216 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 12), (0, 19), (1, 3), (1, 5), (1, 19), (2, 13), (2, 19), (3, 12), (3, 13), (3, 17), (4, 7), (4, 15), (4, 17), (5, 13), (5, 16), (6, 15), (6, 17), (6, 20), (7, 8), (7, 9), (7, 11), (8, 12), (8, 20), (9, 14), (9, 15), (9, 18), (10, 14), (10, 15), (10, 20), (10, 21), (11, 18), (11, 20), (11, 21), (13, 16), (13, 17), (14, 18), (14, 21), (16, 17), (18, 21)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c13 : Fin 3, ∀ c17 : Fin 3, c13 ≠ c17 → ∀ c3 : Fin 3, c3 ≠ c13 → c3 ≠ c17 → ∀ c16 : Fin 3, c13 ≠ c16 → c16 ≠ c17 → ∀ c5 : Fin 3, c5 ≠ c13 → c5 ≠ c16 → ∀ c1 : Fin 3, c1 ≠ c3 → c1 ≠ c5 → ∀ c2 : Fin 3, c2 ≠ c13 → ∀ c19 : Fin 3, c1 ≠ c19 → c2 ≠ c19 → ∀ c0 : Fin 3, c0 ≠ c2 → c0 ≠ c19 → ∀ c12 : Fin 3, c3 ≠ c12 → c0 ≠ c12 → ∀ c4 : Fin 3, c4 ≠ c17 → ∀ c7 : Fin 3, c4 ≠ c7 → ∀ c8 : Fin 3, c8 ≠ c12 → c7 ≠ c8 → ∀ c9 : Fin 3, c7 ≠ c9 → ∀ c15 : Fin 3, c4 ≠ c15 → c9 ≠ c15 → ∀ c6 : Fin 3, c6 ≠ c17 → c6 ≠ c15 → ∀ c20 : Fin 3, c8 ≠ c20 → c6 ≠ c20 → ∀ c10 : Fin 3, c10 ≠ c15 → c10 ≠ c20 → ∀ c11 : Fin 3, c7 ≠ c11 → c11 ≠ c20 → ∀ c14 : Fin 3, c9 ≠ c14 → c10 ≠ c14 → ∀ c18 : Fin 3, c9 ≠ c18 → c11 ≠ c18 → c14 ≠ c18 → ∀ c21 : Fin 3, c10 ≠ c21 → c11 ≠ c21 → c14 ≠ c21 → c18 ≠ c21 → False := by decide +kernel
  exact key (col 13) (col 17) (h (13, 17) (by decide)) (col 3) (h (3, 13) (by decide)) (h (3, 17) (by decide)) (col 16) (h (13, 16) (by decide)) (h (16, 17) (by decide)) (col 5) (h (5, 13) (by decide)) (h (5, 16) (by decide)) (col 1) (h (1, 3) (by decide)) (h (1, 5) (by decide)) (col 2) (h (2, 13) (by decide)) (col 19) (h (1, 19) (by decide)) (h (2, 19) (by decide)) (col 0) (h (0, 2) (by decide)) (h (0, 19) (by decide)) (col 12) (h (3, 12) (by decide)) (h (0, 12) (by decide)) (col 4) (h (4, 17) (by decide)) (col 7) (h (4, 7) (by decide)) (col 8) (h (8, 12) (by decide)) (h (7, 8) (by decide)) (col 9) (h (7, 9) (by decide)) (col 15) (h (4, 15) (by decide)) (h (9, 15) (by decide)) (col 6) (h (6, 17) (by decide)) (h (6, 15) (by decide)) (col 20) (h (8, 20) (by decide)) (h (6, 20) (by decide)) (col 10) (h (10, 15) (by decide)) (h (10, 20) (by decide)) (col 11) (h (7, 11) (by decide)) (h (11, 20) (by decide)) (col 14) (h (9, 14) (by decide)) (h (10, 14) (by decide)) (col 18) (h (9, 18) (by decide)) (h (11, 18) (by decide)) (h (14, 18) (by decide)) (col 21) (h (10, 21) (by decide)) (h (11, 21) (by decide)) (h (14, 21) (by decide)) (h (18, 21) (by decide))
