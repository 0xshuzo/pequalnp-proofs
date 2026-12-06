import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_27211 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 7), (0, 9), (0, 18), (1, 7), (1, 12), (1, 20), (2, 6), (2, 16), (2, 18), (2, 19), (3, 8), (3, 15), (3, 16), (3, 19), (4, 6), (4, 7), (4, 18), (5, 7), (5, 9), (5, 20), (6, 10), (6, 14), (7, 14), (8, 11), (8, 12), (8, 20), (9, 13), (9, 15), (10, 11), (10, 12), (10, 16), (11, 17), (11, 19), (12, 14), (13, 17), (13, 18), (13, 19), (15, 17), (15, 20), (16, 17)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ c7 : Fin 3, ∀ c0 : Fin 3, c0 ≠ c7 → ∀ c9 : Fin 3, c0 ≠ c9 → ∀ c5 : Fin 3, c5 ≠ c7 → c5 ≠ c9 → ∀ c13 : Fin 3, c9 ≠ c13 → ∀ c18 : Fin 3, c0 ≠ c18 → c13 ≠ c18 → ∀ c4 : Fin 3, c4 ≠ c7 → c4 ≠ c18 → ∀ c2 : Fin 3, c2 ≠ c18 → ∀ c6 : Fin 3, c4 ≠ c6 → c2 ≠ c6 → ∀ c19 : Fin 3, c13 ≠ c19 → c2 ≠ c19 → ∀ c14 : Fin 3, c7 ≠ c14 → c6 ≠ c14 → ∀ c3 : Fin 3, c3 ≠ c19 → ∀ c15 : Fin 3, c9 ≠ c15 → c3 ≠ c15 → ∀ c16 : Fin 3, c2 ≠ c16 → c3 ≠ c16 → ∀ c17 : Fin 3, c13 ≠ c17 → c15 ≠ c17 → c16 ≠ c17 → ∀ c10 : Fin 3, c6 ≠ c10 → c10 ≠ c16 → ∀ c11 : Fin 3, c11 ≠ c19 → c11 ≠ c17 → c10 ≠ c11 → ∀ c8 : Fin 3, c3 ≠ c8 → c8 ≠ c11 → ∀ c12 : Fin 3, c12 ≠ c14 → c10 ≠ c12 → c8 ≠ c12 → ∀ c20 : Fin 3, c5 ≠ c20 → c15 ≠ c20 → c8 ≠ c20 → ∀ c1 : Fin 3, c1 ≠ c7 → c1 ≠ c12 → c1 ≠ c20 → False := by decide +kernel
  exact key (col 7) (col 0) (h (0, 7) (by decide)) (col 9) (h (0, 9) (by decide)) (col 5) (h (5, 7) (by decide)) (h (5, 9) (by decide)) (col 13) (h (9, 13) (by decide)) (col 18) (h (0, 18) (by decide)) (h (13, 18) (by decide)) (col 4) (h (4, 7) (by decide)) (h (4, 18) (by decide)) (col 2) (h (2, 18) (by decide)) (col 6) (h (4, 6) (by decide)) (h (2, 6) (by decide)) (col 19) (h (13, 19) (by decide)) (h (2, 19) (by decide)) (col 14) (h (7, 14) (by decide)) (h (6, 14) (by decide)) (col 3) (h (3, 19) (by decide)) (col 15) (h (9, 15) (by decide)) (h (3, 15) (by decide)) (col 16) (h (2, 16) (by decide)) (h (3, 16) (by decide)) (col 17) (h (13, 17) (by decide)) (h (15, 17) (by decide)) (h (16, 17) (by decide)) (col 10) (h (6, 10) (by decide)) (h (10, 16) (by decide)) (col 11) (h (11, 19) (by decide)) (h (11, 17) (by decide)) (h (10, 11) (by decide)) (col 8) (h (3, 8) (by decide)) (h (8, 11) (by decide)) (col 12) (h (12, 14) (by decide)) (h (10, 12) (by decide)) (h (8, 12) (by decide)) (col 20) (h (5, 20) (by decide)) (h (15, 20) (by decide)) (h (8, 20) (by decide)) (col 1) (h (1, 7) (by decide)) (h (1, 12) (by decide)) (h (1, 20) (by decide))
