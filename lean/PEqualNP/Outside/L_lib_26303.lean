import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26303_aux

theorem key : ∀ a3 a8 : Fin 3, a3 ≠ a8 → ∀ a9 : Fin 3, a3 ≠ a9 → a8 ≠ a9 →
    ∀ a2 : Fin 3, a2 ≠ a3 → a2 ≠ a8 → ∀ a7 : Fin 3, a2 ≠ a7 → a3 ≠ a7 →
    ∀ a0 : Fin 3, a0 ≠ a8 → a0 ≠ a9 → ∀ a1 : Fin 3, a1 ≠ a8 → a1 ≠ a9 →
    ∀ a4 : Fin 3, a1 ≠ a4 → a4 ≠ a9 → ∀ a5 : Fin 3, a3 ≠ a5 → a4 ≠ a5 →
    ∀ a6 : Fin 3, a0 ≠ a6 → a5 ≠ a6 → a6 ≠ a7 → False := by decide

end PEqualNP.Outside.L_lib_26303_aux

theorem PEqualNP.Outside.L_lib_26303 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 6), (0, 8), (0, 9), (1, 4), (1, 8), (1, 9), (2, 3), (2, 7), (2, 8), (3, 5), (3, 7), (3, 8), (3, 9), (4, 5), (4, 9), (5, 6), (6, 7), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  exact PEqualNP.Outside.L_lib_26303_aux.key (col 3) (col 8) (h (3, 8) (by decide))
    (col 9) (h (3, 9) (by decide)) (h (8, 9) (by decide))
    (col 2) (h (2, 3) (by decide)) (h (2, 8) (by decide))
    (col 7) (h (2, 7) (by decide)) (h (3, 7) (by decide))
    (col 0) (h (0, 8) (by decide)) (h (0, 9) (by decide))
    (col 1) (h (1, 8) (by decide)) (h (1, 9) (by decide))
    (col 4) (h (1, 4) (by decide)) (h (4, 9) (by decide))
    (col 5) (h (3, 5) (by decide)) (h (4, 5) (by decide))
    (col 6) (h (0, 6) (by decide)) (h (5, 6) (by decide)) (h (6, 7) (by decide))
