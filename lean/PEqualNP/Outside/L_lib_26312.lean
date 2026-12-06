import Mathlib.Data.Fin.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26312_aux

theorem core : ∀ a0 a4 : Fin 3, a0 ≠ a4 → ∀ a3 : Fin 3, a3 ≠ a4 →
    ∀ a1 : Fin 3, a1 ≠ a3 → a1 ≠ a4 → ∀ a2 : Fin 3, a2 ≠ a3 → a2 ≠ a4 →
    ∀ a5 : Fin 3, a2 ≠ a5 → a3 ≠ a5 → ∀ a6 : Fin 3, a0 ≠ a6 → a3 ≠ a6 → a5 ≠ a6 →
    ∀ a7 : Fin 3, a0 ≠ a7 → a2 ≠ a7 → ∀ a8 : Fin 3, a1 ≠ a8 → a4 ≠ a8 →
    ∀ a9 : Fin 3, a6 ≠ a9 → a7 ≠ a9 → a8 ≠ a9 → False := by
  decide

end PEqualNP.Outside.L_lib_26312_aux

theorem PEqualNP.Outside.L_lib_26312 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 6), (0, 7), (1, 3), (1, 4), (1, 8), (2, 3), (2, 4), (2, 5), (2, 7), (3, 4), (3, 5), (3, 6), (4, 8), (5, 6), (6, 9), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26312_aux.core (col 0) (col 4) (h (0, 4) (by decide))
    (col 3) (h (3, 4) (by decide))
    (col 1) (h (1, 3) (by decide)) (h (1, 4) (by decide))
    (col 2) (h (2, 3) (by decide)) (h (2, 4) (by decide))
    (col 5) (h (2, 5) (by decide)) (h (3, 5) (by decide))
    (col 6) (h (0, 6) (by decide)) (h (3, 6) (by decide)) (h (5, 6) (by decide))
    (col 7) (h (0, 7) (by decide)) (h (2, 7) (by decide))
    (col 8) (h (1, 8) (by decide)) (h (4, 8) (by decide))
    (col 9) (h (6, 9) (by decide)) (h (7, 9) (by decide)) (h (8, 9) (by decide))
