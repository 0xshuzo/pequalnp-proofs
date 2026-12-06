import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26306_aux

theorem key : ∀ a0 a1 : Fin 3, a0 ≠ a1 → ∀ a6 : Fin 3, a0 ≠ a6 → a1 ≠ a6 →
    ∀ a8 : Fin 3, a0 ≠ a8 → a1 ≠ a8 → ∀ a7 : Fin 3, a6 ≠ a7 →
    ∀ a3 : Fin 3, a3 ≠ a7 → a3 ≠ a8 → ∀ a2 : Fin 3, a2 ≠ a3 → a2 ≠ a8 →
    ∀ a9 : Fin 3, a2 ≠ a9 → ∀ a4 : Fin 3, a4 ≠ a7 → a4 ≠ a9 →
    ∀ a5 : Fin 3, a4 ≠ a5 → a5 ≠ a7 → a5 ≠ a9 → False := by
  decide

end PEqualNP.Outside.L_lib_26306_aux

theorem PEqualNP.Outside.L_lib_26306 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 6), (0, 8), (1, 6), (1, 8), (2, 3), (2, 8), (2, 9), (3, 7), (3, 8), (4, 5), (4, 7), (4, 9), (5, 7), (5, 9), (6, 7)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26306_aux.key (col 0) (col 1) (h (0, 1) (by decide))
    (col 6) (h (0, 6) (by decide)) (h (1, 6) (by decide))
    (col 8) (h (0, 8) (by decide)) (h (1, 8) (by decide))
    (col 7) (h (6, 7) (by decide))
    (col 3) (h (3, 7) (by decide)) (h (3, 8) (by decide))
    (col 2) (h (2, 3) (by decide)) (h (2, 8) (by decide))
    (col 9) (h (2, 9) (by decide))
    (col 4) (h (4, 7) (by decide)) (h (4, 9) (by decide))
    (col 5) (h (4, 5) (by decide)) (h (5, 7) (by decide)) (h (5, 9) (by decide))
