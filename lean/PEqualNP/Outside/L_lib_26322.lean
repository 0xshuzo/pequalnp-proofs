import Mathlib.Data.Fintype.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26322_aux

theorem aux : ∀ c2 c0 : Fin 3, c0 ≠ c2 → ∀ c1 : Fin 3, c1 ≠ c2 →
    ∀ c3 : Fin 3, c1 ≠ c3 → c2 ≠ c3 → ∀ c5 : Fin 3, c1 ≠ c5 → c2 ≠ c5 →
    ∀ c6 : Fin 3, c2 ≠ c6 → c3 ≠ c6 → ∀ c8 : Fin 3, c0 ≠ c8 → c1 ≠ c8 →
    ∀ c7 : Fin 3, c0 ≠ c7 → c5 ≠ c7 → ∀ c9 : Fin 3, c5 ≠ c9 → c6 ≠ c9 → c8 ≠ c9 →
    ∀ c4 : Fin 3, c4 ≠ c6 → c4 ≠ c7 → c4 ≠ c8 → False := by decide

end PEqualNP.Outside.L_lib_26322_aux

theorem PEqualNP.Outside.L_lib_26322 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 7), (0, 8), (1, 2), (1, 3), (1, 5), (1, 8), (2, 3), (2, 5), (2, 6), (3, 6), (4, 6), (4, 7), (4, 8), (5, 7), (5, 9), (6, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26322_aux.aux (col 2) (col 0) (h (0, 2) (by decide))
    (col 1) (h (1, 2) (by decide)) (col 3) (h (1, 3) (by decide)) (h (2, 3) (by decide))
    (col 5) (h (1, 5) (by decide)) (h (2, 5) (by decide))
    (col 6) (h (2, 6) (by decide)) (h (3, 6) (by decide))
    (col 8) (h (0, 8) (by decide)) (h (1, 8) (by decide))
    (col 7) (h (0, 7) (by decide)) (h (5, 7) (by decide))
    (col 9) (h (5, 9) (by decide)) (h (6, 9) (by decide)) (h (8, 9) (by decide))
    (col 4) (h (4, 6) (by decide)) (h (4, 7) (by decide)) (h (4, 8) (by decide))
