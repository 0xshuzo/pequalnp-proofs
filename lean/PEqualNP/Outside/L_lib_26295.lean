import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26295_aux

theorem aux : ∀ c0 : Fin 3, ∀ c2 : Fin 3, c0 ≠ c2 → ∀ c4 : Fin 3, c0 ≠ c4 → c2 ≠ c4 →
    ∀ c3 : Fin 3, c2 ≠ c3 → c3 ≠ c4 → ∀ c7 : Fin 3, c0 ≠ c7 → c4 ≠ c7 →
    ∀ c9 : Fin 3, c4 ≠ c9 → c7 ≠ c9 → ∀ c8 : Fin 3, c2 ≠ c8 → c3 ≠ c8 →
    ∀ c1 : Fin 3, c0 ≠ c1 → c1 ≠ c8 → ∀ c5 : Fin 3, c1 ≠ c5 → c3 ≠ c5 →
    ∀ c6 : Fin 3, c2 ≠ c6 → c5 ≠ c6 → c6 ≠ c9 → False := by
  decide

end PEqualNP.Outside.L_lib_26295_aux

theorem PEqualNP.Outside.L_lib_26295 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 4), (0, 7), (1, 5), (1, 8), (2, 3), (2, 4), (2, 6), (2, 8), (3, 4), (3, 5), (3, 8), (4, 7), (4, 9), (5, 6), (6, 9), (7, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26295_aux.aux (col 0) (col 2) (h (0, 2) (by simp))
    (col 4) (h (0, 4) (by simp)) (h (2, 4) (by simp))
    (col 3) (h (2, 3) (by simp)) (h (3, 4) (by simp))
    (col 7) (h (0, 7) (by simp)) (h (4, 7) (by simp))
    (col 9) (h (4, 9) (by simp)) (h (7, 9) (by simp))
    (col 8) (h (2, 8) (by simp)) (h (3, 8) (by simp))
    (col 1) (h (0, 1) (by simp)) (h (1, 8) (by simp))
    (col 5) (h (1, 5) (by simp)) (h (3, 5) (by simp))
    (col 6) (h (2, 6) (by simp)) (h (5, 6) (by simp)) (h (6, 9) (by simp))
