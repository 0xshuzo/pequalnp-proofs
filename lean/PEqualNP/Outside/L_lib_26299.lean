import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26299_aux

set_option maxRecDepth 100000 in
theorem key : ∀ c0 : Fin 3, ∀ c2 : Fin 3, c0 ≠ c2 →
    ∀ c3 : Fin 3, c0 ≠ c3 → c2 ≠ c3 →
    ∀ c7 : Fin 3, c0 ≠ c7 → c3 ≠ c7 →
    ∀ c8 : Fin 3, c2 ≠ c8 → c3 ≠ c8 →
    ∀ c5 : Fin 3, c3 ≠ c5 → c5 ≠ c7 →
    ∀ c6 : Fin 3, c2 ≠ c6 → c5 ≠ c6 →
    ∀ c1 : Fin 3, c1 ≠ c6 → c1 ≠ c8 →
    ∀ c9 : Fin 3, c1 ≠ c9 → c5 ≠ c9 →
    ∀ c4 : Fin 3, c4 ≠ c5 → c4 ≠ c7 → c4 ≠ c9 → False := by
  decide

end PEqualNP.Outside.L_lib_26299_aux

theorem PEqualNP.Outside.L_lib_26299 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 3), (0, 7), (1, 6), (1, 8), (1, 9), (2, 3), (2, 6), (2, 8), (3, 5), (3, 7), (3, 8), (4, 5), (4, 7), (4, 9), (5, 6), (5, 7), (5, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26299_aux.key (col 0) (col 2) (h (0, 2) (by simp))
    (col 3) (h (0, 3) (by simp)) (h (2, 3) (by simp))
    (col 7) (h (0, 7) (by simp)) (h (3, 7) (by simp))
    (col 8) (h (2, 8) (by simp)) (h (3, 8) (by simp))
    (col 5) (h (3, 5) (by simp)) (h (5, 7) (by simp))
    (col 6) (h (2, 6) (by simp)) (h (5, 6) (by simp))
    (col 1) (h (1, 6) (by simp)) (h (1, 8) (by simp))
    (col 9) (h (1, 9) (by simp)) (h (5, 9) (by simp))
    (col 4) (h (4, 5) (by simp)) (h (4, 7) (by simp)) (h (4, 9) (by simp))
