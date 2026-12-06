import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26318_aux

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem key : ∀ c0 c9 : Fin 3, c0 ≠ c9 →
    ∀ c1 : Fin 3, c0 ≠ c1 → c1 ≠ c9 →
    ∀ c2 : Fin 3, c0 ≠ c2 → c2 ≠ c9 →
    ∀ c8 : Fin 3, c1 ≠ c8 → c8 ≠ c9 →
    ∀ c4 : Fin 3, c1 ≠ c4 → c4 ≠ c8 →
    ∀ c3 : Fin 3, c2 ≠ c3 → c3 ≠ c9 →
    ∀ c5 : Fin 3, c1 ≠ c5 → c3 ≠ c5 →
    ∀ c6 : Fin 3, c2 ≠ c6 → c4 ≠ c6 →
    ∀ c7 : Fin 3, c2 ≠ c7 → c5 ≠ c7 → c6 ≠ c7 → False := by
  decide

end PEqualNP.Outside.L_lib_26318_aux

theorem PEqualNP.Outside.L_lib_26318 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 9), (1, 4), (1, 5), (1, 8), (1, 9), (2, 3), (2, 6), (2, 7), (2, 9), (3, 5), (3, 9), (4, 6), (4, 8), (5, 7), (6, 7), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26318_aux.key (col 0) (col 9) (h (0, 9) (by simp))
    (col 1) (h (0, 1) (by simp)) (h (1, 9) (by simp))
    (col 2) (h (0, 2) (by simp)) (h (2, 9) (by simp))
    (col 8) (h (1, 8) (by simp)) (h (8, 9) (by simp))
    (col 4) (h (1, 4) (by simp)) (h (4, 8) (by simp))
    (col 3) (h (2, 3) (by simp)) (h (3, 9) (by simp))
    (col 5) (h (1, 5) (by simp)) (h (3, 5) (by simp))
    (col 6) (h (2, 6) (by simp)) (h (4, 6) (by simp))
    (col 7) (h (2, 7) (by simp)) (h (5, 7) (by simp)) (h (6, 7) (by simp))
