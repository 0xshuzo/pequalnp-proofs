import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26301_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem key : ∀ a0 a4 : Fin 3, a0 ≠ a4 →
    ∀ a6 : Fin 3, a0 ≠ a6 → a4 ≠ a6 →
    ∀ a5 : Fin 3, a4 ≠ a5 →
    ∀ a9 : Fin 3, a6 ≠ a9 →
    ∀ a2 : Fin 3, a2 ≠ a5 → a2 ≠ a6 → a2 ≠ a9 →
    ∀ a8 : Fin 3, a0 ≠ a8 → a2 ≠ a8 →
    ∀ a1 : Fin 3, a1 ≠ a4 → a1 ≠ a8 → a1 ≠ a9 →
    ∀ a7 : Fin 3, a1 ≠ a7 → a5 ≠ a7 → a7 ≠ a9 →
    ∀ a3 : Fin 3, a3 ≠ a5 → a3 ≠ a7 → a3 ≠ a8 → False := by
  decide

end PEqualNP.Outside.L_lib_26301_aux

theorem PEqualNP.Outside.L_lib_26301 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 6), (0, 8), (1, 4), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 8), (2, 9), (3, 5), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (6, 9), (7, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26301_aux.key (col 0) (col 4) (h (0, 4) (by simp))
    (col 6) (h (0, 6) (by simp)) (h (4, 6) (by simp))
    (col 5) (h (4, 5) (by simp))
    (col 9) (h (6, 9) (by simp))
    (col 2) (h (2, 5) (by simp)) (h (2, 6) (by simp)) (h (2, 9) (by simp))
    (col 8) (h (0, 8) (by simp)) (h (2, 8) (by simp))
    (col 1) (h (1, 4) (by simp)) (h (1, 8) (by simp)) (h (1, 9) (by simp))
    (col 7) (h (1, 7) (by simp)) (h (5, 7) (by simp)) (h (7, 9) (by simp))
    (col 3) (h (3, 5) (by simp)) (h (3, 7) (by simp)) (h (3, 8) (by simp))
