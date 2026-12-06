import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26298_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem key : ∀ a0 a4 : Fin 3, a0 ≠ a4 → ∀ a5 : Fin 3, a0 ≠ a5 → a4 ≠ a5 →
    ∀ a6 : Fin 3, a0 ≠ a6 → a4 ≠ a6 → ∀ a7 : Fin 3, a0 ≠ a7 → a5 ≠ a7 →
    ∀ a9 : Fin 3, a6 ≠ a9 → a7 ≠ a9 → ∀ a1 : Fin 3, a1 ≠ a6 → a1 ≠ a7 →
    ∀ a2 : Fin 3, a2 ≠ a4 → a2 ≠ a9 → ∀ a3 : Fin 3, a3 ≠ a5 → a3 ≠ a9 →
    ∀ a8 : Fin 3, a1 ≠ a8 → a2 ≠ a8 → a3 ≠ a8 → False := by
  decide

end PEqualNP.Outside.L_lib_26298_aux

theorem PEqualNP.Outside.L_lib_26298 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (2, 4), (2, 8), (2, 9), (3, 5), (3, 8), (3, 9), (4, 5), (4, 6), (5, 7), (6, 9), (7, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26298_aux.key (col 0) (col 4) (h (0, 4) (by simp))
    (col 5) (h (0, 5) (by simp)) (h (4, 5) (by simp))
    (col 6) (h (0, 6) (by simp)) (h (4, 6) (by simp))
    (col 7) (h (0, 7) (by simp)) (h (5, 7) (by simp))
    (col 9) (h (6, 9) (by simp)) (h (7, 9) (by simp))
    (col 1) (h (1, 6) (by simp)) (h (1, 7) (by simp))
    (col 2) (fun e => h (2, 4) (by simp) e) (h (2, 9) (by simp))
    (col 3) (h (3, 5) (by simp)) (h (3, 9) (by simp))
    (col 8) (h (1, 8) (by simp)) (h (2, 8) (by simp)) (h (3, 8) (by simp))
