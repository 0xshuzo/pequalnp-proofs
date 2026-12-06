import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26305_aux

set_option maxRecDepth 100000 in
theorem key : ∀ a0 a1 : Fin 3, a0 ≠ a1 → ∀ a7 : Fin 3, a0 ≠ a7 → a1 ≠ a7 →
    ∀ a8 : Fin 3, a0 ≠ a8 → a1 ≠ a8 → ∀ a2 : Fin 3, a1 ≠ a2 → a2 ≠ a8 →
    ∀ a5 : Fin 3, a1 ≠ a5 → a5 ≠ a7 → ∀ a4 : Fin 3, a2 ≠ a4 → a4 ≠ a7 →
    ∀ a6 : Fin 3, a4 ≠ a6 → a6 ≠ a7 → ∀ a3 : Fin 3, a3 ≠ a5 → a3 ≠ a8 →
    ∀ a9 : Fin 3, a3 ≠ a9 → a6 ≠ a9 → a8 ≠ a9 → False := by
  decide

end PEqualNP.Outside.L_lib_26305_aux

theorem PEqualNP.Outside.L_lib_26305 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 7), (0, 8), (1, 2), (1, 5), (1, 7), (1, 8), (2, 4), (2, 8), (3, 5), (3, 8), (3, 9), (4, 6), (4, 7), (5, 7), (6, 7), (6, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26305_aux.key (col 0) (col 1) (h (0, 1) (by simp))
    (col 7) (h (0, 7) (by simp)) (h (1, 7) (by simp))
    (col 8) (h (0, 8) (by simp)) (h (1, 8) (by simp))
    (col 2) (h (1, 2) (by simp)) (h (2, 8) (by simp))
    (col 5) (h (1, 5) (by simp)) (h (5, 7) (by simp))
    (col 4) (h (2, 4) (by simp)) (h (4, 7) (by simp))
    (col 6) (h (4, 6) (by simp)) (h (6, 7) (by simp))
    (col 3) (h (3, 5) (by simp)) (h (3, 8) (by simp))
    (col 9) (h (3, 9) (by simp)) (h (6, 9) (by simp)) (h (8, 9) (by simp))
