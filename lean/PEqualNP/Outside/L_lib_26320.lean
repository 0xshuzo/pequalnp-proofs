import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26320_aux

theorem key : ∀ a0 a5 : Fin 3, a0 ≠ a5 →
    ∀ a3 : Fin 3, a0 ≠ a3 → a3 ≠ a5 →
    ∀ a6 : Fin 3, a0 ≠ a6 → a5 ≠ a6 →
    ∀ a9 : Fin 3, a0 ≠ a9 → a5 ≠ a9 →
    ∀ a7 : Fin 3, a5 ≠ a7 → a7 ≠ a9 →
    ∀ a1 : Fin 3, a1 ≠ a5 →
    ∀ a2 : Fin 3, a1 ≠ a2 → a2 ≠ a3 →
    ∀ a4 : Fin 3, a2 ≠ a4 → a4 ≠ a6 → a4 ≠ a7 →
    ∀ a8 : Fin 3, a0 ≠ a8 → a1 ≠ a8 → a4 ≠ a8 → False := by
  decide

end PEqualNP.Outside.L_lib_26320_aux

theorem PEqualNP.Outside.L_lib_26320 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 5), (0, 6), (0, 8), (0, 9), (1, 2), (1, 5), (1, 8), (2, 3), (2, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 9), (7, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  exact PEqualNP.Outside.L_lib_26320_aux.key (col 0) (col 5) (h (0, 5) (by simp))
    (col 3) (h (0, 3) (by simp)) (h (3, 5) (by simp))
    (col 6) (h (0, 6) (by simp)) (h (5, 6) (by simp))
    (col 9) (h (0, 9) (by simp)) (h (5, 9) (by simp))
    (col 7) (h (5, 7) (by simp)) (h (7, 9) (by simp))
    (col 1) (h (1, 5) (by simp))
    (col 2) (h (1, 2) (by simp)) (h (2, 3) (by simp))
    (col 4) (h (2, 4) (by simp)) (h (4, 6) (by simp)) (h (4, 7) (by simp))
    (col 8) (h (0, 8) (by simp)) (h (1, 8) (by simp)) (h (4, 8) (by simp))
