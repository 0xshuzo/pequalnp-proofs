import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26308_aux

theorem key : ∀ a0 a1 : Fin 3, a0 ≠ a1 → ∀ a6 : Fin 3, a0 ≠ a6 → a1 ≠ a6 →
    ∀ a8 : Fin 3, a0 ≠ a8 → ∀ a2 : Fin 3, a1 ≠ a2 → ∀ a3 : Fin 3, a1 ≠ a3 → a2 ≠ a3 →
    ∀ a7 : Fin 3, a1 ≠ a7 → a2 ≠ a7 → ∀ a4 : Fin 3, a1 ≠ a4 → a4 ≠ a7 → a4 ≠ a8 →
    ∀ a9 : Fin 3, a3 ≠ a9 → a4 ≠ a9 → a8 ≠ a9 →
    ∀ a5 : Fin 3, a2 ≠ a5 → a5 ≠ a6 → a5 ≠ a9 → False := by
  decide

end PEqualNP.Outside.L_lib_26308_aux

theorem PEqualNP.Outside.L_lib_26308 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 6), (0, 8), (1, 2), (1, 3), (1, 4), (1, 6), (1, 7), (2, 3), (2, 5), (2, 7), (3, 9), (4, 7), (4, 8), (4, 9), (5, 6), (5, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  exact PEqualNP.Outside.L_lib_26308_aux.key (col 0) (col 1) (h (0, 1) (by simp))
    (col 6) (h (0, 6) (by simp)) (h (1, 6) (by simp))
    (col 8) (h (0, 8) (by simp))
    (col 2) (h (1, 2) (by simp))
    (col 3) (h (1, 3) (by simp)) (h (2, 3) (by simp))
    (col 7) (h (1, 7) (by simp)) (h (2, 7) (by simp))
    (col 4) (h (1, 4) (by simp)) (h (4, 7) (by simp)) (h (4, 8) (by simp))
    (col 9) (h (3, 9) (by simp)) (h (4, 9) (by simp)) (h (8, 9) (by simp))
    (col 5) (h (2, 5) (by simp)) (h (5, 6) (by simp)) (h (5, 9) (by simp))
