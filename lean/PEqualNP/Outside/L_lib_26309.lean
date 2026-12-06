import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26309_aux

theorem key : ∀ a5 a6 : Fin 3, a5 ≠ a6 → ∀ a7 : Fin 3, a5 ≠ a7 → a6 ≠ a7 →
    ∀ a1 : Fin 3, a1 ≠ a5 → a1 ≠ a6 → ∀ a2 : Fin 3, a2 ≠ a5 → a2 ≠ a7 →
    ∀ a3 : Fin 3, a3 ≠ a6 → a3 ≠ a7 → ∀ a0 : Fin 3, a0 ≠ a1 → a0 ≠ a2 →
    ∀ a4 : Fin 3, a3 ≠ a4 → ∀ a8 : Fin 3, a0 ≠ a8 → a4 ≠ a8 →
    ∀ a9 : Fin 3, a0 ≠ a9 → a4 ≠ a9 → a8 ≠ a9 → False := by
  decide

end PEqualNP.Outside.L_lib_26309_aux

theorem PEqualNP.Outside.L_lib_26309 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 8), (0, 9), (1, 5), (1, 6), (2, 5), (2, 7), (3, 4), (3, 6), (3, 7), (4, 8), (4, 9), (5, 6), (5, 7), (6, 7), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have g : ∀ a b : ℕ, (a, b) ∈ [(0, 1), (0, 2), (0, 8), (0, 9), (1, 5), (1, 6), (2, 5), (2, 7), (3, 4), (3, 6), (3, 7), (4, 8), (4, 9), (5, 6), (5, 7), (6, 7), (8, 9)] → col a ≠ col b :=
    fun a b hm => h (a, b) hm
  exact PEqualNP.Outside.L_lib_26309_aux.key (col 5) (col 6) (g 5 6 (by simp))
    (col 7) (g 5 7 (by simp)) (g 6 7 (by simp))
    (col 1) (g 1 5 (by simp)) (g 1 6 (by simp))
    (col 2) (g 2 5 (by simp)) (g 2 7 (by simp))
    (col 3) (g 3 6 (by simp)) (g 3 7 (by simp))
    (col 0) (g 0 1 (by simp)) (g 0 2 (by simp))
    (col 4) (g 3 4 (by simp))
    (col 8) (g 0 8 (by simp)) (g 4 8 (by simp))
    (col 9) (g 0 9 (by simp)) (g 4 9 (by simp)) (g 8 9 (by simp))
