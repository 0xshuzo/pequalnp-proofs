import Mathlib.Data.Fintype.Basic

namespace PEqualNP.Outside.L_lib_26304_aux

theorem key : ∀ x0 x1 : Fin 3, x0 ≠ x1 →
    ∀ x7 : Fin 3, x0 ≠ x7 → x1 ≠ x7 →
    ∀ x8 : Fin 3, x0 ≠ x8 → x1 ≠ x8 →
    ∀ x2 : Fin 3, x1 ≠ x2 → x2 ≠ x8 →
    ∀ x5 : Fin 3, x1 ≠ x5 → x5 ≠ x7 →
    ∀ x3 : Fin 3, x3 ≠ x5 → x3 ≠ x8 →
    ∀ x4 : Fin 3, x2 ≠ x4 → x4 ≠ x7 →
    ∀ x9 : Fin 3, x3 ≠ x9 → x7 ≠ x9 →
    ∀ x6 : Fin 3, x4 ≠ x6 → x6 ≠ x7 → x6 ≠ x9 → False := by
  decide

end PEqualNP.Outside.L_lib_26304_aux

theorem PEqualNP.Outside.L_lib_26304 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 7), (0, 8), (1, 2), (1, 5), (1, 7), (1, 8), (2, 4), (2, 8), (3, 5), (3, 8), (3, 9), (4, 6), (4, 7), (5, 7), (6, 7), (6, 9), (7, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have H : ∀ a b : ℕ, (a, b) ∈ [(0, 1), (0, 7), (0, 8), (1, 2), (1, 5), (1, 7), (1, 8), (2, 4), (2, 8), (3, 5), (3, 8), (3, 9), (4, 6), (4, 7), (5, 7), (6, 7), (6, 9), (7, 9)] → col a ≠ col b :=
    fun a b m => h (a, b) m
  exact PEqualNP.Outside.L_lib_26304_aux.key _ _ (H 0 1 (by simp))
    _ (H 0 7 (by simp)) (H 1 7 (by simp))
    _ (H 0 8 (by simp)) (H 1 8 (by simp))
    _ (H 1 2 (by simp)) (H 2 8 (by simp))
    _ (H 1 5 (by simp)) (H 5 7 (by simp))
    _ (H 3 5 (by simp)) (H 3 8 (by simp))
    _ (H 2 4 (by simp)) (H 4 7 (by simp))
    _ (H 3 9 (by simp)) (H 7 9 (by simp))
    _ (H 4 6 (by simp)) (H 6 7 (by simp)) (H 6 9 (by simp))
