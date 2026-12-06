import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26302_aux

theorem key : ∀ x3 x8 : Fin 3, x3 ≠ x8 →
    ∀ x9 : Fin 3, x3 ≠ x9 →
    ∀ x0 : Fin 3, x0 ≠ x8 → x0 ≠ x9 →
    ∀ x1 : Fin 3, x1 ≠ x8 → x1 ≠ x9 →
    ∀ x7 : Fin 3, x3 ≠ x7 → x7 ≠ x9 →
    ∀ x2 : Fin 3, x2 ≠ x3 → x2 ≠ x7 → x2 ≠ x8 →
    ∀ x6 : Fin 3, x0 ≠ x6 → x6 ≠ x7 →
    ∀ x5 : Fin 3, x3 ≠ x5 → x5 ≠ x6 →
    ∀ x4 : Fin 3, x1 ≠ x4 → x4 ≠ x5 → x4 ≠ x9 → False := by
  decide

end PEqualNP.Outside.L_lib_26302_aux

theorem PEqualNP.Outside.L_lib_26302 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 6), (0, 8), (0, 9), (1, 4), (1, 8), (1, 9), (2, 3), (2, 7), (2, 8), (3, 5), (3, 7), (3, 8), (3, 9), (4, 5), (4, 9), (5, 6), (6, 7), (7, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  have e : ∀ a b : ℕ, (a, b) ∈ [(0, 6), (0, 8), (0, 9), (1, 4), (1, 8), (1, 9), (2, 3), (2, 7), (2, 8), (3, 5), (3, 7), (3, 8), (3, 9), (4, 5), (4, 9), (5, 6), (6, 7), (7, 9)] → col a ≠ col b :=
    fun a b hm => h (a, b) hm
  exact PEqualNP.Outside.L_lib_26302_aux.key (col 3) (col 8) (e 3 8 (by simp))
    (col 9) (e 3 9 (by simp))
    (col 0) (e 0 8 (by simp)) (e 0 9 (by simp))
    (col 1) (e 1 8 (by simp)) (e 1 9 (by simp))
    (col 7) (e 3 7 (by simp)) (e 7 9 (by simp))
    (col 2) (e 2 3 (by simp)) (e 2 7 (by simp)) (e 2 8 (by simp))
    (col 6) (e 0 6 (by simp)) (e 6 7 (by simp))
    (col 5) (e 3 5 (by simp)) (e 5 6 (by simp))
    (col 4) (e 1 4 (by simp)) (e 4 5 (by simp)) (e 4 9 (by simp))
