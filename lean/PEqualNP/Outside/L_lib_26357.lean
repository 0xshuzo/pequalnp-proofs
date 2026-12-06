import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26357

lemma key : ∀ a0 a1 : Fin 3, a0 ≠ a1 → ∀ a2 : Fin 3, a0 ≠ a2 → ∀ a6 : Fin 3, a0 ≠ a6 → a1 ≠ a6 → a2 ≠ a6 →
    ∀ a3 : Fin 3, a2 ≠ a3 → a3 ≠ a6 → ∀ a7 : Fin 3, a0 ≠ a7 → ∀ a8 : Fin 3, a0 ≠ a8 → a1 ≠ a8 →
    ∀ a4 : Fin 3, a1 ≠ a4 → a4 ≠ a7 → ∀ a5 : Fin 3, a3 ≠ a5 → a5 ≠ a7 → a5 ≠ a8 →
    ∀ a9 : Fin 3, a4 ≠ a9 → a5 ≠ a9 → a6 ≠ a9 → False := by
  decide

end PEqualNP.Outside.L_lib_26357

open PEqualNP.Outside.L_lib_26357 in

theorem PEqualNP.Outside.L_lib_26357 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 2), (0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (1, 8), (2, 3), (2, 6), (3, 5), (3, 6), (4, 7), (4, 9), (5, 7), (5, 8), (5, 9), (6, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have e : ∀ a b : ℕ, (a, b) ∈ [(0, 1), (0, 2), (0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (1, 8), (2, 3), (2, 6), (3, 5), (3, 6), (4, 7), (4, 9), (5, 7), (5, 8), (5, 9), (6, 9)] → col a ≠ col b :=
    fun a b hab => h (a, b) hab
  exact key (col 0) (col 1) (e 0 1 (by simp)) (col 2) (e 0 2 (by simp)) (col 6) (e 0 6 (by simp))
    (e 1 6 (by simp)) (e 2 6 (by simp)) (col 3) (e 2 3 (by simp)) (e 3 6 (by simp))
    (col 7) (e 0 7 (by simp)) (col 8) (e 0 8 (by simp)) (e 1 8 (by simp))
    (col 4) (e 1 4 (by simp)) (e 4 7 (by simp)) (col 5) (e 3 5 (by simp)) (e 5 7 (by simp))
    (e 5 8 (by simp)) (col 9) (e 4 9 (by simp)) (e 5 9 (by simp)) (e 6 9 (by simp))
