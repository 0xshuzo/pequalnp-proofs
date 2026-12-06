import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26349

lemma key : ∀ a3 a4 : Fin 3, a3 ≠ a4 → ∀ a1 : Fin 3, a1 ≠ a3 → a1 ≠ a4 →
    ∀ a6 : Fin 3, a1 ≠ a6 → ∀ a7 : Fin 3, a1 ≠ a7 → a4 ≠ a7 →
    ∀ a0 : Fin 3, a0 ≠ a6 → a0 ≠ a7 → ∀ a8 : Fin 3, a0 ≠ a8 → a3 ≠ a8 → a4 ≠ a8 →
    ∀ a2 : Fin 3, a2 ≠ a3 → a2 ≠ a8 → ∀ a5 : Fin 3, a2 ≠ a5 → a5 ≠ a6 →
    ∀ a9 : Fin 3, a3 ≠ a9 → a4 ≠ a9 → a5 ≠ a9 → False := by
  decide

end PEqualNP.Outside.L_lib_26349

theorem PEqualNP.Outside.L_lib_26349 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 6), (1, 7), (2, 3), (2, 5), (2, 8), (3, 4), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 6), (5, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, h⟩
  subst hE
  have h06 := h (0,6) (by simp)
  have h07 := h (0,7) (by simp)
  have h08 := h (0,8) (by simp)
  have h13 := h (1,3) (by simp)
  have h14 := h (1,4) (by simp)
  have h16 := h (1,6) (by simp)
  have h17 := h (1,7) (by simp)
  have h23 := h (2,3) (by simp)
  have h25 := h (2,5) (by simp)
  have h28 := h (2,8) (by simp)
  have h34 := h (3,4) (by simp)
  have h38 := h (3,8) (by simp)
  have h39 := h (3,9) (by simp)
  have h47 := h (4,7) (by simp)
  have h48 := h (4,8) (by simp)
  have h49 := h (4,9) (by simp)
  have h56 := h (5,6) (by simp)
  have h59 := h (5,9) (by simp)
  exact PEqualNP.Outside.L_lib_26349.key _ _ h34 _ h13 h14 _ h16 _ h17 h47 _ h06 h07 _ h08 h38 h48
    _ h23 h28 _ h25 h56 _ h39 h49 h59
