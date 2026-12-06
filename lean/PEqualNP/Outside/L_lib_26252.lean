import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26252

lemma key : ∀ a0 a3 : Fin 3, a0 ≠ a3 → ∀ a6 : Fin 3, a0 ≠ a6 → ∀ a8 : Fin 3, a0 ≠ a8 →
    ∀ a4 : Fin 3, a3 ≠ a4 → a4 ≠ a6 → ∀ a1 : Fin 3, a1 ≠ a4 → a1 ≠ a8 →
    ∀ a2 : Fin 3, a1 ≠ a2 → a2 ≠ a3 → a2 ≠ a8 →
    ∀ a9 : Fin 3, a1 ≠ a9 → a2 ≠ a9 → a6 ≠ a9 →
    ∀ a7 : Fin 3, a1 ≠ a7 → a7 ≠ a9 → ∀ a5 : Fin 3, a5 ≠ a6 → a5 ≠ a7 → a5 ≠ a9 → False := by
  decide

end PEqualNP.Outside.L_lib_26252

open PEqualNP.Outside.L_lib_26252 in

theorem PEqualNP.Outside.L_lib_26252 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 6), (0, 8), (1, 2), (1, 4), (1, 7), (1, 8), (1, 9), (2, 3), (2, 8), (2, 9), (3, 4), (4, 6), (5, 6), (5, 7), (5, 9), (6, 9), (7, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have h03 := h (0, 3) (by simp)
  have h06 := h (0, 6) (by simp)
  have h08 := h (0, 8) (by simp)
  have h12 := h (1, 2) (by simp)
  have h14 := h (1, 4) (by simp)
  have h17 := h (1, 7) (by simp)
  have h18 := h (1, 8) (by simp)
  have h19 := h (1, 9) (by simp)
  have h23 := h (2, 3) (by simp)
  have h28 := h (2, 8) (by simp)
  have h29 := h (2, 9) (by simp)
  have h34 := h (3, 4) (by simp)
  have h46 := h (4, 6) (by simp)
  have h56 := h (5, 6) (by simp)
  have h57 := h (5, 7) (by simp)
  have h59 := h (5, 9) (by simp)
  have h69 := h (6, 9) (by simp)
  have h79 := h (7, 9) (by simp)
  exact key _ _ h03 _ h06 _ h08 _ h34 h46 _ h14 h18 _ h12 h23 h28 _ h19 h29 h69 _ h17 h79 _ h56 h57 h59
