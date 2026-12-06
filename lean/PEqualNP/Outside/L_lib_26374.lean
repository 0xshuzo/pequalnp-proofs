import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26374

lemma key : ∀ a0 a1 : Fin 3, a0 ≠ a1 → ∀ a5 : Fin 3, a0 ≠ a5 → ∀ a8 : Fin 3, a0 ≠ a8 →
    ∀ a6 : Fin 3, a1 ≠ a6 → a6 ≠ a8 → ∀ a7 : Fin 3, a1 ≠ a7 → a5 ≠ a7 →
    ∀ a4 : Fin 3, a4 ≠ a5 → a4 ≠ a6 → ∀ a2 : Fin 3, a2 ≠ a4 → a2 ≠ a5 → a2 ≠ a8 →
    ∀ a3 : Fin 3, a3 ≠ a4 → a3 ≠ a6 → a3 ≠ a7 →
    ∀ a9 : Fin 3, a4 ≠ a9 → a5 ≠ a9 → a6 ≠ a9 → False := by
  decide

end PEqualNP.Outside.L_lib_26374

open PEqualNP.Outside.L_lib_26374 in

theorem PEqualNP.Outside.L_lib_26374 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 5), (0, 8), (1, 6), (1, 7), (2, 4), (2, 5), (2, 8), (3, 4), (3, 6), (3, 7), (4, 5), (4, 6), (4, 9), (5, 7), (5, 9), (6, 8), (6, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have h01 := h (0,1) (by simp)
  have h05 := h (0,5) (by simp)
  have h08 := h (0,8) (by simp)
  have h16 := h (1,6) (by simp)
  have h17 := h (1,7) (by simp)
  have h24 := h (2,4) (by simp)
  have h25 := h (2,5) (by simp)
  have h28 := h (2,8) (by simp)
  have h34 := h (3,4) (by simp)
  have h36 := h (3,6) (by simp)
  have h37 := h (3,7) (by simp)
  have h45 := h (4,5) (by simp)
  have h46 := h (4,6) (by simp)
  have h49 := h (4,9) (by simp)
  have h57 := h (5,7) (by simp)
  have h59 := h (5,9) (by simp)
  have h68 := h (6,8) (by simp)
  have h69 := h (6,9) (by simp)
  exact key _ _ h01 _ h05 _ h08 _ h16 h68 _ h17 h57 _ h45 h46 _ h24 h25 h28 _ h34 h36 h37 _ h49 h59 h69
