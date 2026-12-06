import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26323

lemma key : ∀ c0 c2 : Fin 3, c0 ≠ c2 → ∀ c7 : Fin 3, c0 ≠ c7 → ∀ c8 : Fin 3, c0 ≠ c8 →
    ∀ c1 : Fin 3, c1 ≠ c7 → c1 ≠ c8 → ∀ c9 : Fin 3, c1 ≠ c9 → c8 ≠ c9 →
    ∀ c5 : Fin 3, c1 ≠ c5 → c5 ≠ c9 → ∀ c3 : Fin 3, c2 ≠ c3 → c2 ≠ c5 → c3 ≠ c5 →
    ∀ c6 : Fin 3, c2 ≠ c6 → c3 ≠ c6 → c6 ≠ c7 →
    ∀ c4 : Fin 3, c3 ≠ c4 → c4 ≠ c8 → c4 ≠ c9 → False := by
  decide +kernel

end PEqualNP.Outside.L_lib_26323

open PEqualNP.Outside.L_lib_26323 in

theorem PEqualNP.Outside.L_lib_26323 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 3), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 8), (4, 9), (5, 9), (6, 7), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have h02 := h (0, 2) (by simp)
  have h07 := h (0, 7) (by simp)
  have h08 := h (0, 8) (by simp)
  have h15 := h (1, 5) (by simp)
  have h17 := h (1, 7) (by simp)
  have h18 := h (1, 8) (by simp)
  have h19 := h (1, 9) (by simp)
  have h23 := h (2, 3) (by simp)
  have h25 := h (2, 5) (by simp)
  have h26 := h (2, 6) (by simp)
  have h34 := h (3, 4) (by simp)
  have h35 := h (3, 5) (by simp)
  have h36 := h (3, 6) (by simp)
  have h48 := h (4, 8) (by simp)
  have h49 := h (4, 9) (by simp)
  have h59 := h (5, 9) (by simp)
  have h67 := h (6, 7) (by simp)
  have h89 := h (8, 9) (by simp)
  exact key _ _ h02 _ h07 _ h08 _ h17 h18 _ h19 h89 _ h15 h59 _ h23 h25 h35 _ h26 h36 h67 _ h34 h48 h49
