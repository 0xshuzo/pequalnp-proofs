import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26371

theorem key : ∀ c0 c4 : Fin 3, c0 ≠ c4 → ∀ c7 : Fin 3, c0 ≠ c7 → ∀ c9 : Fin 3, c0 ≠ c9 → c7 ≠ c9 →
    ∀ c1 : Fin 3, c1 ≠ c4 → c1 ≠ c9 → ∀ c8 : Fin 3, c1 ≠ c8 → c4 ≠ c8 →
    ∀ c3 : Fin 3, c3 ≠ c4 → c3 ≠ c8 → ∀ c5 : Fin 3, c3 ≠ c5 → c5 ≠ c8 →
    ∀ c6 : Fin 3, c3 ≠ c6 → c6 ≠ c7 → c6 ≠ c9 →
    ∀ c2 : Fin 3, c2 ≠ c5 → c2 ≠ c6 → c2 ≠ c7 → False := by
  decide

end PEqualNP.Outside.L_lib_26371

theorem PEqualNP.Outside.L_lib_26371 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 7), (0, 9), (1, 4), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 8), (4, 8), (5, 8), (6, 7), (6, 9), (7, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  rintro ⟨col, h⟩
  subst hE
  have h04 := h (0, 4) (by simp)
  have h07 := h (0, 7) (by simp)
  have h09 := h (0, 9) (by simp)
  have h14 := h (1, 4) (by simp)
  have h18 := h (1, 8) (by simp)
  have h19 := h (1, 9) (by simp)
  have h25 := h (2, 5) (by simp)
  have h26 := h (2, 6) (by simp)
  have h27 := h (2, 7) (by simp)
  have h34 := h (3, 4) (by simp)
  have h35 := h (3, 5) (by simp)
  have h36 := h (3, 6) (by simp)
  have h38 := h (3, 8) (by simp)
  have h48 := h (4, 8) (by simp)
  have h58 := h (5, 8) (by simp)
  have h67 := h (6, 7) (by simp)
  have h69 := h (6, 9) (by simp)
  have h79 := h (7, 9) (by simp)
  exact PEqualNP.Outside.L_lib_26371.key _ _ h04 _ h07 _ h09 h79 _ h14 h19 _ h18 h48 _ h34 h38 _ h35 h58 _ h36 h67 h69 _ h25 h26 h27
