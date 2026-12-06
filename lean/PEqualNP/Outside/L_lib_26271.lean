import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in

theorem PEqualNP.Outside.L_lib_26271 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 4), (3, 5), (3, 8), (4, 5), (4, 6), (5, 6), (6, 9), (7, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have h04 := h (0,4) (by simp)
  have h07 := h (0,7) (by simp)
  have h08 := h (0,8) (by simp)
  have h15 := h (1,5) (by simp)
  have h17 := h (1,7) (by simp)
  have h18 := h (1,8) (by simp)
  have h26 := h (2,6) (by simp)
  have h27 := h (2,7) (by simp)
  have h29 := h (2,9) (by simp)
  have h34 := h (3,4) (by simp)
  have h35 := h (3,5) (by simp)
  have h38 := h (3,8) (by simp)
  have h45 := h (4,5) (by simp)
  have h46 := h (4,6) (by simp)
  have h56 := h (5,6) (by simp)
  have h69 := h (6,9) (by simp)
  have h79 := h (7,9) (by simp)
  simp only at h04 h07 h08 h15 h17 h18 h26 h27 h29 h34 h35 h38 h45 h46 h56 h69 h79
  clear h
  generalize col 0 = a0 at *
  generalize col 1 = a1 at *
  generalize col 2 = a2 at *
  generalize col 3 = a3 at *
  generalize col 4 = a4 at *
  generalize col 5 = a5 at *
  generalize col 6 = a6 at *
  generalize col 7 = a7 at *
  generalize col 8 = a8 at *
  generalize col 9 = a9 at *
  revert a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  decide +kernel
