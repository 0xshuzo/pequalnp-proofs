import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26341

theorem fin3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

end PEqualNP.Outside.L_lib_26341

theorem PEqualNP.Outside.L_lib_26341 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 2), (0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 5), (2, 9), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 8), (5, 6), (5, 7)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have h0_1 : col 0 ≠ col 1 := h (0, 1) (by simp)
  have h0_2 : col 0 ≠ col 2 := h (0, 2) (by simp)
  have h0_6 : col 0 ≠ col 6 := h (0, 6) (by simp)
  have h0_8 : col 0 ≠ col 8 := h (0, 8) (by simp)
  have h0_9 : col 0 ≠ col 9 := h (0, 9) (by simp)
  have h1_7 : col 1 ≠ col 7 := h (1, 7) (by simp)
  have h1_9 : col 1 ≠ col 9 := h (1, 9) (by simp)
  have h2_5 : col 2 ≠ col 5 := h (2, 5) (by simp)
  have h2_9 : col 2 ≠ col 9 := h (2, 9) (by simp)
  have h3_4 : col 3 ≠ col 4 := h (3, 4) (by simp)
  have h3_5 : col 3 ≠ col 5 := h (3, 5) (by simp)
  have h3_6 : col 3 ≠ col 6 := h (3, 6) (by simp)
  have h3_7 : col 3 ≠ col 7 := h (3, 7) (by simp)
  have h3_8 : col 3 ≠ col 8 := h (3, 8) (by simp)
  have h4_5 : col 4 ≠ col 5 := h (4, 5) (by simp)
  have h4_8 : col 4 ≠ col 8 := h (4, 8) (by simp)
  have h5_6 : col 5 ≠ col 6 := h (5, 6) (by simp)
  have h5_7 : col 5 ≠ col 7 := h (5, 7) (by simp)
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
  all_goals rcases PEqualNP.Outside.L_lib_26341.fin3 a0 with rfl | rfl | rfl
  all_goals try contradiction
  all_goals rcases PEqualNP.Outside.L_lib_26341.fin3 a1 with rfl | rfl | rfl
  all_goals try contradiction
  all_goals rcases PEqualNP.Outside.L_lib_26341.fin3 a9 with rfl | rfl | rfl
  all_goals try contradiction
  all_goals rcases PEqualNP.Outside.L_lib_26341.fin3 a2 with rfl | rfl | rfl
  all_goals try contradiction
  all_goals rcases PEqualNP.Outside.L_lib_26341.fin3 a5 with rfl | rfl | rfl
  all_goals try contradiction
  all_goals rcases PEqualNP.Outside.L_lib_26341.fin3 a7 with rfl | rfl | rfl
  all_goals try contradiction
  all_goals rcases PEqualNP.Outside.L_lib_26341.fin3 a3 with rfl | rfl | rfl
  all_goals try contradiction
  all_goals rcases PEqualNP.Outside.L_lib_26341.fin3 a4 with rfl | rfl | rfl
  all_goals try contradiction
  all_goals rcases PEqualNP.Outside.L_lib_26341.fin3 a8 with rfl | rfl | rfl
  all_goals try contradiction
  all_goals rcases PEqualNP.Outside.L_lib_26341.fin3 a6 with rfl | rfl | rfl
  all_goals try contradiction
