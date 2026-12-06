import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27135_aux

theorem fin3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

theorem perm3 (x y : Fin 3) (h : x ≠ y) :
    ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ σ x = 0 ∧ σ y = 1 := by
  fin_cases x <;> fin_cases y <;> simp at h
  · exact ⟨![0, 1, 2], by decide, rfl, rfl⟩
  · exact ⟨![0, 2, 1], by decide, rfl, rfl⟩
  · exact ⟨![1, 0, 2], by decide, rfl, rfl⟩
  · exact ⟨![2, 0, 1], by decide, rfl, rfl⟩
  · exact ⟨![1, 2, 0], by decide, rfl, rfl⟩
  · exact ⟨![2, 1, 0], by decide, rfl, rfl⟩

end PEqualNP.Outside.L_lib_27135_aux

open PEqualNP.Outside.L_lib_27135_aux in
theorem PEqualNP.Outside.L_lib_27135 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 6), (0, 15), (1, 7), (1, 13), (1, 15), (2, 8), (2, 13), (2, 15), (3, 5), (3, 15), (4, 7), (4, 9), (4, 15), (5, 12), (5, 15), (6, 9), (6, 15), (7, 15), (8, 10), (8, 15), (9, 15), (10, 14), (10, 15), (11, 12), (11, 14), (11, 15), (12, 15), (13, 15), (14, 15)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have e0_3 : col 0 ≠ col 3 := h (0, 3) (by simp)
  have e0_6 : col 0 ≠ col 6 := h (0, 6) (by simp)
  have e0_15 : col 0 ≠ col 15 := h (0, 15) (by simp)
  have e1_7 : col 1 ≠ col 7 := h (1, 7) (by simp)
  have e1_13 : col 1 ≠ col 13 := h (1, 13) (by simp)
  have e1_15 : col 1 ≠ col 15 := h (1, 15) (by simp)
  have e2_8 : col 2 ≠ col 8 := h (2, 8) (by simp)
  have e2_13 : col 2 ≠ col 13 := h (2, 13) (by simp)
  have e2_15 : col 2 ≠ col 15 := h (2, 15) (by simp)
  have e3_5 : col 3 ≠ col 5 := h (3, 5) (by simp)
  have e3_15 : col 3 ≠ col 15 := h (3, 15) (by simp)
  have e4_7 : col 4 ≠ col 7 := h (4, 7) (by simp)
  have e4_9 : col 4 ≠ col 9 := h (4, 9) (by simp)
  have e4_15 : col 4 ≠ col 15 := h (4, 15) (by simp)
  have e5_12 : col 5 ≠ col 12 := h (5, 12) (by simp)
  have e5_15 : col 5 ≠ col 15 := h (5, 15) (by simp)
  have e6_9 : col 6 ≠ col 9 := h (6, 9) (by simp)
  have e6_15 : col 6 ≠ col 15 := h (6, 15) (by simp)
  have e7_15 : col 7 ≠ col 15 := h (7, 15) (by simp)
  have e8_10 : col 8 ≠ col 10 := h (8, 10) (by simp)
  have e8_15 : col 8 ≠ col 15 := h (8, 15) (by simp)
  have e9_15 : col 9 ≠ col 15 := h (9, 15) (by simp)
  have e10_14 : col 10 ≠ col 14 := h (10, 14) (by simp)
  have e10_15 : col 10 ≠ col 15 := h (10, 15) (by simp)
  have e11_12 : col 11 ≠ col 12 := h (11, 12) (by simp)
  have e11_14 : col 11 ≠ col 14 := h (11, 14) (by simp)
  have e11_15 : col 11 ≠ col 15 := h (11, 15) (by simp)
  have e12_15 : col 12 ≠ col 15 := h (12, 15) (by simp)
  have e13_15 : col 13 ≠ col 15 := h (13, 15) (by simp)
  have e14_15 : col 14 ≠ col 15 := h (14, 15) (by simp)
  obtain ⟨σ, hσ, hU, hW⟩ := perm3 (col 0) (col 15) e0_15
  replace e0_3 : σ (col 0) ≠ σ (col 3) := fun h' => e0_3 (hσ h')
  replace e0_6 : σ (col 0) ≠ σ (col 6) := fun h' => e0_6 (hσ h')
  replace e0_15 : σ (col 0) ≠ σ (col 15) := fun h' => e0_15 (hσ h')
  replace e1_7 : σ (col 1) ≠ σ (col 7) := fun h' => e1_7 (hσ h')
  replace e1_13 : σ (col 1) ≠ σ (col 13) := fun h' => e1_13 (hσ h')
  replace e1_15 : σ (col 1) ≠ σ (col 15) := fun h' => e1_15 (hσ h')
  replace e2_8 : σ (col 2) ≠ σ (col 8) := fun h' => e2_8 (hσ h')
  replace e2_13 : σ (col 2) ≠ σ (col 13) := fun h' => e2_13 (hσ h')
  replace e2_15 : σ (col 2) ≠ σ (col 15) := fun h' => e2_15 (hσ h')
  replace e3_5 : σ (col 3) ≠ σ (col 5) := fun h' => e3_5 (hσ h')
  replace e3_15 : σ (col 3) ≠ σ (col 15) := fun h' => e3_15 (hσ h')
  replace e4_7 : σ (col 4) ≠ σ (col 7) := fun h' => e4_7 (hσ h')
  replace e4_9 : σ (col 4) ≠ σ (col 9) := fun h' => e4_9 (hσ h')
  replace e4_15 : σ (col 4) ≠ σ (col 15) := fun h' => e4_15 (hσ h')
  replace e5_12 : σ (col 5) ≠ σ (col 12) := fun h' => e5_12 (hσ h')
  replace e5_15 : σ (col 5) ≠ σ (col 15) := fun h' => e5_15 (hσ h')
  replace e6_9 : σ (col 6) ≠ σ (col 9) := fun h' => e6_9 (hσ h')
  replace e6_15 : σ (col 6) ≠ σ (col 15) := fun h' => e6_15 (hσ h')
  replace e7_15 : σ (col 7) ≠ σ (col 15) := fun h' => e7_15 (hσ h')
  replace e8_10 : σ (col 8) ≠ σ (col 10) := fun h' => e8_10 (hσ h')
  replace e8_15 : σ (col 8) ≠ σ (col 15) := fun h' => e8_15 (hσ h')
  replace e9_15 : σ (col 9) ≠ σ (col 15) := fun h' => e9_15 (hσ h')
  replace e10_14 : σ (col 10) ≠ σ (col 14) := fun h' => e10_14 (hσ h')
  replace e10_15 : σ (col 10) ≠ σ (col 15) := fun h' => e10_15 (hσ h')
  replace e11_12 : σ (col 11) ≠ σ (col 12) := fun h' => e11_12 (hσ h')
  replace e11_14 : σ (col 11) ≠ σ (col 14) := fun h' => e11_14 (hσ h')
  replace e11_15 : σ (col 11) ≠ σ (col 15) := fun h' => e11_15 (hσ h')
  replace e12_15 : σ (col 12) ≠ σ (col 15) := fun h' => e12_15 (hσ h')
  replace e13_15 : σ (col 13) ≠ σ (col 15) := fun h' => e13_15 (hσ h')
  replace e14_15 : σ (col 14) ≠ σ (col 15) := fun h' => e14_15 (hσ h')
  generalize σ (col 0) = a0 at *
  generalize σ (col 1) = a1 at *
  generalize σ (col 2) = a2 at *
  generalize σ (col 3) = a3 at *
  generalize σ (col 4) = a4 at *
  generalize σ (col 5) = a5 at *
  generalize σ (col 6) = a6 at *
  generalize σ (col 7) = a7 at *
  generalize σ (col 8) = a8 at *
  generalize σ (col 9) = a9 at *
  generalize σ (col 10) = a10 at *
  generalize σ (col 11) = a11 at *
  generalize σ (col 12) = a12 at *
  generalize σ (col 13) = a13 at *
  generalize σ (col 14) = a14 at *
  generalize σ (col 15) = a15 at *
  clear h hσ
  subst hU
  subst hW
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  exact e3_15 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e0_6 rfl
  exact e6_15 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_9 rfl
  exact e4_15 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_7 rfl
  exact e1_15 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e5_12 rfl
  exact e12_15 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact e2_13 rfl
  exact e2_15 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e8_10 rfl
  exact e10_15 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e11_14 rfl
  exact e14_15 rfl
  exact e10_14 rfl
  exact e8_15 rfl
  exact e2_8 rfl
  exact e13_15 rfl
  exact e1_13 rfl
  exact e11_15 rfl
  exact e11_12 rfl
  exact e7_15 rfl
  exact e4_7 rfl
  exact e9_15 rfl
  exact e6_9 rfl
  exact e5_15 rfl
  exact e3_5 rfl
