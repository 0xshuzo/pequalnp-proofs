import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27281_aux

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

end PEqualNP.Outside.L_lib_27281_aux

open PEqualNP.Outside.L_lib_27281_aux in
theorem PEqualNP.Outside.L_lib_27281 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 8), (0, 16), (0, 18), (0, 22), (0, 24), (1, 4), (1, 11), (2, 6), (2, 7), (2, 15), (2, 23), (3, 5), (3, 11), (3, 13), (3, 20), (4, 7), (4, 9), (4, 19), (5, 8), (5, 20), (5, 23), (6, 22), (6, 24), (7, 8), (7, 9), (7, 12), (7, 19), (7, 23), (8, 19), (9, 13), (10, 21), (10, 23), (10, 24), (11, 13), (11, 23), (11, 24), (12, 17), (12, 21), (12, 24), (13, 14), (13, 17), (13, 20), (14, 18), (14, 24), (15, 16), (15, 17), (15, 24), (16, 22), (17, 18), (18, 21), (21, 22), (22, 23)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have e0_8 : col 0 ≠ col 8 := h (0, 8) (by simp)
  have e0_16 : col 0 ≠ col 16 := h (0, 16) (by simp)
  have e0_18 : col 0 ≠ col 18 := h (0, 18) (by simp)
  have e0_22 : col 0 ≠ col 22 := h (0, 22) (by simp)
  have e0_24 : col 0 ≠ col 24 := h (0, 24) (by simp)
  have e1_4 : col 1 ≠ col 4 := h (1, 4) (by simp)
  have e1_11 : col 1 ≠ col 11 := h (1, 11) (by simp)
  have e2_6 : col 2 ≠ col 6 := h (2, 6) (by simp)
  have e2_7 : col 2 ≠ col 7 := h (2, 7) (by simp)
  have e2_15 : col 2 ≠ col 15 := h (2, 15) (by simp)
  have e2_23 : col 2 ≠ col 23 := h (2, 23) (by simp)
  have e3_5 : col 3 ≠ col 5 := h (3, 5) (by simp)
  have e3_11 : col 3 ≠ col 11 := h (3, 11) (by simp)
  have e3_13 : col 3 ≠ col 13 := h (3, 13) (by simp)
  have e3_20 : col 3 ≠ col 20 := h (3, 20) (by simp)
  have e4_7 : col 4 ≠ col 7 := h (4, 7) (by simp)
  have e4_9 : col 4 ≠ col 9 := h (4, 9) (by simp)
  have e4_19 : col 4 ≠ col 19 := h (4, 19) (by simp)
  have e5_8 : col 5 ≠ col 8 := h (5, 8) (by simp)
  have e5_20 : col 5 ≠ col 20 := h (5, 20) (by simp)
  have e5_23 : col 5 ≠ col 23 := h (5, 23) (by simp)
  have e6_22 : col 6 ≠ col 22 := h (6, 22) (by simp)
  have e6_24 : col 6 ≠ col 24 := h (6, 24) (by simp)
  have e7_8 : col 7 ≠ col 8 := h (7, 8) (by simp)
  have e7_9 : col 7 ≠ col 9 := h (7, 9) (by simp)
  have e7_12 : col 7 ≠ col 12 := h (7, 12) (by simp)
  have e7_19 : col 7 ≠ col 19 := h (7, 19) (by simp)
  have e7_23 : col 7 ≠ col 23 := h (7, 23) (by simp)
  have e8_19 : col 8 ≠ col 19 := h (8, 19) (by simp)
  have e9_13 : col 9 ≠ col 13 := h (9, 13) (by simp)
  have e10_21 : col 10 ≠ col 21 := h (10, 21) (by simp)
  have e10_23 : col 10 ≠ col 23 := h (10, 23) (by simp)
  have e10_24 : col 10 ≠ col 24 := h (10, 24) (by simp)
  have e11_13 : col 11 ≠ col 13 := h (11, 13) (by simp)
  have e11_23 : col 11 ≠ col 23 := h (11, 23) (by simp)
  have e11_24 : col 11 ≠ col 24 := h (11, 24) (by simp)
  have e12_17 : col 12 ≠ col 17 := h (12, 17) (by simp)
  have e12_21 : col 12 ≠ col 21 := h (12, 21) (by simp)
  have e12_24 : col 12 ≠ col 24 := h (12, 24) (by simp)
  have e13_14 : col 13 ≠ col 14 := h (13, 14) (by simp)
  have e13_17 : col 13 ≠ col 17 := h (13, 17) (by simp)
  have e13_20 : col 13 ≠ col 20 := h (13, 20) (by simp)
  have e14_18 : col 14 ≠ col 18 := h (14, 18) (by simp)
  have e14_24 : col 14 ≠ col 24 := h (14, 24) (by simp)
  have e15_16 : col 15 ≠ col 16 := h (15, 16) (by simp)
  have e15_17 : col 15 ≠ col 17 := h (15, 17) (by simp)
  have e15_24 : col 15 ≠ col 24 := h (15, 24) (by simp)
  have e16_22 : col 16 ≠ col 22 := h (16, 22) (by simp)
  have e17_18 : col 17 ≠ col 18 := h (17, 18) (by simp)
  have e18_21 : col 18 ≠ col 21 := h (18, 21) (by simp)
  have e21_22 : col 21 ≠ col 22 := h (21, 22) (by simp)
  have e22_23 : col 22 ≠ col 23 := h (22, 23) (by simp)
  obtain ⟨σ, hσ, hU, hW⟩ := perm3 (col 7) (col 23) e7_23
  replace e0_8 : σ (col 0) ≠ σ (col 8) := fun h' => e0_8 (hσ h')
  replace e0_16 : σ (col 0) ≠ σ (col 16) := fun h' => e0_16 (hσ h')
  replace e0_18 : σ (col 0) ≠ σ (col 18) := fun h' => e0_18 (hσ h')
  replace e0_22 : σ (col 0) ≠ σ (col 22) := fun h' => e0_22 (hσ h')
  replace e0_24 : σ (col 0) ≠ σ (col 24) := fun h' => e0_24 (hσ h')
  replace e1_4 : σ (col 1) ≠ σ (col 4) := fun h' => e1_4 (hσ h')
  replace e1_11 : σ (col 1) ≠ σ (col 11) := fun h' => e1_11 (hσ h')
  replace e2_6 : σ (col 2) ≠ σ (col 6) := fun h' => e2_6 (hσ h')
  replace e2_7 : σ (col 2) ≠ σ (col 7) := fun h' => e2_7 (hσ h')
  replace e2_15 : σ (col 2) ≠ σ (col 15) := fun h' => e2_15 (hσ h')
  replace e2_23 : σ (col 2) ≠ σ (col 23) := fun h' => e2_23 (hσ h')
  replace e3_5 : σ (col 3) ≠ σ (col 5) := fun h' => e3_5 (hσ h')
  replace e3_11 : σ (col 3) ≠ σ (col 11) := fun h' => e3_11 (hσ h')
  replace e3_13 : σ (col 3) ≠ σ (col 13) := fun h' => e3_13 (hσ h')
  replace e3_20 : σ (col 3) ≠ σ (col 20) := fun h' => e3_20 (hσ h')
  replace e4_7 : σ (col 4) ≠ σ (col 7) := fun h' => e4_7 (hσ h')
  replace e4_9 : σ (col 4) ≠ σ (col 9) := fun h' => e4_9 (hσ h')
  replace e4_19 : σ (col 4) ≠ σ (col 19) := fun h' => e4_19 (hσ h')
  replace e5_8 : σ (col 5) ≠ σ (col 8) := fun h' => e5_8 (hσ h')
  replace e5_20 : σ (col 5) ≠ σ (col 20) := fun h' => e5_20 (hσ h')
  replace e5_23 : σ (col 5) ≠ σ (col 23) := fun h' => e5_23 (hσ h')
  replace e6_22 : σ (col 6) ≠ σ (col 22) := fun h' => e6_22 (hσ h')
  replace e6_24 : σ (col 6) ≠ σ (col 24) := fun h' => e6_24 (hσ h')
  replace e7_8 : σ (col 7) ≠ σ (col 8) := fun h' => e7_8 (hσ h')
  replace e7_9 : σ (col 7) ≠ σ (col 9) := fun h' => e7_9 (hσ h')
  replace e7_12 : σ (col 7) ≠ σ (col 12) := fun h' => e7_12 (hσ h')
  replace e7_19 : σ (col 7) ≠ σ (col 19) := fun h' => e7_19 (hσ h')
  replace e7_23 : σ (col 7) ≠ σ (col 23) := fun h' => e7_23 (hσ h')
  replace e8_19 : σ (col 8) ≠ σ (col 19) := fun h' => e8_19 (hσ h')
  replace e9_13 : σ (col 9) ≠ σ (col 13) := fun h' => e9_13 (hσ h')
  replace e10_21 : σ (col 10) ≠ σ (col 21) := fun h' => e10_21 (hσ h')
  replace e10_23 : σ (col 10) ≠ σ (col 23) := fun h' => e10_23 (hσ h')
  replace e10_24 : σ (col 10) ≠ σ (col 24) := fun h' => e10_24 (hσ h')
  replace e11_13 : σ (col 11) ≠ σ (col 13) := fun h' => e11_13 (hσ h')
  replace e11_23 : σ (col 11) ≠ σ (col 23) := fun h' => e11_23 (hσ h')
  replace e11_24 : σ (col 11) ≠ σ (col 24) := fun h' => e11_24 (hσ h')
  replace e12_17 : σ (col 12) ≠ σ (col 17) := fun h' => e12_17 (hσ h')
  replace e12_21 : σ (col 12) ≠ σ (col 21) := fun h' => e12_21 (hσ h')
  replace e12_24 : σ (col 12) ≠ σ (col 24) := fun h' => e12_24 (hσ h')
  replace e13_14 : σ (col 13) ≠ σ (col 14) := fun h' => e13_14 (hσ h')
  replace e13_17 : σ (col 13) ≠ σ (col 17) := fun h' => e13_17 (hσ h')
  replace e13_20 : σ (col 13) ≠ σ (col 20) := fun h' => e13_20 (hσ h')
  replace e14_18 : σ (col 14) ≠ σ (col 18) := fun h' => e14_18 (hσ h')
  replace e14_24 : σ (col 14) ≠ σ (col 24) := fun h' => e14_24 (hσ h')
  replace e15_16 : σ (col 15) ≠ σ (col 16) := fun h' => e15_16 (hσ h')
  replace e15_17 : σ (col 15) ≠ σ (col 17) := fun h' => e15_17 (hσ h')
  replace e15_24 : σ (col 15) ≠ σ (col 24) := fun h' => e15_24 (hσ h')
  replace e16_22 : σ (col 16) ≠ σ (col 22) := fun h' => e16_22 (hσ h')
  replace e17_18 : σ (col 17) ≠ σ (col 18) := fun h' => e17_18 (hσ h')
  replace e18_21 : σ (col 18) ≠ σ (col 21) := fun h' => e18_21 (hσ h')
  replace e21_22 : σ (col 21) ≠ σ (col 22) := fun h' => e21_22 (hσ h')
  replace e22_23 : σ (col 22) ≠ σ (col 23) := fun h' => e22_23 (hσ h')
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
  generalize σ (col 16) = a16 at *
  generalize σ (col 17) = a17 at *
  generalize σ (col 18) = a18 at *
  generalize σ (col 19) = a19 at *
  generalize σ (col 20) = a20 at *
  generalize σ (col 21) = a21 at *
  generalize σ (col 22) = a22 at *
  generalize σ (col 23) = a23 at *
  generalize σ (col 24) = a24 at *
  clear h hσ
  subst hU
  subst hW
  rcases fin3 a2 with rfl | rfl | rfl
  exact e2_7 rfl
  exact e2_23 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e11_24 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e7_12 rfl
  exact e12_24 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e15_17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e11_13 rfl
  exact e13_17 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_11 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e6_22 rfl
  exact e22_23 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e0_18 rfl
  exact e17_18 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e7_9 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_7 rfl
  exact e4_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e7_19 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e0_8 rfl
  exact e8_19 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e5_20 rfl
  exact e3_20 rfl
  exact e13_20 rfl
  exact e3_5 rfl
  exact e5_8 rfl
  exact e4_19 rfl
  exact e16_22 rfl
  exact e14_24 rfl
  exact e14_18 rfl
  exact e9_13 rfl
  exact e0_24 rfl
  exact e0_22 rfl
  exact e6_24 rfl
  exact e2_6 rfl
  exact e3_13 rfl
  exact e12_17 rfl
  exact e15_24 rfl
  exact e2_15 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e7_12 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e10_21 rfl
  exact e12_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_22 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e7_8 rfl
  exact e0_8 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e17_18 rfl
  exact e12_17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e11_13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e14_18 rfl
  exact e13_14 rfl
  exact e14_24 rfl
  exact e13_17 rfl
  exact e0_18 rfl
  exact e18_21 rfl
  exact e5_23 rfl
  exact e5_8 rfl
  exact e0_24 rfl
  exact e22_23 rfl
  exact e21_22 rfl
  exact e10_23 rfl
  exact e10_24 rfl
  exact e12_24 rfl
  exact e11_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_24 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_24 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_24 rfl
  exact e10_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_13 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e13_17 rfl
  exact e15_17 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_24 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e6_22 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_24 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_21 rfl
  exact e0_18 rfl
  exact e17_18 rfl
  exact e0_22 rfl
  exact e12_21 rfl
  exact e10_21 rfl
  exact e12_17 rfl
  exact e3_11 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e3_5 rfl
  exact e5_23 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e3_20 rfl
  exact e13_20 rfl
  exact e5_20 rfl
  exact e3_13 rfl
  exact e3_11 rfl
  exact e11_13 rfl
  exact e2_6 rfl
  exact e2_15 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e7_12 rfl
  exact e12_24 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e15_17 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_13 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e6_22 rfl
  exact e22_23 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e0_18 rfl
  exact e17_18 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e13_14 rfl
  exact e14_24 rfl
  exact e14_18 rfl
  exact e0_24 rfl
  exact e0_22 rfl
  exact e6_24 rfl
  exact e2_6 rfl
  exact e3_11 rfl
  exact e13_17 rfl
  exact e11_13 rfl
  exact e12_17 rfl
  exact e15_24 rfl
  exact e2_15 rfl
  exact e11_24 rfl
