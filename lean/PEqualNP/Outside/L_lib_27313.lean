import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27313_aux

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

end PEqualNP.Outside.L_lib_27313_aux

open PEqualNP.Outside.L_lib_27313_aux in
theorem PEqualNP.Outside.L_lib_27313 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 6), (0, 14), (0, 16), (1, 3), (1, 10), (1, 14), (1, 26), (2, 5), (2, 17), (2, 18), (2, 21), (3, 4), (3, 7), (4, 16), (4, 24), (5, 9), (5, 11), (5, 20), (6, 8), (6, 19), (6, 23), (7, 24), (7, 26), (8, 9), (8, 12), (8, 17), (9, 10), (9, 19), (10, 12), (10, 20), (11, 12), (11, 13), (11, 17), (11, 19), (12, 14), (13, 22), (13, 25), (14, 19), (15, 21), (15, 24), (15, 26), (16, 23), (16, 25), (17, 23), (18, 22), (18, 23), (18, 25), (20, 21), (20, 26), (21, 22), (22, 24), (24, 25)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have e0_3 : col 0 ≠ col 3 := h (0, 3) (by simp)
  have e0_6 : col 0 ≠ col 6 := h (0, 6) (by simp)
  have e0_14 : col 0 ≠ col 14 := h (0, 14) (by simp)
  have e0_16 : col 0 ≠ col 16 := h (0, 16) (by simp)
  have e1_3 : col 1 ≠ col 3 := h (1, 3) (by simp)
  have e1_10 : col 1 ≠ col 10 := h (1, 10) (by simp)
  have e1_14 : col 1 ≠ col 14 := h (1, 14) (by simp)
  have e1_26 : col 1 ≠ col 26 := h (1, 26) (by simp)
  have e2_5 : col 2 ≠ col 5 := h (2, 5) (by simp)
  have e2_17 : col 2 ≠ col 17 := h (2, 17) (by simp)
  have e2_18 : col 2 ≠ col 18 := h (2, 18) (by simp)
  have e2_21 : col 2 ≠ col 21 := h (2, 21) (by simp)
  have e3_4 : col 3 ≠ col 4 := h (3, 4) (by simp)
  have e3_7 : col 3 ≠ col 7 := h (3, 7) (by simp)
  have e4_16 : col 4 ≠ col 16 := h (4, 16) (by simp)
  have e4_24 : col 4 ≠ col 24 := h (4, 24) (by simp)
  have e5_9 : col 5 ≠ col 9 := h (5, 9) (by simp)
  have e5_11 : col 5 ≠ col 11 := h (5, 11) (by simp)
  have e5_20 : col 5 ≠ col 20 := h (5, 20) (by simp)
  have e6_8 : col 6 ≠ col 8 := h (6, 8) (by simp)
  have e6_19 : col 6 ≠ col 19 := h (6, 19) (by simp)
  have e6_23 : col 6 ≠ col 23 := h (6, 23) (by simp)
  have e7_24 : col 7 ≠ col 24 := h (7, 24) (by simp)
  have e7_26 : col 7 ≠ col 26 := h (7, 26) (by simp)
  have e8_9 : col 8 ≠ col 9 := h (8, 9) (by simp)
  have e8_12 : col 8 ≠ col 12 := h (8, 12) (by simp)
  have e8_17 : col 8 ≠ col 17 := h (8, 17) (by simp)
  have e9_10 : col 9 ≠ col 10 := h (9, 10) (by simp)
  have e9_19 : col 9 ≠ col 19 := h (9, 19) (by simp)
  have e10_12 : col 10 ≠ col 12 := h (10, 12) (by simp)
  have e10_20 : col 10 ≠ col 20 := h (10, 20) (by simp)
  have e11_12 : col 11 ≠ col 12 := h (11, 12) (by simp)
  have e11_13 : col 11 ≠ col 13 := h (11, 13) (by simp)
  have e11_17 : col 11 ≠ col 17 := h (11, 17) (by simp)
  have e11_19 : col 11 ≠ col 19 := h (11, 19) (by simp)
  have e12_14 : col 12 ≠ col 14 := h (12, 14) (by simp)
  have e13_22 : col 13 ≠ col 22 := h (13, 22) (by simp)
  have e13_25 : col 13 ≠ col 25 := h (13, 25) (by simp)
  have e14_19 : col 14 ≠ col 19 := h (14, 19) (by simp)
  have e15_21 : col 15 ≠ col 21 := h (15, 21) (by simp)
  have e15_24 : col 15 ≠ col 24 := h (15, 24) (by simp)
  have e15_26 : col 15 ≠ col 26 := h (15, 26) (by simp)
  have e16_23 : col 16 ≠ col 23 := h (16, 23) (by simp)
  have e16_25 : col 16 ≠ col 25 := h (16, 25) (by simp)
  have e17_23 : col 17 ≠ col 23 := h (17, 23) (by simp)
  have e18_22 : col 18 ≠ col 22 := h (18, 22) (by simp)
  have e18_23 : col 18 ≠ col 23 := h (18, 23) (by simp)
  have e18_25 : col 18 ≠ col 25 := h (18, 25) (by simp)
  have e20_21 : col 20 ≠ col 21 := h (20, 21) (by simp)
  have e20_26 : col 20 ≠ col 26 := h (20, 26) (by simp)
  have e21_22 : col 21 ≠ col 22 := h (21, 22) (by simp)
  have e22_24 : col 22 ≠ col 24 := h (22, 24) (by simp)
  have e24_25 : col 24 ≠ col 25 := h (24, 25) (by simp)
  obtain ⟨σ, hσ, hU, hW⟩ := perm3 (col 5) (col 11) e5_11
  replace e0_3 : σ (col 0) ≠ σ (col 3) := fun h' => e0_3 (hσ h')
  replace e0_6 : σ (col 0) ≠ σ (col 6) := fun h' => e0_6 (hσ h')
  replace e0_14 : σ (col 0) ≠ σ (col 14) := fun h' => e0_14 (hσ h')
  replace e0_16 : σ (col 0) ≠ σ (col 16) := fun h' => e0_16 (hσ h')
  replace e1_3 : σ (col 1) ≠ σ (col 3) := fun h' => e1_3 (hσ h')
  replace e1_10 : σ (col 1) ≠ σ (col 10) := fun h' => e1_10 (hσ h')
  replace e1_14 : σ (col 1) ≠ σ (col 14) := fun h' => e1_14 (hσ h')
  replace e1_26 : σ (col 1) ≠ σ (col 26) := fun h' => e1_26 (hσ h')
  replace e2_5 : σ (col 2) ≠ σ (col 5) := fun h' => e2_5 (hσ h')
  replace e2_17 : σ (col 2) ≠ σ (col 17) := fun h' => e2_17 (hσ h')
  replace e2_18 : σ (col 2) ≠ σ (col 18) := fun h' => e2_18 (hσ h')
  replace e2_21 : σ (col 2) ≠ σ (col 21) := fun h' => e2_21 (hσ h')
  replace e3_4 : σ (col 3) ≠ σ (col 4) := fun h' => e3_4 (hσ h')
  replace e3_7 : σ (col 3) ≠ σ (col 7) := fun h' => e3_7 (hσ h')
  replace e4_16 : σ (col 4) ≠ σ (col 16) := fun h' => e4_16 (hσ h')
  replace e4_24 : σ (col 4) ≠ σ (col 24) := fun h' => e4_24 (hσ h')
  replace e5_9 : σ (col 5) ≠ σ (col 9) := fun h' => e5_9 (hσ h')
  replace e5_11 : σ (col 5) ≠ σ (col 11) := fun h' => e5_11 (hσ h')
  replace e5_20 : σ (col 5) ≠ σ (col 20) := fun h' => e5_20 (hσ h')
  replace e6_8 : σ (col 6) ≠ σ (col 8) := fun h' => e6_8 (hσ h')
  replace e6_19 : σ (col 6) ≠ σ (col 19) := fun h' => e6_19 (hσ h')
  replace e6_23 : σ (col 6) ≠ σ (col 23) := fun h' => e6_23 (hσ h')
  replace e7_24 : σ (col 7) ≠ σ (col 24) := fun h' => e7_24 (hσ h')
  replace e7_26 : σ (col 7) ≠ σ (col 26) := fun h' => e7_26 (hσ h')
  replace e8_9 : σ (col 8) ≠ σ (col 9) := fun h' => e8_9 (hσ h')
  replace e8_12 : σ (col 8) ≠ σ (col 12) := fun h' => e8_12 (hσ h')
  replace e8_17 : σ (col 8) ≠ σ (col 17) := fun h' => e8_17 (hσ h')
  replace e9_10 : σ (col 9) ≠ σ (col 10) := fun h' => e9_10 (hσ h')
  replace e9_19 : σ (col 9) ≠ σ (col 19) := fun h' => e9_19 (hσ h')
  replace e10_12 : σ (col 10) ≠ σ (col 12) := fun h' => e10_12 (hσ h')
  replace e10_20 : σ (col 10) ≠ σ (col 20) := fun h' => e10_20 (hσ h')
  replace e11_12 : σ (col 11) ≠ σ (col 12) := fun h' => e11_12 (hσ h')
  replace e11_13 : σ (col 11) ≠ σ (col 13) := fun h' => e11_13 (hσ h')
  replace e11_17 : σ (col 11) ≠ σ (col 17) := fun h' => e11_17 (hσ h')
  replace e11_19 : σ (col 11) ≠ σ (col 19) := fun h' => e11_19 (hσ h')
  replace e12_14 : σ (col 12) ≠ σ (col 14) := fun h' => e12_14 (hσ h')
  replace e13_22 : σ (col 13) ≠ σ (col 22) := fun h' => e13_22 (hσ h')
  replace e13_25 : σ (col 13) ≠ σ (col 25) := fun h' => e13_25 (hσ h')
  replace e14_19 : σ (col 14) ≠ σ (col 19) := fun h' => e14_19 (hσ h')
  replace e15_21 : σ (col 15) ≠ σ (col 21) := fun h' => e15_21 (hσ h')
  replace e15_24 : σ (col 15) ≠ σ (col 24) := fun h' => e15_24 (hσ h')
  replace e15_26 : σ (col 15) ≠ σ (col 26) := fun h' => e15_26 (hσ h')
  replace e16_23 : σ (col 16) ≠ σ (col 23) := fun h' => e16_23 (hσ h')
  replace e16_25 : σ (col 16) ≠ σ (col 25) := fun h' => e16_25 (hσ h')
  replace e17_23 : σ (col 17) ≠ σ (col 23) := fun h' => e17_23 (hσ h')
  replace e18_22 : σ (col 18) ≠ σ (col 22) := fun h' => e18_22 (hσ h')
  replace e18_23 : σ (col 18) ≠ σ (col 23) := fun h' => e18_23 (hσ h')
  replace e18_25 : σ (col 18) ≠ σ (col 25) := fun h' => e18_25 (hσ h')
  replace e20_21 : σ (col 20) ≠ σ (col 21) := fun h' => e20_21 (hσ h')
  replace e20_26 : σ (col 20) ≠ σ (col 26) := fun h' => e20_26 (hσ h')
  replace e21_22 : σ (col 21) ≠ σ (col 22) := fun h' => e21_22 (hσ h')
  replace e22_24 : σ (col 22) ≠ σ (col 24) := fun h' => e22_24 (hσ h')
  replace e24_25 : σ (col 24) ≠ σ (col 25) := fun h' => e24_25 (hσ h')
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
  generalize σ (col 25) = a25 at *
  generalize σ (col 26) = a26 at *
  clear h hσ
  subst hU
  subst hW
  rcases fin3 a2 with rfl | rfl | rfl
  exact e2_5 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e8_12 rfl
  exact e11_12 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e2_17 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e14_19 rfl
  exact e9_19 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_8 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_14 rfl
  exact e0_6 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e2_18 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e3_4 rfl
  exact e4_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e2_21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e3_7 rfl
  exact e7_24 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e15_21 rfl
  exact e1_26 rfl
  exact e7_26 rfl
  exact e20_21 rfl
  exact e22_24 rfl
  exact e18_22 rfl
  exact e4_24 rfl
  exact e16_25 rfl
  exact e18_25 rfl
  exact e0_16 rfl
  exact e6_23 rfl
  exact e17_23 rfl
  exact e1_3 rfl
  exact e0_3 rfl
  exact e6_19 rfl
  exact e1_14 rfl
  exact e12_14 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_3 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_8 rfl
  exact e0_6 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e14_19 rfl
  exact e9_19 rfl
  exact e6_19 rfl
  exact e0_14 rfl
  exact e1_14 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_8 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e2_18 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e3_4 rfl
  exact e4_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e2_21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e15_21 rfl
  exact e20_26 rfl
  exact e1_26 rfl
  exact e20_21 rfl
  exact e22_24 rfl
  exact e18_22 rfl
  exact e4_24 rfl
  exact e16_25 rfl
  exact e18_25 rfl
  exact e0_16 rfl
  exact e6_23 rfl
  exact e17_23 rfl
  exact e0_6 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e0_14 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e0_6 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e2_18 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_25 rfl
  exact e11_13 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e2_21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e15_21 rfl
  exact e20_26 rfl
  exact e1_26 rfl
  exact e20_21 rfl
  exact e22_24 rfl
  exact e18_22 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  exact e20_26 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e4_16 rfl
  exact e4_24 rfl
  exact e16_25 rfl
  exact e18_25 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e4_24 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e2_21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e15_21 rfl
  exact e20_26 rfl
  exact e1_26 rfl
  exact e24_25 rfl
  exact e16_25 rfl
  exact e20_21 rfl
  exact e22_24 rfl
  exact e18_22 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  exact e20_26 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e3_4 rfl
  exact e4_16 rfl
  exact e6_23 rfl
  exact e17_23 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e2_18 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_25 rfl
  exact e11_13 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e2_21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e15_21 rfl
  exact e20_26 rfl
  exact e1_26 rfl
  exact e20_21 rfl
  exact e22_24 rfl
  exact e18_22 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  exact e20_26 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e4_16 rfl
  exact e4_24 rfl
  exact e16_25 rfl
  exact e18_25 rfl
  exact e16_23 rfl
  exact e17_23 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e4_24 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_25 rfl
  exact e2_18 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e2_21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e15_21 rfl
  exact e20_26 rfl
  exact e1_26 rfl
  exact e20_21 rfl
  exact e22_24 rfl
  exact e18_22 rfl
  exact e24_25 rfl
  exact e16_25 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  exact e20_26 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e3_4 rfl
  exact e4_16 rfl
  exact e9_19 rfl
  exact e6_19 rfl
  exact e1_14 rfl
  exact e0_3 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_8 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e2_18 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_25 rfl
  exact e11_13 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e2_21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e15_21 rfl
  exact e20_26 rfl
  exact e1_26 rfl
  exact e20_21 rfl
  exact e22_24 rfl
  exact e18_22 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  exact e20_26 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e4_16 rfl
  exact e4_24 rfl
  exact e16_25 rfl
  exact e18_25 rfl
  exact e0_16 rfl
  exact e6_23 rfl
  exact e17_23 rfl
  exact e0_6 rfl
  exact e1_3 rfl
  exact e9_10 rfl
  exact e10_12 rfl
  exact e8_9 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_12 rfl
  exact e9_10 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e5_20 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e1_26 rfl
  exact e20_26 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e1_3 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e7_24 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e2_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_22 rfl
  exact e2_18 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e17_23 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_6 rfl
  exact e0_3 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e1_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e24_25 rfl
  exact e18_25 rfl
  exact e16_23 rfl
  exact e0_16 rfl
  exact e0_14 rfl
  exact e6_23 rfl
  exact e6_8 rfl
  exact e18_23 rfl
  exact e22_24 rfl
  exact e21_22 rfl
  exact e15_24 rfl
  exact e15_26 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e0_6 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e17_23 rfl
  exact e6_23 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e18_25 rfl
  exact e16_25 rfl
  exact e24_25 rfl
  exact e2_18 rfl
  exact e18_23 rfl
  exact e16_23 rfl
  exact e6_8 rfl
  exact e0_3 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e1_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e4_16 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e17_23 rfl
  exact e16_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e18_25 rfl
  exact e16_25 rfl
  exact e24_25 rfl
  exact e2_18 rfl
  exact e18_23 rfl
  exact e0_16 rfl
  exact e0_14 rfl
  exact e3_4 rfl
  exact e4_24 rfl
  exact e3_7 rfl
  exact e7_26 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e0_6 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e17_23 rfl
  exact e6_23 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e18_25 rfl
  exact e16_25 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e4_24 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e18_22 rfl
  exact e22_24 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_24 rfl
  exact e15_26 rfl
  exact e2_21 rfl
  exact e21_22 rfl
  exact e24_25 rfl
  exact e4_16 rfl
  exact e3_4 rfl
  exact e2_18 rfl
  exact e18_23 rfl
  exact e16_23 rfl
  exact e6_8 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e1_14 rfl
  exact e0_14 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e6_19 rfl
  exact e9_19 rfl
  exact e14_19 rfl
  exact e0_6 rfl
  exact e6_8 rfl
  exact e0_3 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e12_14 rfl
  exact e1_14 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_19 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  exact e1_3 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e17_23 rfl
  exact e6_23 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e18_25 rfl
  exact e16_25 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e4_24 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e18_22 rfl
  exact e22_24 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  exact e1_26 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_24 rfl
  exact e15_26 rfl
  exact e7_24 rfl
  exact e3_7 rfl
  exact e2_21 rfl
  exact e21_22 rfl
  exact e24_25 rfl
  exact e4_16 rfl
  exact e3_4 rfl
  exact e2_18 rfl
  exact e18_23 rfl
  exact e16_23 rfl
  exact e0_6 rfl
  exact e0_14 rfl
  exact e6_8 rfl
  exact e9_19 rfl
  exact e14_19 rfl
  exact e1_10 rfl
  exact e10_20 rfl
  exact e2_17 rfl
  exact e8_17 rfl
  exact e11_12 rfl
  exact e8_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_19 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e8_12 rfl
  exact e11_12 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e14_19 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e2_17 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e2_18 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e1_10 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e5_20 rfl
  exact e10_20 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e1_26 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e24_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  exact e16_25 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_24 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  exact e3_4 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_24 rfl
  exact e7_26 rfl
  exact e3_7 rfl
  exact e4_16 rfl
  exact e18_25 rfl
  exact e22_24 rfl
  exact e15_24 rfl
  exact e20_26 rfl
  exact e18_22 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e10_12 rfl
  exact e1_14 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_25 rfl
  exact e11_13 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e2_21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e15_21 rfl
  exact e20_26 rfl
  exact e1_26 rfl
  exact e20_21 rfl
  exact e22_24 rfl
  exact e18_22 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  exact e20_26 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e4_16 rfl
  exact e4_24 rfl
  exact e16_25 rfl
  exact e18_25 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e4_24 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e2_21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e15_21 rfl
  exact e20_26 rfl
  exact e1_26 rfl
  exact e24_25 rfl
  exact e16_25 rfl
  exact e20_21 rfl
  exact e22_24 rfl
  exact e18_22 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  exact e20_26 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e3_4 rfl
  exact e4_16 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e5_20 rfl
  exact e10_20 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e24_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  exact e16_25 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_24 rfl
  exact e3_4 rfl
  exact e4_16 rfl
  exact e18_25 rfl
  exact e22_24 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e3_4 rfl
  exact e4_24 rfl
  exact e18_22 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e1_10 rfl
  exact e1_3 rfl
  exact e0_6 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_23 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_25 rfl
  exact e11_13 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e2_21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e5_20 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_10 rfl
  exact e1_14 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e15_21 rfl
  exact e20_26 rfl
  exact e1_26 rfl
  exact e10_20 rfl
  exact e10_12 rfl
  exact e20_21 rfl
  exact e22_24 rfl
  exact e18_22 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_4 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e1_10 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e5_20 rfl
  exact e10_20 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e1_26 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e20_26 rfl
  exact e22_24 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e10_12 rfl
  exact e1_3 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e5_20 rfl
  exact e20_26 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e0_3 rfl
  exact e4_16 rfl
  exact e4_24 rfl
  exact e16_25 rfl
  exact e18_25 rfl
  exact e0_16 rfl
  exact e6_23 rfl
  exact e17_23 rfl
  exact e12_14 rfl
  exact e6_8 rfl
  exact e8_9 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e1_10 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e5_20 rfl
  exact e10_20 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e1_26 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_24 rfl
  exact e3_4 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e17_23 rfl
  exact e2_17 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e2_18 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e24_25 rfl
  exact e16_25 rfl
  exact e18_25 rfl
  exact e16_23 rfl
  exact e6_23 rfl
  exact e4_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e22_24 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  exact e16_23 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e18_25 rfl
  exact e24_25 rfl
  exact e16_25 rfl
  exact e6_23 rfl
  exact e2_18 rfl
  exact e18_22 rfl
  exact e15_24 rfl
  exact e20_26 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e9_10 rfl
  exact e1_3 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e0_14 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e8_12 rfl
  exact e11_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e2_17 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e2_18 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_25 rfl
  exact e11_13 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e2_21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e15_21 rfl
  exact e20_26 rfl
  exact e1_26 rfl
  exact e20_21 rfl
  exact e22_24 rfl
  exact e18_22 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  exact e20_26 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e4_16 rfl
  exact e4_24 rfl
  exact e16_25 rfl
  exact e18_25 rfl
  exact e16_23 rfl
  exact e17_23 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e4_24 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_25 rfl
  exact e2_18 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e2_21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e15_21 rfl
  exact e20_26 rfl
  exact e1_26 rfl
  exact e20_21 rfl
  exact e22_24 rfl
  exact e18_22 rfl
  exact e24_25 rfl
  exact e16_25 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  exact e20_26 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e3_4 rfl
  exact e4_16 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e5_20 rfl
  exact e10_20 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e2_18 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_25 rfl
  exact e22_24 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e4_16 rfl
  exact e4_24 rfl
  exact e16_25 rfl
  exact e18_25 rfl
  exact e18_22 rfl
  exact e16_23 rfl
  exact e17_23 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e4_24 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e22_24 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e18_25 rfl
  exact e24_25 rfl
  exact e16_25 rfl
  exact e2_18 rfl
  exact e18_22 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e22_24 rfl
  exact e3_4 rfl
  exact e4_16 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e1_10 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e10_12 rfl
  exact e8_12 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e17_23 rfl
  exact e8_17 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e2_18 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_25 rfl
  exact e11_13 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e2_21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e15_21 rfl
  exact e20_26 rfl
  exact e1_26 rfl
  exact e20_21 rfl
  exact e22_24 rfl
  exact e18_22 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  exact e20_26 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e4_16 rfl
  exact e4_24 rfl
  exact e16_25 rfl
  exact e18_25 rfl
  exact e16_23 rfl
  exact e6_23 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e4_24 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_25 rfl
  exact e2_18 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e2_21 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e15_21 rfl
  exact e20_26 rfl
  exact e1_26 rfl
  exact e20_21 rfl
  exact e22_24 rfl
  exact e18_22 rfl
  exact e24_25 rfl
  exact e16_25 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e10_20 rfl
  exact e20_26 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e3_4 rfl
  exact e4_16 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e5_20 rfl
  exact e10_20 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e17_23 rfl
  exact e8_17 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e2_18 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_25 rfl
  exact e22_24 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e4_16 rfl
  exact e4_24 rfl
  exact e16_25 rfl
  exact e18_25 rfl
  exact e18_22 rfl
  exact e16_23 rfl
  exact e6_23 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e4_24 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e22_24 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e18_25 rfl
  exact e24_25 rfl
  exact e16_25 rfl
  exact e2_18 rfl
  exact e18_22 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e22_24 rfl
  exact e3_4 rfl
  exact e4_16 rfl
  exact e8_12 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e17_23 rfl
  exact e8_17 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e2_18 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_25 rfl
  exact e22_24 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e4_16 rfl
  exact e4_24 rfl
  exact e16_25 rfl
  exact e18_25 rfl
  exact e18_22 rfl
  exact e16_23 rfl
  exact e6_23 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e4_24 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e22_24 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e18_25 rfl
  exact e24_25 rfl
  exact e16_25 rfl
  exact e2_18 rfl
  exact e18_22 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e22_24 rfl
  exact e3_4 rfl
  exact e4_16 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e1_10 rfl
  exact e8_9 rfl
  exact e1_14 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e1_10 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e5_20 rfl
  exact e10_20 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e1_26 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e7_24 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e22_24 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  exact e16_23 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e18_25 rfl
  exact e24_25 rfl
  exact e16_25 rfl
  exact e6_23 rfl
  exact e2_18 rfl
  exact e18_22 rfl
  exact e15_24 rfl
  exact e7_26 rfl
  exact e3_7 rfl
  exact e20_26 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e9_10 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e10_12 rfl
  exact e11_12 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e0_14 rfl
  exact e1_14 rfl
  exact e12_14 rfl
  exact e1_10 rfl
  exact e9_10 rfl
  exact e1_3 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e14_19 rfl
  exact e0_14 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_12 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_12 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e1_3 rfl
  exact e0_3 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e5_20 rfl
  exact e10_20 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e1_26 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e7_24 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e22_24 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e18_25 rfl
  exact e24_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_16 rfl
  exact e4_24 rfl
  exact e3_4 rfl
  exact e0_16 rfl
  exact e16_25 rfl
  exact e6_23 rfl
  exact e2_18 rfl
  exact e18_22 rfl
  exact e15_24 rfl
  exact e7_26 rfl
  exact e3_7 rfl
  exact e20_26 rfl
  exact e2_21 rfl
  exact e20_21 rfl
  exact e1_10 rfl
  exact e1_14 rfl
  exact e9_10 rfl
  exact e8_9 rfl
  exact e11_12 rfl
  exact e12_14 rfl
  exact e0_6 rfl
  exact e11_19 rfl
  exact e9_19 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_17 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e5_9 rfl
  exact e8_9 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_19 rfl
  exact e6_8 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e17_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  exact e16_23 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e18_25 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_24 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  exact e3_4 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_24 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e1_10 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e5_20 rfl
  exact e10_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e1_26 rfl
  exact e7_26 rfl
  exact e20_26 rfl
  exact e9_10 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e10_12 rfl
  exact e8_12 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e0_14 rfl
  exact e1_14 rfl
  exact e12_14 rfl
  exact e1_10 rfl
  exact e9_10 rfl
  exact e1_3 rfl
  exact e3_7 rfl
  exact e4_16 rfl
  exact e24_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e18_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  exact e15_26 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e1_10 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_21 rfl
  exact e10_20 rfl
  exact e20_26 rfl
  exact e9_10 rfl
  exact e1_3 rfl
  exact e1_26 rfl
  exact e3_7 rfl
  exact e7_24 rfl
  exact e3_4 rfl
  exact e4_16 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e1_10 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_21 rfl
  exact e10_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e1_26 rfl
  exact e15_26 rfl
  exact e20_26 rfl
  exact e9_10 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e10_12 rfl
  exact e8_12 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e0_14 rfl
  exact e1_14 rfl
  exact e12_14 rfl
  exact e1_10 rfl
  exact e9_10 rfl
  exact e1_3 rfl
  exact e15_24 rfl
  exact e21_22 rfl
  exact e2_21 rfl
  exact e22_24 rfl
  exact e16_25 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e14_19 rfl
  exact e0_14 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_12 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e1_3 rfl
  exact e0_3 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e5_20 rfl
  exact e10_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e1_26 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e7_24 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e18_22 rfl
  exact e22_24 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e18_25 rfl
  exact e24_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_16 rfl
  exact e4_24 rfl
  exact e3_4 rfl
  exact e0_16 rfl
  exact e16_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e18_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e21_22 rfl
  exact e2_21 rfl
  exact e22_24 rfl
  exact e7_26 rfl
  exact e3_7 rfl
  exact e20_26 rfl
  exact e1_10 rfl
  exact e1_14 rfl
  exact e9_10 rfl
  exact e8_12 rfl
  exact e12_14 rfl
  exact e0_6 rfl
  exact e18_23 rfl
  exact e2_18 rfl
  exact e6_23 rfl
  exact e11_19 rfl
  exact e9_19 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_12 rfl
  exact e9_10 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e5_20 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e1_26 rfl
  exact e20_26 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_24 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e1_3 rfl
  exact e3_7 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_24 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e0_6 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  exact e4_16 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e17_23 rfl
  exact e6_23 rfl
  exact e16_23 rfl
  exact e6_8 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e1_14 rfl
  exact e0_14 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e6_19 rfl
  exact e9_19 rfl
  exact e14_19 rfl
  exact e0_6 rfl
  exact e6_8 rfl
  exact e0_3 rfl
  exact e3_4 rfl
  exact e7_26 rfl
  exact e15_24 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e18_25 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e1_3 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e4_16 rfl
  exact e16_25 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e0_6 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e17_23 rfl
  exact e6_23 rfl
  exact e16_23 rfl
  exact e6_8 rfl
  exact e0_3 rfl
  exact e0_16 rfl
  exact e3_4 rfl
  exact e4_24 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e0_6 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  exact e16_25 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e17_23 rfl
  exact e6_23 rfl
  exact e16_23 rfl
  exact e6_8 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e1_14 rfl
  exact e0_14 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e6_19 rfl
  exact e9_19 rfl
  exact e14_19 rfl
  exact e0_6 rfl
  exact e6_8 rfl
  exact e0_3 rfl
  exact e24_25 rfl
  exact e18_22 rfl
  exact e2_18 rfl
  exact e22_24 rfl
  exact e15_26 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e12_14 rfl
  exact e1_14 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_19 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  exact e1_3 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e17_23 rfl
  exact e6_23 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e0_16 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e4_24 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e22_24 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e7_26 rfl
  exact e1_26 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_21 rfl
  exact e15_24 rfl
  exact e15_26 rfl
  exact e7_24 rfl
  exact e3_7 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e18_25 rfl
  exact e16_25 rfl
  exact e24_25 rfl
  exact e18_22 rfl
  exact e2_18 rfl
  exact e22_24 rfl
  exact e4_16 rfl
  exact e3_4 rfl
  exact e16_23 rfl
  exact e0_6 rfl
  exact e0_14 rfl
  exact e6_8 rfl
  exact e9_19 rfl
  exact e14_19 rfl
  exact e1_10 rfl
  exact e20_21 rfl
  exact e2_21 rfl
  exact e10_20 rfl
  exact e11_12 rfl
  exact e8_12 rfl
  exact e8_9 rfl
  exact e11_17 rfl
  exact e2_17 rfl
