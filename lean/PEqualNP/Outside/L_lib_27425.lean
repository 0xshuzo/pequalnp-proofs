import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27425_aux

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

end PEqualNP.Outside.L_lib_27425_aux

open PEqualNP.Outside.L_lib_27425_aux in
theorem PEqualNP.Outside.L_lib_27425 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 11), (0, 25), (0, 32), (0, 33), (1, 4), (1, 9), (1, 21), (1, 24), (2, 4), (2, 10), (2, 12), (2, 21), (2, 31), (3, 6), (3, 19), (3, 20), (3, 22), (4, 19), (4, 20), (4, 22), (5, 26), (5, 27), (5, 28), (6, 7), (6, 11), (6, 18), (6, 30), (7, 8), (7, 28), (8, 11), (8, 18), (8, 25), (9, 27), (9, 28), (10, 14), (10, 19), (10, 23), (11, 13), (11, 15), (12, 26), (12, 30), (12, 31), (13, 17), (13, 18), (13, 26), (13, 29), (14, 28), (14, 31), (15, 26), (15, 27), (15, 32), (16, 28), (16, 29), (16, 34), (17, 26), (17, 28), (17, 29), (18, 20), (19, 34), (20, 29), (20, 34), (21, 27), (21, 32), (22, 24), (22, 30), (23, 28), (23, 34), (24, 28), (25, 28), (28, 30), (28, 33), (31, 32), (31, 33)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have e0_11 : col 0 ≠ col 11 := h (0, 11) (by simp)
  have e0_25 : col 0 ≠ col 25 := h (0, 25) (by simp)
  have e0_32 : col 0 ≠ col 32 := h (0, 32) (by simp)
  have e0_33 : col 0 ≠ col 33 := h (0, 33) (by simp)
  have e1_4 : col 1 ≠ col 4 := h (1, 4) (by simp)
  have e1_9 : col 1 ≠ col 9 := h (1, 9) (by simp)
  have e1_21 : col 1 ≠ col 21 := h (1, 21) (by simp)
  have e1_24 : col 1 ≠ col 24 := h (1, 24) (by simp)
  have e2_4 : col 2 ≠ col 4 := h (2, 4) (by simp)
  have e2_10 : col 2 ≠ col 10 := h (2, 10) (by simp)
  have e2_12 : col 2 ≠ col 12 := h (2, 12) (by simp)
  have e2_21 : col 2 ≠ col 21 := h (2, 21) (by simp)
  have e2_31 : col 2 ≠ col 31 := h (2, 31) (by simp)
  have e3_6 : col 3 ≠ col 6 := h (3, 6) (by simp)
  have e3_19 : col 3 ≠ col 19 := h (3, 19) (by simp)
  have e3_20 : col 3 ≠ col 20 := h (3, 20) (by simp)
  have e3_22 : col 3 ≠ col 22 := h (3, 22) (by simp)
  have e4_19 : col 4 ≠ col 19 := h (4, 19) (by simp)
  have e4_20 : col 4 ≠ col 20 := h (4, 20) (by simp)
  have e4_22 : col 4 ≠ col 22 := h (4, 22) (by simp)
  have e5_26 : col 5 ≠ col 26 := h (5, 26) (by simp)
  have e5_27 : col 5 ≠ col 27 := h (5, 27) (by simp)
  have e5_28 : col 5 ≠ col 28 := h (5, 28) (by simp)
  have e6_7 : col 6 ≠ col 7 := h (6, 7) (by simp)
  have e6_11 : col 6 ≠ col 11 := h (6, 11) (by simp)
  have e6_18 : col 6 ≠ col 18 := h (6, 18) (by simp)
  have e6_30 : col 6 ≠ col 30 := h (6, 30) (by simp)
  have e7_8 : col 7 ≠ col 8 := h (7, 8) (by simp)
  have e7_28 : col 7 ≠ col 28 := h (7, 28) (by simp)
  have e8_11 : col 8 ≠ col 11 := h (8, 11) (by simp)
  have e8_18 : col 8 ≠ col 18 := h (8, 18) (by simp)
  have e8_25 : col 8 ≠ col 25 := h (8, 25) (by simp)
  have e9_27 : col 9 ≠ col 27 := h (9, 27) (by simp)
  have e9_28 : col 9 ≠ col 28 := h (9, 28) (by simp)
  have e10_14 : col 10 ≠ col 14 := h (10, 14) (by simp)
  have e10_19 : col 10 ≠ col 19 := h (10, 19) (by simp)
  have e10_23 : col 10 ≠ col 23 := h (10, 23) (by simp)
  have e11_13 : col 11 ≠ col 13 := h (11, 13) (by simp)
  have e11_15 : col 11 ≠ col 15 := h (11, 15) (by simp)
  have e12_26 : col 12 ≠ col 26 := h (12, 26) (by simp)
  have e12_30 : col 12 ≠ col 30 := h (12, 30) (by simp)
  have e12_31 : col 12 ≠ col 31 := h (12, 31) (by simp)
  have e13_17 : col 13 ≠ col 17 := h (13, 17) (by simp)
  have e13_18 : col 13 ≠ col 18 := h (13, 18) (by simp)
  have e13_26 : col 13 ≠ col 26 := h (13, 26) (by simp)
  have e13_29 : col 13 ≠ col 29 := h (13, 29) (by simp)
  have e14_28 : col 14 ≠ col 28 := h (14, 28) (by simp)
  have e14_31 : col 14 ≠ col 31 := h (14, 31) (by simp)
  have e15_26 : col 15 ≠ col 26 := h (15, 26) (by simp)
  have e15_27 : col 15 ≠ col 27 := h (15, 27) (by simp)
  have e15_32 : col 15 ≠ col 32 := h (15, 32) (by simp)
  have e16_28 : col 16 ≠ col 28 := h (16, 28) (by simp)
  have e16_29 : col 16 ≠ col 29 := h (16, 29) (by simp)
  have e16_34 : col 16 ≠ col 34 := h (16, 34) (by simp)
  have e17_26 : col 17 ≠ col 26 := h (17, 26) (by simp)
  have e17_28 : col 17 ≠ col 28 := h (17, 28) (by simp)
  have e17_29 : col 17 ≠ col 29 := h (17, 29) (by simp)
  have e18_20 : col 18 ≠ col 20 := h (18, 20) (by simp)
  have e19_34 : col 19 ≠ col 34 := h (19, 34) (by simp)
  have e20_29 : col 20 ≠ col 29 := h (20, 29) (by simp)
  have e20_34 : col 20 ≠ col 34 := h (20, 34) (by simp)
  have e21_27 : col 21 ≠ col 27 := h (21, 27) (by simp)
  have e21_32 : col 21 ≠ col 32 := h (21, 32) (by simp)
  have e22_24 : col 22 ≠ col 24 := h (22, 24) (by simp)
  have e22_30 : col 22 ≠ col 30 := h (22, 30) (by simp)
  have e23_28 : col 23 ≠ col 28 := h (23, 28) (by simp)
  have e23_34 : col 23 ≠ col 34 := h (23, 34) (by simp)
  have e24_28 : col 24 ≠ col 28 := h (24, 28) (by simp)
  have e25_28 : col 25 ≠ col 28 := h (25, 28) (by simp)
  have e28_30 : col 28 ≠ col 30 := h (28, 30) (by simp)
  have e28_33 : col 28 ≠ col 33 := h (28, 33) (by simp)
  have e31_32 : col 31 ≠ col 32 := h (31, 32) (by simp)
  have e31_33 : col 31 ≠ col 33 := h (31, 33) (by simp)
  obtain ⟨σ, hσ, hU, hW⟩ := perm3 (col 17) (col 28) e17_28
  replace e0_11 : σ (col 0) ≠ σ (col 11) := fun h' => e0_11 (hσ h')
  replace e0_25 : σ (col 0) ≠ σ (col 25) := fun h' => e0_25 (hσ h')
  replace e0_32 : σ (col 0) ≠ σ (col 32) := fun h' => e0_32 (hσ h')
  replace e0_33 : σ (col 0) ≠ σ (col 33) := fun h' => e0_33 (hσ h')
  replace e1_4 : σ (col 1) ≠ σ (col 4) := fun h' => e1_4 (hσ h')
  replace e1_9 : σ (col 1) ≠ σ (col 9) := fun h' => e1_9 (hσ h')
  replace e1_21 : σ (col 1) ≠ σ (col 21) := fun h' => e1_21 (hσ h')
  replace e1_24 : σ (col 1) ≠ σ (col 24) := fun h' => e1_24 (hσ h')
  replace e2_4 : σ (col 2) ≠ σ (col 4) := fun h' => e2_4 (hσ h')
  replace e2_10 : σ (col 2) ≠ σ (col 10) := fun h' => e2_10 (hσ h')
  replace e2_12 : σ (col 2) ≠ σ (col 12) := fun h' => e2_12 (hσ h')
  replace e2_21 : σ (col 2) ≠ σ (col 21) := fun h' => e2_21 (hσ h')
  replace e2_31 : σ (col 2) ≠ σ (col 31) := fun h' => e2_31 (hσ h')
  replace e3_6 : σ (col 3) ≠ σ (col 6) := fun h' => e3_6 (hσ h')
  replace e3_19 : σ (col 3) ≠ σ (col 19) := fun h' => e3_19 (hσ h')
  replace e3_20 : σ (col 3) ≠ σ (col 20) := fun h' => e3_20 (hσ h')
  replace e3_22 : σ (col 3) ≠ σ (col 22) := fun h' => e3_22 (hσ h')
  replace e4_19 : σ (col 4) ≠ σ (col 19) := fun h' => e4_19 (hσ h')
  replace e4_20 : σ (col 4) ≠ σ (col 20) := fun h' => e4_20 (hσ h')
  replace e4_22 : σ (col 4) ≠ σ (col 22) := fun h' => e4_22 (hσ h')
  replace e5_26 : σ (col 5) ≠ σ (col 26) := fun h' => e5_26 (hσ h')
  replace e5_27 : σ (col 5) ≠ σ (col 27) := fun h' => e5_27 (hσ h')
  replace e5_28 : σ (col 5) ≠ σ (col 28) := fun h' => e5_28 (hσ h')
  replace e6_7 : σ (col 6) ≠ σ (col 7) := fun h' => e6_7 (hσ h')
  replace e6_11 : σ (col 6) ≠ σ (col 11) := fun h' => e6_11 (hσ h')
  replace e6_18 : σ (col 6) ≠ σ (col 18) := fun h' => e6_18 (hσ h')
  replace e6_30 : σ (col 6) ≠ σ (col 30) := fun h' => e6_30 (hσ h')
  replace e7_8 : σ (col 7) ≠ σ (col 8) := fun h' => e7_8 (hσ h')
  replace e7_28 : σ (col 7) ≠ σ (col 28) := fun h' => e7_28 (hσ h')
  replace e8_11 : σ (col 8) ≠ σ (col 11) := fun h' => e8_11 (hσ h')
  replace e8_18 : σ (col 8) ≠ σ (col 18) := fun h' => e8_18 (hσ h')
  replace e8_25 : σ (col 8) ≠ σ (col 25) := fun h' => e8_25 (hσ h')
  replace e9_27 : σ (col 9) ≠ σ (col 27) := fun h' => e9_27 (hσ h')
  replace e9_28 : σ (col 9) ≠ σ (col 28) := fun h' => e9_28 (hσ h')
  replace e10_14 : σ (col 10) ≠ σ (col 14) := fun h' => e10_14 (hσ h')
  replace e10_19 : σ (col 10) ≠ σ (col 19) := fun h' => e10_19 (hσ h')
  replace e10_23 : σ (col 10) ≠ σ (col 23) := fun h' => e10_23 (hσ h')
  replace e11_13 : σ (col 11) ≠ σ (col 13) := fun h' => e11_13 (hσ h')
  replace e11_15 : σ (col 11) ≠ σ (col 15) := fun h' => e11_15 (hσ h')
  replace e12_26 : σ (col 12) ≠ σ (col 26) := fun h' => e12_26 (hσ h')
  replace e12_30 : σ (col 12) ≠ σ (col 30) := fun h' => e12_30 (hσ h')
  replace e12_31 : σ (col 12) ≠ σ (col 31) := fun h' => e12_31 (hσ h')
  replace e13_17 : σ (col 13) ≠ σ (col 17) := fun h' => e13_17 (hσ h')
  replace e13_18 : σ (col 13) ≠ σ (col 18) := fun h' => e13_18 (hσ h')
  replace e13_26 : σ (col 13) ≠ σ (col 26) := fun h' => e13_26 (hσ h')
  replace e13_29 : σ (col 13) ≠ σ (col 29) := fun h' => e13_29 (hσ h')
  replace e14_28 : σ (col 14) ≠ σ (col 28) := fun h' => e14_28 (hσ h')
  replace e14_31 : σ (col 14) ≠ σ (col 31) := fun h' => e14_31 (hσ h')
  replace e15_26 : σ (col 15) ≠ σ (col 26) := fun h' => e15_26 (hσ h')
  replace e15_27 : σ (col 15) ≠ σ (col 27) := fun h' => e15_27 (hσ h')
  replace e15_32 : σ (col 15) ≠ σ (col 32) := fun h' => e15_32 (hσ h')
  replace e16_28 : σ (col 16) ≠ σ (col 28) := fun h' => e16_28 (hσ h')
  replace e16_29 : σ (col 16) ≠ σ (col 29) := fun h' => e16_29 (hσ h')
  replace e16_34 : σ (col 16) ≠ σ (col 34) := fun h' => e16_34 (hσ h')
  replace e17_26 : σ (col 17) ≠ σ (col 26) := fun h' => e17_26 (hσ h')
  replace e17_28 : σ (col 17) ≠ σ (col 28) := fun h' => e17_28 (hσ h')
  replace e17_29 : σ (col 17) ≠ σ (col 29) := fun h' => e17_29 (hσ h')
  replace e18_20 : σ (col 18) ≠ σ (col 20) := fun h' => e18_20 (hσ h')
  replace e19_34 : σ (col 19) ≠ σ (col 34) := fun h' => e19_34 (hσ h')
  replace e20_29 : σ (col 20) ≠ σ (col 29) := fun h' => e20_29 (hσ h')
  replace e20_34 : σ (col 20) ≠ σ (col 34) := fun h' => e20_34 (hσ h')
  replace e21_27 : σ (col 21) ≠ σ (col 27) := fun h' => e21_27 (hσ h')
  replace e21_32 : σ (col 21) ≠ σ (col 32) := fun h' => e21_32 (hσ h')
  replace e22_24 : σ (col 22) ≠ σ (col 24) := fun h' => e22_24 (hσ h')
  replace e22_30 : σ (col 22) ≠ σ (col 30) := fun h' => e22_30 (hσ h')
  replace e23_28 : σ (col 23) ≠ σ (col 28) := fun h' => e23_28 (hσ h')
  replace e23_34 : σ (col 23) ≠ σ (col 34) := fun h' => e23_34 (hσ h')
  replace e24_28 : σ (col 24) ≠ σ (col 28) := fun h' => e24_28 (hσ h')
  replace e25_28 : σ (col 25) ≠ σ (col 28) := fun h' => e25_28 (hσ h')
  replace e28_30 : σ (col 28) ≠ σ (col 30) := fun h' => e28_30 (hσ h')
  replace e28_33 : σ (col 28) ≠ σ (col 33) := fun h' => e28_33 (hσ h')
  replace e31_32 : σ (col 31) ≠ σ (col 32) := fun h' => e31_32 (hσ h')
  replace e31_33 : σ (col 31) ≠ σ (col 33) := fun h' => e31_33 (hσ h')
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
  generalize σ (col 27) = a27 at *
  generalize σ (col 28) = a28 at *
  generalize σ (col 29) = a29 at *
  generalize σ (col 30) = a30 at *
  generalize σ (col 31) = a31 at *
  generalize σ (col 32) = a32 at *
  generalize σ (col 33) = a33 at *
  generalize σ (col 34) = a34 at *
  clear h hσ
  subst hU
  subst hW
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_17 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e17_26 rfl
  exact e13_26 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e17_29 rfl
  exact e13_29 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e11_15 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e5_27 rfl
  exact e15_27 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_20 rfl
  exact e3_6 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e13_18 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_11 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_20 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_9 rfl
  exact e1_4 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e24_28 rfl
  exact e1_24 rfl
  exact e4_22 rfl
  exact e3_22 rfl
  exact e4_19 rfl
  exact e3_19 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_9 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact e2_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e12_31 rfl
  exact e2_31 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e21_32 rfl
  exact e15_32 rfl
  exact e31_32 rfl
  exact e2_12 rfl
  exact e12_26 rfl
  exact e2_4 rfl
  exact e1_21 rfl
  exact e21_27 rfl
  exact e1_4 rfl
  exact e8_18 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact e16_34 rfl
  exact e20_34 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e4_19 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_23 rfl
  exact e10_19 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact e2_4 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e12_31 rfl
  exact e2_31 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e21_32 rfl
  exact e15_32 rfl
  exact e31_32 rfl
  exact e2_21 rfl
  exact e21_27 rfl
  exact e2_12 rfl
  exact e12_26 rfl
  exact e2_10 rfl
  exact e19_34 rfl
  exact e4_20 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_9 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact e2_21 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_23 rfl
  exact e2_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e12_31 rfl
  exact e2_31 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e21_32 rfl
  exact e15_32 rfl
  exact e31_32 rfl
  exact e2_12 rfl
  exact e12_26 rfl
  exact e2_4 rfl
  exact e1_21 rfl
  exact e21_27 rfl
  exact e1_4 rfl
  exact e23_28 rfl
  exact e23_34 rfl
  exact e20_29 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_30 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact e16_34 rfl
  exact e20_34 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e3_19 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_23 rfl
  exact e10_19 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e2_4 rfl
  exact e4_19 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e2_31 rfl
  exact e12_31 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_9 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e2_21 rfl
  exact e1_21 rfl
  exact e21_27 rfl
  exact e1_4 rfl
  exact e2_12 rfl
  exact e2_10 rfl
  exact e23_28 rfl
  exact e23_34 rfl
  exact e7_28 rfl
  exact e6_7 rfl
  exact e19_34 rfl
  exact e12_26 rfl
  exact e28_30 rfl
  exact e6_30 rfl
  exact e3_20 rfl
  exact e3_6 rfl
  exact e20_29 rfl
  exact e13_18 rfl
  exact e6_18 rfl
  exact e9_28 rfl
  exact e9_27 rfl
  exact e15_26 rfl
  exact e11_13 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e6_18 rfl
  exact e13_18 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e6_30 rfl
  exact e28_30 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e6_7 rfl
  exact e7_28 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e24_28 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e1_9 rfl
  exact e9_28 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e5_27 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e1_21 rfl
  exact e21_27 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e2_12 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e2_31 rfl
  exact e12_31 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e15_32 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact e0_33 rfl
  exact e28_33 rfl
  exact e31_33 rfl
  exact e0_32 rfl
  exact e0_11 rfl
  exact e31_32 rfl
  exact e12_26 rfl
  exact e2_4 rfl
  exact e2_21 rfl
  exact e15_27 rfl
  exact e15_26 rfl
  exact e9_27 rfl
  exact e1_4 rfl
  exact e1_24 rfl
  exact e4_22 rfl
  exact e22_30 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e2_12 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e2_31 rfl
  exact e12_31 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_33 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_32 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e5_27 rfl
  exact e15_27 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_32 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e1_9 rfl
  exact e9_28 rfl
  exact e9_27 rfl
  exact e1_21 rfl
  exact e1_4 rfl
  exact e21_27 rfl
  exact e15_26 rfl
  exact e0_32 rfl
  exact e31_32 rfl
  exact e0_11 rfl
  exact e28_33 rfl
  exact e31_33 rfl
  exact e14_28 rfl
  exact e14_31 rfl
  exact e12_26 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e12_31 rfl
  exact e2_31 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_14 rfl
  exact e2_10 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_33 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_32 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_32 rfl
  exact e2_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e5_27 rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e15_26 rfl
  exact e0_32 rfl
  exact e31_32 rfl
  exact e0_11 rfl
  exact e28_33 rfl
  exact e31_33 rfl
  exact e23_28 rfl
  exact e10_23 rfl
  exact e14_28 rfl
  exact e14_31 rfl
  exact e2_12 rfl
  exact e12_26 rfl
  exact e2_4 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_6 rfl
  exact e3_20 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact e16_34 rfl
  exact e20_34 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e4_19 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_23 rfl
  exact e10_19 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact e2_4 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e12_31 rfl
  exact e2_31 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e4_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_33 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_32 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_32 rfl
  exact e2_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e5_27 rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e15_26 rfl
  exact e0_32 rfl
  exact e31_32 rfl
  exact e0_11 rfl
  exact e28_33 rfl
  exact e31_33 rfl
  exact e14_28 rfl
  exact e10_14 rfl
  exact e3_22 rfl
  exact e2_12 rfl
  exact e12_26 rfl
  exact e2_10 rfl
  exact e3_19 rfl
  exact e4_20 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e2_12 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e2_31 rfl
  exact e12_31 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_33 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_32 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e5_27 rfl
  exact e15_27 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_32 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e1_9 rfl
  exact e9_28 rfl
  exact e9_27 rfl
  exact e1_21 rfl
  exact e1_4 rfl
  exact e21_27 rfl
  exact e15_26 rfl
  exact e0_32 rfl
  exact e31_32 rfl
  exact e0_11 rfl
  exact e28_33 rfl
  exact e31_33 rfl
  exact e14_28 rfl
  exact e14_31 rfl
  exact e12_26 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_23 rfl
  exact e2_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e12_31 rfl
  exact e2_31 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_33 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_32 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_32 rfl
  exact e2_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e5_27 rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e15_26 rfl
  exact e0_32 rfl
  exact e31_32 rfl
  exact e0_11 rfl
  exact e28_33 rfl
  exact e31_33 rfl
  exact e14_28 rfl
  exact e10_14 rfl
  exact e2_12 rfl
  exact e12_26 rfl
  exact e2_4 rfl
  exact e23_28 rfl
  exact e23_34 rfl
  exact e18_20 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_20 rfl
  exact e3_6 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e13_18 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e22_30 rfl
  exact e28_30 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e24_28 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e1_9 rfl
  exact e9_28 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e5_27 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e1_21 rfl
  exact e21_27 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e2_12 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e2_31 rfl
  exact e12_31 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e15_32 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact e0_33 rfl
  exact e28_33 rfl
  exact e31_33 rfl
  exact e0_32 rfl
  exact e0_11 rfl
  exact e31_32 rfl
  exact e12_26 rfl
  exact e2_4 rfl
  exact e2_21 rfl
  exact e15_27 rfl
  exact e15_26 rfl
  exact e9_27 rfl
  exact e1_4 rfl
  exact e1_24 rfl
  exact e4_22 rfl
  exact e3_22 rfl
  exact e4_19 rfl
  exact e3_19 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e2_12 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e2_31 rfl
  exact e12_31 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_33 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_32 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e5_27 rfl
  exact e15_27 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_32 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e1_9 rfl
  exact e9_28 rfl
  exact e9_27 rfl
  exact e1_21 rfl
  exact e1_4 rfl
  exact e21_27 rfl
  exact e15_26 rfl
  exact e0_32 rfl
  exact e31_32 rfl
  exact e0_11 rfl
  exact e28_33 rfl
  exact e31_33 rfl
  exact e14_28 rfl
  exact e14_31 rfl
  exact e12_26 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e12_31 rfl
  exact e2_31 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e12_30 rfl
  exact e28_30 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_14 rfl
  exact e2_10 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_33 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_32 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_32 rfl
  exact e2_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e5_27 rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e15_26 rfl
  exact e0_32 rfl
  exact e31_32 rfl
  exact e0_11 rfl
  exact e28_33 rfl
  exact e31_33 rfl
  exact e23_28 rfl
  exact e10_23 rfl
  exact e14_28 rfl
  exact e14_31 rfl
  exact e2_12 rfl
  exact e12_26 rfl
  exact e2_4 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  exact e16_34 rfl
  exact e20_34 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e4_19 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_23 rfl
  exact e10_19 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact e2_4 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e12_31 rfl
  exact e2_31 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e12_30 rfl
  exact e28_30 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e4_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_33 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_32 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_32 rfl
  exact e2_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e5_27 rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e15_26 rfl
  exact e0_32 rfl
  exact e31_32 rfl
  exact e0_11 rfl
  exact e28_33 rfl
  exact e31_33 rfl
  exact e14_28 rfl
  exact e10_14 rfl
  exact e22_30 rfl
  exact e2_12 rfl
  exact e12_26 rfl
  exact e2_10 rfl
  exact e19_34 rfl
  exact e4_20 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e2_12 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e2_31 rfl
  exact e12_31 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_33 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_32 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e5_27 rfl
  exact e15_27 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_32 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e1_9 rfl
  exact e9_28 rfl
  exact e9_27 rfl
  exact e1_21 rfl
  exact e1_4 rfl
  exact e21_27 rfl
  exact e15_26 rfl
  exact e0_32 rfl
  exact e31_32 rfl
  exact e0_11 rfl
  exact e28_33 rfl
  exact e31_33 rfl
  exact e14_28 rfl
  exact e14_31 rfl
  exact e12_26 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_23 rfl
  exact e2_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e12_31 rfl
  exact e2_31 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e12_30 rfl
  exact e28_30 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_33 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_32 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_32 rfl
  exact e2_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e5_27 rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e15_26 rfl
  exact e0_32 rfl
  exact e31_32 rfl
  exact e0_11 rfl
  exact e28_33 rfl
  exact e31_33 rfl
  exact e14_28 rfl
  exact e10_14 rfl
  exact e2_12 rfl
  exact e12_26 rfl
  exact e2_4 rfl
  exact e23_28 rfl
  exact e23_34 rfl
  exact e20_29 rfl
  exact e6_11 rfl
  exact e16_28 rfl
  exact e16_29 rfl
  exact e5_28 rfl
  exact e5_26 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e17_26 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e17_29 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e11_15 rfl
  exact e15_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e20_29 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact e2_4 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_31 rfl
  exact e2_12 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e31_32 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_11 rfl
  exact e0_32 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact e31_33 rfl
  exact e28_33 rfl
  exact e0_33 rfl
  exact e15_32 rfl
  exact e28_30 rfl
  exact e12_30 rfl
  exact e2_31 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e12_30 rfl
  exact e28_30 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e3_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_14 rfl
  exact e2_10 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e3_19 rfl
  rcases fin3 a34 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e23_34 rfl
  exact e23_28 rfl
  exact e10_23 rfl
  exact e19_34 rfl
  exact e20_34 rfl
  exact e10_19 rfl
  exact e14_28 rfl
  exact e14_31 rfl
  exact e22_30 rfl
  exact e2_12 rfl
  exact e12_31 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e12_31 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e12_30 rfl
  exact e28_30 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e3_22 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_32 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_4 rfl
  exact e1_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e9_27 rfl
  exact e9_28 rfl
  exact e1_9 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  exact e2_21 rfl
  exact e31_32 rfl
  exact e15_32 rfl
  exact e22_30 rfl
  exact e2_31 rfl
  exact e12_26 rfl
  exact e2_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e3_19 rfl
  exact e4_19 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e3_22 rfl
  exact e4_22 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_30 rfl
  exact e12_26 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e2_31 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e2_10 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_24 rfl
  exact e1_4 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_32 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e9_27 rfl
  exact e9_28 rfl
  exact e1_9 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  exact e1_21 rfl
  exact e24_28 rfl
  exact e22_24 rfl
  exact e31_32 rfl
  exact e15_32 rfl
  exact e10_19 rfl
  exact e12_31 rfl
  exact e2_4 rfl
  exact e2_12 rfl
  exact e28_30 rfl
  exact e22_30 rfl
  exact e4_20 rfl
  exact e3_6 rfl
  exact e3_20 rfl
  exact e6_18 rfl
  exact e13_18 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_30 rfl
  exact e12_26 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e2_31 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e2_4 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_30 rfl
  exact e4_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_24 rfl
  exact e1_4 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_32 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e9_27 rfl
  exact e9_28 rfl
  exact e1_9 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  exact e1_21 rfl
  exact e24_28 rfl
  exact e22_24 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_30 rfl
  exact e3_22 rfl
  exact e4_22 rfl
  exact e3_6 rfl
  exact e20_29 rfl
  exact e4_20 rfl
  exact e31_32 rfl
  exact e15_32 rfl
  exact e12_31 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e31_32 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_11 rfl
  exact e0_32 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact e31_33 rfl
  exact e28_33 rfl
  exact e0_33 rfl
  exact e15_32 rfl
  exact e2_31 rfl
  exact e12_31 rfl
  exact e2_12 rfl
  exact e7_28 rfl
  exact e6_7 rfl
  exact e28_30 rfl
  exact e6_30 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e6_18 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e6_30 rfl
  exact e28_30 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e6_7 rfl
  exact e7_28 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e25_28 rfl
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a33 with rfl | rfl | rfl
  exact e0_33 rfl
  exact e28_33 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e12_31 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact e2_12 rfl
  exact e2_31 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e0_32 rfl
  exact e31_32 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e4_20 rfl
  exact e18_20 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e4_22 rfl
  exact e3_22 rfl
  exact e22_30 rfl
  exact e3_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e24_28 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e1_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  exact e21_27 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e1_9 rfl
  exact e9_28 rfl
  exact e9_27 rfl
  exact e21_32 rfl
  exact e1_4 rfl
  exact e1_24 rfl
  exact e4_22 rfl
  exact e22_30 rfl
  exact e2_4 rfl
  exact e15_26 rfl
  exact e15_32 rfl
  exact e31_33 rfl
  exact e0_11 rfl
  exact e0_25 rfl
  exact e8_18 rfl
  exact e7_8 rfl
  exact e12_26 rfl
  exact e12_30 rfl
  exact e13_18 rfl
  exact e6_11 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_30 rfl
  exact e12_26 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e7_8 rfl
  exact e8_11 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_25 rfl
  exact e0_11 rfl
  rcases fin3 a33 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e31_33 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_32 rfl
  exact e15_26 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e2_4 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_30 rfl
  exact e4_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_24 rfl
  exact e1_4 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_32 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e9_27 rfl
  exact e9_28 rfl
  exact e1_9 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  exact e1_21 rfl
  exact e24_28 rfl
  exact e22_24 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_30 rfl
  exact e3_22 rfl
  exact e4_22 rfl
  exact e3_6 rfl
  exact e20_29 rfl
  exact e4_20 rfl
  exact e31_32 rfl
  exact e0_32 rfl
  exact e2_31 rfl
  exact e2_12 rfl
  exact e12_31 rfl
  exact e28_33 rfl
  exact e0_33 rfl
  exact e25_28 rfl
  exact e8_25 rfl
  exact e7_28 rfl
  exact e6_7 rfl
  exact e28_30 rfl
  exact e6_30 rfl
  exact e11_13 rfl
  exact e13_29 rfl
  exact e13_26 rfl
