import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27399_aux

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

end PEqualNP.Outside.L_lib_27399_aux

open PEqualNP.Outside.L_lib_27399_aux in
theorem PEqualNP.Outside.L_lib_27399 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 14), (0, 26), (1, 5), (1, 16), (2, 9), (2, 29), (2, 30), (3, 4), (3, 12), (3, 27), (3, 28), (4, 10), (4, 14), (4, 32), (5, 17), (5, 24), (5, 25), (5, 26), (5, 31), (6, 9), (6, 11), (6, 15), (6, 30), (7, 8), (7, 15), (7, 21), (8, 17), (8, 20), (8, 25), (8, 32), (9, 13), (9, 23), (10, 11), (10, 27), (10, 30), (11, 12), (11, 21), (12, 15), (12, 19), (13, 15), (13, 18), (13, 21), (14, 16), (14, 30), (15, 27), (15, 31), (16, 17), (16, 32), (18, 19), (18, 20), (18, 23), (19, 21), (19, 28), (20, 22), (20, 28), (20, 31), (21, 27), (22, 23), (22, 24), (22, 25), (23, 29), (24, 29), (26, 29), (28, 32)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have e0_1 : col 0 ≠ col 1 := h (0, 1) (by simp)
  have e0_2 : col 0 ≠ col 2 := h (0, 2) (by simp)
  have e0_14 : col 0 ≠ col 14 := h (0, 14) (by simp)
  have e0_26 : col 0 ≠ col 26 := h (0, 26) (by simp)
  have e1_5 : col 1 ≠ col 5 := h (1, 5) (by simp)
  have e1_16 : col 1 ≠ col 16 := h (1, 16) (by simp)
  have e2_9 : col 2 ≠ col 9 := h (2, 9) (by simp)
  have e2_29 : col 2 ≠ col 29 := h (2, 29) (by simp)
  have e2_30 : col 2 ≠ col 30 := h (2, 30) (by simp)
  have e3_4 : col 3 ≠ col 4 := h (3, 4) (by simp)
  have e3_12 : col 3 ≠ col 12 := h (3, 12) (by simp)
  have e3_27 : col 3 ≠ col 27 := h (3, 27) (by simp)
  have e3_28 : col 3 ≠ col 28 := h (3, 28) (by simp)
  have e4_10 : col 4 ≠ col 10 := h (4, 10) (by simp)
  have e4_14 : col 4 ≠ col 14 := h (4, 14) (by simp)
  have e4_32 : col 4 ≠ col 32 := h (4, 32) (by simp)
  have e5_17 : col 5 ≠ col 17 := h (5, 17) (by simp)
  have e5_24 : col 5 ≠ col 24 := h (5, 24) (by simp)
  have e5_25 : col 5 ≠ col 25 := h (5, 25) (by simp)
  have e5_26 : col 5 ≠ col 26 := h (5, 26) (by simp)
  have e5_31 : col 5 ≠ col 31 := h (5, 31) (by simp)
  have e6_9 : col 6 ≠ col 9 := h (6, 9) (by simp)
  have e6_11 : col 6 ≠ col 11 := h (6, 11) (by simp)
  have e6_15 : col 6 ≠ col 15 := h (6, 15) (by simp)
  have e6_30 : col 6 ≠ col 30 := h (6, 30) (by simp)
  have e7_8 : col 7 ≠ col 8 := h (7, 8) (by simp)
  have e7_15 : col 7 ≠ col 15 := h (7, 15) (by simp)
  have e7_21 : col 7 ≠ col 21 := h (7, 21) (by simp)
  have e8_17 : col 8 ≠ col 17 := h (8, 17) (by simp)
  have e8_20 : col 8 ≠ col 20 := h (8, 20) (by simp)
  have e8_25 : col 8 ≠ col 25 := h (8, 25) (by simp)
  have e8_32 : col 8 ≠ col 32 := h (8, 32) (by simp)
  have e9_13 : col 9 ≠ col 13 := h (9, 13) (by simp)
  have e9_23 : col 9 ≠ col 23 := h (9, 23) (by simp)
  have e10_11 : col 10 ≠ col 11 := h (10, 11) (by simp)
  have e10_27 : col 10 ≠ col 27 := h (10, 27) (by simp)
  have e10_30 : col 10 ≠ col 30 := h (10, 30) (by simp)
  have e11_12 : col 11 ≠ col 12 := h (11, 12) (by simp)
  have e11_21 : col 11 ≠ col 21 := h (11, 21) (by simp)
  have e12_15 : col 12 ≠ col 15 := h (12, 15) (by simp)
  have e12_19 : col 12 ≠ col 19 := h (12, 19) (by simp)
  have e13_15 : col 13 ≠ col 15 := h (13, 15) (by simp)
  have e13_18 : col 13 ≠ col 18 := h (13, 18) (by simp)
  have e13_21 : col 13 ≠ col 21 := h (13, 21) (by simp)
  have e14_16 : col 14 ≠ col 16 := h (14, 16) (by simp)
  have e14_30 : col 14 ≠ col 30 := h (14, 30) (by simp)
  have e15_27 : col 15 ≠ col 27 := h (15, 27) (by simp)
  have e15_31 : col 15 ≠ col 31 := h (15, 31) (by simp)
  have e16_17 : col 16 ≠ col 17 := h (16, 17) (by simp)
  have e16_32 : col 16 ≠ col 32 := h (16, 32) (by simp)
  have e18_19 : col 18 ≠ col 19 := h (18, 19) (by simp)
  have e18_20 : col 18 ≠ col 20 := h (18, 20) (by simp)
  have e18_23 : col 18 ≠ col 23 := h (18, 23) (by simp)
  have e19_21 : col 19 ≠ col 21 := h (19, 21) (by simp)
  have e19_28 : col 19 ≠ col 28 := h (19, 28) (by simp)
  have e20_22 : col 20 ≠ col 22 := h (20, 22) (by simp)
  have e20_28 : col 20 ≠ col 28 := h (20, 28) (by simp)
  have e20_31 : col 20 ≠ col 31 := h (20, 31) (by simp)
  have e21_27 : col 21 ≠ col 27 := h (21, 27) (by simp)
  have e22_23 : col 22 ≠ col 23 := h (22, 23) (by simp)
  have e22_24 : col 22 ≠ col 24 := h (22, 24) (by simp)
  have e22_25 : col 22 ≠ col 25 := h (22, 25) (by simp)
  have e23_29 : col 23 ≠ col 29 := h (23, 29) (by simp)
  have e24_29 : col 24 ≠ col 29 := h (24, 29) (by simp)
  have e26_29 : col 26 ≠ col 29 := h (26, 29) (by simp)
  have e28_32 : col 28 ≠ col 32 := h (28, 32) (by simp)
  obtain ⟨σ, hσ, hU, hW⟩ := perm3 (col 1) (col 5) e1_5
  replace e0_1 : σ (col 0) ≠ σ (col 1) := fun h' => e0_1 (hσ h')
  replace e0_2 : σ (col 0) ≠ σ (col 2) := fun h' => e0_2 (hσ h')
  replace e0_14 : σ (col 0) ≠ σ (col 14) := fun h' => e0_14 (hσ h')
  replace e0_26 : σ (col 0) ≠ σ (col 26) := fun h' => e0_26 (hσ h')
  replace e1_5 : σ (col 1) ≠ σ (col 5) := fun h' => e1_5 (hσ h')
  replace e1_16 : σ (col 1) ≠ σ (col 16) := fun h' => e1_16 (hσ h')
  replace e2_9 : σ (col 2) ≠ σ (col 9) := fun h' => e2_9 (hσ h')
  replace e2_29 : σ (col 2) ≠ σ (col 29) := fun h' => e2_29 (hσ h')
  replace e2_30 : σ (col 2) ≠ σ (col 30) := fun h' => e2_30 (hσ h')
  replace e3_4 : σ (col 3) ≠ σ (col 4) := fun h' => e3_4 (hσ h')
  replace e3_12 : σ (col 3) ≠ σ (col 12) := fun h' => e3_12 (hσ h')
  replace e3_27 : σ (col 3) ≠ σ (col 27) := fun h' => e3_27 (hσ h')
  replace e3_28 : σ (col 3) ≠ σ (col 28) := fun h' => e3_28 (hσ h')
  replace e4_10 : σ (col 4) ≠ σ (col 10) := fun h' => e4_10 (hσ h')
  replace e4_14 : σ (col 4) ≠ σ (col 14) := fun h' => e4_14 (hσ h')
  replace e4_32 : σ (col 4) ≠ σ (col 32) := fun h' => e4_32 (hσ h')
  replace e5_17 : σ (col 5) ≠ σ (col 17) := fun h' => e5_17 (hσ h')
  replace e5_24 : σ (col 5) ≠ σ (col 24) := fun h' => e5_24 (hσ h')
  replace e5_25 : σ (col 5) ≠ σ (col 25) := fun h' => e5_25 (hσ h')
  replace e5_26 : σ (col 5) ≠ σ (col 26) := fun h' => e5_26 (hσ h')
  replace e5_31 : σ (col 5) ≠ σ (col 31) := fun h' => e5_31 (hσ h')
  replace e6_9 : σ (col 6) ≠ σ (col 9) := fun h' => e6_9 (hσ h')
  replace e6_11 : σ (col 6) ≠ σ (col 11) := fun h' => e6_11 (hσ h')
  replace e6_15 : σ (col 6) ≠ σ (col 15) := fun h' => e6_15 (hσ h')
  replace e6_30 : σ (col 6) ≠ σ (col 30) := fun h' => e6_30 (hσ h')
  replace e7_8 : σ (col 7) ≠ σ (col 8) := fun h' => e7_8 (hσ h')
  replace e7_15 : σ (col 7) ≠ σ (col 15) := fun h' => e7_15 (hσ h')
  replace e7_21 : σ (col 7) ≠ σ (col 21) := fun h' => e7_21 (hσ h')
  replace e8_17 : σ (col 8) ≠ σ (col 17) := fun h' => e8_17 (hσ h')
  replace e8_20 : σ (col 8) ≠ σ (col 20) := fun h' => e8_20 (hσ h')
  replace e8_25 : σ (col 8) ≠ σ (col 25) := fun h' => e8_25 (hσ h')
  replace e8_32 : σ (col 8) ≠ σ (col 32) := fun h' => e8_32 (hσ h')
  replace e9_13 : σ (col 9) ≠ σ (col 13) := fun h' => e9_13 (hσ h')
  replace e9_23 : σ (col 9) ≠ σ (col 23) := fun h' => e9_23 (hσ h')
  replace e10_11 : σ (col 10) ≠ σ (col 11) := fun h' => e10_11 (hσ h')
  replace e10_27 : σ (col 10) ≠ σ (col 27) := fun h' => e10_27 (hσ h')
  replace e10_30 : σ (col 10) ≠ σ (col 30) := fun h' => e10_30 (hσ h')
  replace e11_12 : σ (col 11) ≠ σ (col 12) := fun h' => e11_12 (hσ h')
  replace e11_21 : σ (col 11) ≠ σ (col 21) := fun h' => e11_21 (hσ h')
  replace e12_15 : σ (col 12) ≠ σ (col 15) := fun h' => e12_15 (hσ h')
  replace e12_19 : σ (col 12) ≠ σ (col 19) := fun h' => e12_19 (hσ h')
  replace e13_15 : σ (col 13) ≠ σ (col 15) := fun h' => e13_15 (hσ h')
  replace e13_18 : σ (col 13) ≠ σ (col 18) := fun h' => e13_18 (hσ h')
  replace e13_21 : σ (col 13) ≠ σ (col 21) := fun h' => e13_21 (hσ h')
  replace e14_16 : σ (col 14) ≠ σ (col 16) := fun h' => e14_16 (hσ h')
  replace e14_30 : σ (col 14) ≠ σ (col 30) := fun h' => e14_30 (hσ h')
  replace e15_27 : σ (col 15) ≠ σ (col 27) := fun h' => e15_27 (hσ h')
  replace e15_31 : σ (col 15) ≠ σ (col 31) := fun h' => e15_31 (hσ h')
  replace e16_17 : σ (col 16) ≠ σ (col 17) := fun h' => e16_17 (hσ h')
  replace e16_32 : σ (col 16) ≠ σ (col 32) := fun h' => e16_32 (hσ h')
  replace e18_19 : σ (col 18) ≠ σ (col 19) := fun h' => e18_19 (hσ h')
  replace e18_20 : σ (col 18) ≠ σ (col 20) := fun h' => e18_20 (hσ h')
  replace e18_23 : σ (col 18) ≠ σ (col 23) := fun h' => e18_23 (hσ h')
  replace e19_21 : σ (col 19) ≠ σ (col 21) := fun h' => e19_21 (hσ h')
  replace e19_28 : σ (col 19) ≠ σ (col 28) := fun h' => e19_28 (hσ h')
  replace e20_22 : σ (col 20) ≠ σ (col 22) := fun h' => e20_22 (hσ h')
  replace e20_28 : σ (col 20) ≠ σ (col 28) := fun h' => e20_28 (hσ h')
  replace e20_31 : σ (col 20) ≠ σ (col 31) := fun h' => e20_31 (hσ h')
  replace e21_27 : σ (col 21) ≠ σ (col 27) := fun h' => e21_27 (hσ h')
  replace e22_23 : σ (col 22) ≠ σ (col 23) := fun h' => e22_23 (hσ h')
  replace e22_24 : σ (col 22) ≠ σ (col 24) := fun h' => e22_24 (hσ h')
  replace e22_25 : σ (col 22) ≠ σ (col 25) := fun h' => e22_25 (hσ h')
  replace e23_29 : σ (col 23) ≠ σ (col 29) := fun h' => e23_29 (hσ h')
  replace e24_29 : σ (col 24) ≠ σ (col 29) := fun h' => e24_29 (hσ h')
  replace e26_29 : σ (col 26) ≠ σ (col 29) := fun h' => e26_29 (hσ h')
  replace e28_32 : σ (col 28) ≠ σ (col 32) := fun h' => e28_32 (hσ h')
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
  clear h hσ
  subst hU
  subst hW
  rcases fin3 a0 with rfl | rfl | rfl
  exact e0_1 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e2_9 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e6_15 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_13 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  exact e15_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_21 rfl
  exact e7_15 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e28_32 rfl
  exact e12_19 rfl
  exact e3_4 rfl
  exact e3_27 rfl
  exact e4_32 rfl
  exact e16_17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e18_19 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e3_27 rfl
  exact e11_12 rfl
  exact e12_19 rfl
  exact e13_18 rfl
  exact e8_20 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e12_19 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  exact e3_4 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e3_27 rfl
  exact e5_31 rfl
  exact e20_31 rfl
  exact e7_8 rfl
  exact e10_11 rfl
  exact e10_27 rfl
  exact e11_21 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e10_11 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e20_31 rfl
  exact e5_31 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e3_28 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e28_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e3_12 rfl
  exact e8_20 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e11_12 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e3_12 rfl
  exact e18_19 rfl
  exact e19_21 rfl
  exact e18_20 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e20_31 rfl
  exact e5_31 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e3_12 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e20_22 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e16_32 rfl
  exact e14_16 rfl
  exact e4_32 rfl
  exact e4_10 rfl
  exact e8_32 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e3_12 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e9_23 rfl
  exact e18_23 rfl
  exact e8_20 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_15 rfl
  exact e7_21 rfl
  exact e10_30 rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e9_13 rfl
  exact e13_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_13 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  exact e15_27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_21 rfl
  exact e7_15 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e14_30 rfl
  exact e10_27 rfl
  exact e3_4 rfl
  exact e4_32 rfl
  exact e16_17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e13_18 rfl
  exact e8_20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e14_30 rfl
  exact e10_27 rfl
  exact e3_4 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e7_8 rfl
  exact e3_27 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e19_21 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_28 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e9_13 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e9_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e24_29 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e5_25 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  exact e7_21 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e14_30 rfl
  exact e10_11 rfl
  exact e3_4 rfl
  exact e4_32 rfl
  exact e16_17 rfl
  exact e8_20 rfl
  exact e8_25 rfl
  exact e23_29 rfl
  exact e20_22 rfl
  exact e22_23 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  exact e7_21 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e14_30 rfl
  exact e10_11 rfl
  exact e3_4 rfl
  exact e4_32 rfl
  exact e16_17 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e14_30 rfl
  exact e10_11 rfl
  exact e3_4 rfl
  exact e4_32 rfl
  exact e8_20 rfl
  exact e5_31 rfl
  exact e20_31 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e14_30 rfl
  exact e4_10 rfl
  exact e3_4 rfl
  exact e10_11 rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e11_21 rfl
  exact e12_15 rfl
  exact e11_12 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_31 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_20 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_23 rfl
  exact e20_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e8_20 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  exact e11_21 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  exact e11_12 rfl
  exact e19_21 rfl
  exact e18_19 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e10_11 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  exact e3_27 rfl
  exact e21_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  exact e10_11 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e16_32 rfl
  exact e14_16 rfl
  exact e4_32 rfl
  exact e3_4 rfl
  exact e8_32 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  exact e11_21 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e5_25 rfl
  exact e22_25 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e9_23 rfl
  exact e18_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  exact e11_21 rfl
  exact e7_15 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  exact e11_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e10_30 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e4_10 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e3_12 rfl
  exact e11_12 rfl
  exact e3_4 rfl
  exact e0_14 rfl
  exact e14_30 rfl
  exact e10_11 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  exact e11_21 rfl
  exact e7_8 rfl
  exact e7_15 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e5_31 rfl
  exact e15_31 rfl
  exact e9_13 rfl
  exact e13_15 rfl
  exact e6_9 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_15 rfl
  exact e9_13 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e15_31 rfl
  exact e5_31 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  exact e7_8 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e18_19 rfl
  exact e12_19 rfl
  exact e6_11 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e10_30 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e10_27 rfl
  exact e11_21 rfl
  exact e6_11 rfl
  exact e7_21 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e18_19 rfl
  exact e12_19 rfl
  exact e6_11 rfl
  exact e7_21 rfl
  exact e13_21 rfl
  exact e7_8 rfl
  exact e13_18 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e9_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e24_29 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e5_25 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  exact e11_12 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_28 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  exact e10_11 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e10_27 rfl
  exact e3_4 rfl
  exact e4_32 rfl
  exact e3_12 rfl
  exact e6_11 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e10_30 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e10_27 rfl
  exact e11_21 rfl
  exact e6_11 rfl
  exact e13_21 rfl
  exact e20_28 rfl
  exact e28_32 rfl
  exact e16_17 rfl
  exact e8_20 rfl
  exact e8_25 rfl
  exact e23_29 rfl
  exact e20_22 rfl
  exact e22_23 rfl
  exact e18_20 rfl
  exact e13_18 rfl
  exact e20_31 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e15_27 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_13 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_21 rfl
  exact e7_15 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e28_32 rfl
  exact e12_19 rfl
  exact e3_4 rfl
  exact e3_27 rfl
  exact e4_32 rfl
  exact e16_17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e18_19 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e3_27 rfl
  exact e11_12 rfl
  exact e12_19 rfl
  exact e13_18 rfl
  exact e8_20 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e12_19 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  exact e3_4 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e3_27 rfl
  exact e5_31 rfl
  exact e20_31 rfl
  exact e7_8 rfl
  exact e11_21 rfl
  exact e21_27 rfl
  exact e6_11 rfl
  exact e10_30 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_27 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  exact e12_15 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e3_28 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e28_32 rfl
  exact e19_21 rfl
  exact e12_19 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  exact e3_12 rfl
  exact e11_21 rfl
  exact e10_11 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e20_31 rfl
  exact e5_31 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e3_28 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e28_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e19_21 rfl
  exact e10_11 rfl
  exact e12_15 rfl
  exact e3_12 rfl
  exact e8_20 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e12_15 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e3_12 rfl
  exact e18_19 rfl
  exact e19_21 rfl
  exact e18_20 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e20_31 rfl
  exact e5_31 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e19_21 rfl
  exact e10_11 rfl
  exact e12_15 rfl
  exact e3_12 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e20_22 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e16_32 rfl
  exact e14_16 rfl
  exact e4_32 rfl
  exact e4_10 rfl
  exact e8_32 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e18_19 rfl
  exact e10_11 rfl
  exact e12_15 rfl
  exact e3_12 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e9_23 rfl
  exact e18_23 rfl
  exact e8_20 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_15 rfl
  exact e7_21 rfl
  exact e9_13 rfl
  exact e13_21 rfl
  exact e15_27 rfl
  exact e10_27 rfl
  exact e6_15 rfl
  exact e6_30 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e6_15 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  exact e11_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e19_21 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e3_28 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e14_30 rfl
  exact e4_10 rfl
  exact e3_4 rfl
  exact e10_11 rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e19_28 rfl
  exact e18_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_23 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  exact e7_21 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e5_25 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e14_30 rfl
  exact e10_11 rfl
  exact e3_4 rfl
  exact e4_32 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e14_30 rfl
  exact e4_10 rfl
  exact e4_32 rfl
  exact e10_11 rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e16_17 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e14_30 rfl
  exact e10_11 rfl
  exact e3_4 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e14_30 rfl
  exact e4_10 rfl
  exact e3_4 rfl
  exact e10_11 rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e8_20 rfl
  exact e5_31 rfl
  exact e20_31 rfl
  exact e20_22 rfl
  exact e18_23 rfl
  exact e9_23 rfl
  exact e18_19 rfl
  exact e12_15 rfl
  exact e11_12 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e10_11 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e20_31 rfl
  exact e5_31 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e3_28 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e28_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e3_12 rfl
  exact e8_20 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e11_12 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e3_12 rfl
  exact e18_19 rfl
  exact e19_21 rfl
  exact e18_20 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e20_31 rfl
  exact e5_31 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e3_12 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e20_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e16_32 rfl
  exact e14_16 rfl
  exact e4_32 rfl
  exact e4_10 rfl
  exact e8_32 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e3_12 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e8_20 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_15 rfl
  exact e7_21 rfl
  exact e10_30 rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e11_21 rfl
  exact e13_15 rfl
  exact e9_13 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_31 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e5_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e22_23 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e5_24 rfl
  exact e24_29 rfl
  exact e9_23 rfl
  exact e20_22 rfl
  exact e22_25 rfl
  exact e20_28 rfl
  exact e28_32 rfl
  exact e16_17 rfl
  exact e7_15 rfl
  exact e8_20 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e20_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e3_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  exact e10_27 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e16_32 rfl
  exact e14_16 rfl
  exact e4_32 rfl
  exact e3_4 rfl
  exact e8_32 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e15_27 rfl
  exact e9_13 rfl
  exact e11_21 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e10_11 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  exact e3_27 rfl
  exact e21_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  exact e10_11 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e16_32 rfl
  exact e14_16 rfl
  exact e4_32 rfl
  exact e3_4 rfl
  exact e8_32 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_21 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e11_12 rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e3_4 rfl
  exact e7_8 rfl
  exact e10_27 rfl
  exact e10_11 rfl
  exact e15_27 rfl
  exact e9_13 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  exact e11_12 rfl
  exact e19_21 rfl
  exact e18_19 rfl
  exact e13_21 rfl
  exact e9_13 rfl
  exact e11_21 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e5_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e5_24 rfl
  exact e24_29 rfl
  exact e15_27 rfl
  exact e22_23 rfl
  exact e22_25 rfl
  exact e9_23 rfl
  exact e13_18 rfl
  exact e18_20 rfl
  exact e9_13 rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e5_24 rfl
  exact e24_29 rfl
  exact e19_28 rfl
  exact e28_32 rfl
  exact e22_23 rfl
  exact e22_25 rfl
  exact e9_23 rfl
  exact e9_13 rfl
  exact e18_19 rfl
  exact e18_20 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  exact e11_21 rfl
  exact e16_17 rfl
  exact e7_15 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  exact e11_21 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_23 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e10_30 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e4_10 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e3_12 rfl
  exact e11_12 rfl
  exact e3_4 rfl
  exact e0_14 rfl
  exact e14_30 rfl
  exact e10_11 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  exact e20_22 rfl
  exact e18_23 rfl
  exact e9_23 rfl
  exact e18_20 rfl
  exact e13_21 rfl
  exact e9_13 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e5_24 rfl
  exact e24_29 rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e22_23 rfl
  exact e20_22 rfl
  exact e9_23 rfl
  exact e9_13 rfl
  exact e18_19 rfl
  exact e18_20 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  exact e11_21 rfl
  exact e7_8 rfl
  exact e7_15 rfl
  exact e8_20 rfl
  exact e5_31 rfl
  exact e15_31 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e6_30 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_15 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e15_31 rfl
  exact e5_31 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e13_18 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  exact e7_8 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e13_21 rfl
  exact e7_21 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  exact e10_27 rfl
  exact e21_27 rfl
  exact e10_30 rfl
  exact e6_11 rfl
  exact e11_21 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_8 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e6_11 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e3_4 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e20_22 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e5_25 rfl
  exact e22_25 rfl
  exact e5_24 rfl
  exact e24_29 rfl
  exact e3_27 rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e9_23 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e13_21 rfl
  exact e11_21 rfl
  exact e4_10 rfl
  exact e10_30 rfl
  exact e4_32 rfl
  exact e16_17 rfl
  exact e8_20 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e20_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e3_12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e3_4 rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e9_23 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  exact e10_27 rfl
  exact e21_27 rfl
  exact e10_30 rfl
  exact e6_11 rfl
  exact e11_21 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_8 rfl
  exact e20_31 rfl
  exact e9_13 rfl
  exact e6_15 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_31 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e6_11 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e3_27 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e5_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e22_23 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e5_24 rfl
  exact e24_29 rfl
  exact e9_23 rfl
  exact e20_22 rfl
  exact e22_25 rfl
  exact e20_28 rfl
  exact e28_32 rfl
  exact e15_27 rfl
  exact e9_13 rfl
  exact e7_21 rfl
  exact e11_21 rfl
  exact e4_10 rfl
  exact e10_30 rfl
  exact e4_32 rfl
  exact e16_17 rfl
  exact e7_15 rfl
  exact e8_20 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e20_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e6_11 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e20_28 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  exact e19_28 rfl
  exact e11_12 rfl
  exact e3_27 rfl
  exact e3_28 rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e9_13 rfl
  exact e21_27 rfl
  exact e11_21 rfl
  exact e15_27 rfl
  exact e4_10 rfl
  exact e10_30 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e11_12 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e9_13 rfl
  exact e21_27 rfl
  exact e11_21 rfl
  exact e10_27 rfl
  exact e4_10 rfl
  exact e15_27 rfl
  exact e12_15 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_12 rfl
  exact e6_11 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e19_21 rfl
  exact e18_19 rfl
  exact e13_21 rfl
  exact e9_13 rfl
  exact e10_11 rfl
  exact e11_21 rfl
  exact e3_27 rfl
  exact e15_27 rfl
  exact e3_12 rfl
  exact e12_15 rfl
  exact e3_4 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e6_11 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e5_24 rfl
  exact e24_29 rfl
  exact e15_27 rfl
  exact e22_23 rfl
  exact e20_22 rfl
  exact e9_23 rfl
  exact e13_18 rfl
  exact e18_20 rfl
  exact e9_13 rfl
  exact e7_21 rfl
  exact e11_21 rfl
  exact e4_10 rfl
  exact e10_30 rfl
  exact e4_32 rfl
  exact e16_17 rfl
  exact e7_15 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e7_21 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_23 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e4_10 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_12 rfl
  exact e10_11 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e3_12 rfl
  exact e12_15 rfl
  exact e3_4 rfl
  exact e10_30 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  exact e20_22 rfl
  exact e18_23 rfl
  exact e9_23 rfl
  exact e18_20 rfl
  exact e13_21 rfl
  exact e9_13 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e4_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e10_27 rfl
  exact e21_27 rfl
  exact e3_12 rfl
  exact e3_4 rfl
  exact e12_15 rfl
  exact e10_30 rfl
  exact e6_11 rfl
  exact e11_21 rfl
  exact e7_8 rfl
  exact e7_15 rfl
  exact e8_20 rfl
  exact e5_31 rfl
  exact e15_31 rfl
  exact e0_14 rfl
  exact e14_30 rfl
  exact e6_9 rfl
  exact e0_2 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_9 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e15_31 rfl
  exact e5_31 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  exact e7_8 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e6_11 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_30 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_4 rfl
  exact e3_12 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  exact e10_27 rfl
  exact e3_27 rfl
  exact e11_12 rfl
  exact e4_10 rfl
  exact e4_14 rfl
  exact e10_11 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e9_13 rfl
  exact e13_21 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e9_23 rfl
  exact e18_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e20_22 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  exact e21_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_30 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_4 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  exact e3_12 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e3_28 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e28_32 rfl
  exact e18_19 rfl
  exact e12_19 rfl
  exact e10_11 rfl
  exact e11_12 rfl
  exact e3_27 rfl
  exact e4_10 rfl
  exact e4_14 rfl
  exact e10_27 rfl
  exact e22_23 rfl
  exact e13_18 rfl
  exact e7_21 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_32 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_30 rfl
  exact e4_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e21_27 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e9_13 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e13_18 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e9_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e20_22 rfl
  exact e22_23 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_29 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e23_29 rfl
  exact e2_29 rfl
  exact e18_23 rfl
  exact e13_21 rfl
  exact e10_27 rfl
  exact e6_11 rfl
  exact e10_11 rfl
  exact e4_14 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e16_17 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e5_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e5_24 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_28 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  exact e3_12 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_28 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e19_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  exact e3_27 rfl
  exact e21_27 rfl
  exact e12_19 rfl
  exact e6_11 rfl
  exact e11_12 rfl
  exact e3_4 rfl
  exact e4_32 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e12_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_30 rfl
  exact e10_27 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e11_12 rfl
  exact e10_11 rfl
  exact e21_27 rfl
  exact e19_21 rfl
  exact e3_27 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e3_12 rfl
  exact e20_22 rfl
  exact e22_25 rfl
  exact e20_28 rfl
  exact e28_32 rfl
  exact e8_20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_32 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_30 rfl
  exact e4_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e21_27 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e9_13 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e20_28 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e20_22 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e9_23 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_29 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e23_29 rfl
  exact e2_29 rfl
  exact e22_23 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e16_17 rfl
  exact e8_17 rfl
  exact e7_8 rfl
  exact e3_27 rfl
  exact e3_28 rfl
  exact e13_21 rfl
  exact e10_27 rfl
  exact e6_11 rfl
  exact e10_11 rfl
  exact e4_14 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e20_31 rfl
  exact e6_15 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e9_13 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_31 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e16_17 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e5_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e5_24 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e6_11 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_30 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  exact e10_27 rfl
  exact e15_27 rfl
  exact e10_11 rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e12_19 rfl
  exact e19_21 rfl
  exact e12_15 rfl
  exact e6_11 rfl
  exact e11_21 rfl
  exact e20_22 rfl
  exact e22_25 rfl
  exact e7_15 rfl
  exact e20_28 rfl
  exact e28_32 rfl
  exact e8_20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_32 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_30 rfl
  exact e4_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e13_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e18_20 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e9_23 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e20_28 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_29 rfl
  exact e5_24 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e20_22 rfl
  exact e22_24 rfl
  exact e16_17 rfl
  exact e8_17 rfl
  exact e23_29 rfl
  exact e2_29 rfl
  exact e10_27 rfl
  exact e3_4 rfl
  exact e3_28 rfl
  exact e18_23 rfl
  exact e12_19 rfl
  exact e19_21 rfl
  exact e12_15 rfl
  exact e6_11 rfl
  exact e10_11 rfl
  exact e4_14 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e16_17 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e5_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e6_11 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_30 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  exact e10_27 rfl
  exact e15_27 rfl
  exact e10_11 rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e12_19 rfl
  exact e19_21 rfl
  exact e12_15 rfl
  exact e6_11 rfl
  exact e11_21 rfl
  exact e7_15 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e7_21 rfl
  exact e13_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e12_19 rfl
  exact e19_21 rfl
  exact e12_15 rfl
  exact e6_11 rfl
  exact e11_21 rfl
  exact e7_8 rfl
  exact e7_15 rfl
  exact e8_20 rfl
  exact e13_18 rfl
  exact e18_20 rfl
  exact e5_31 rfl
  exact e15_31 rfl
  exact e13_15 rfl
  exact e14_16 rfl
  exact e6_30 rfl
  exact e2_30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e15_31 rfl
  exact e5_31 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  exact e7_8 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e18_19 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e9_13 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e9_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e20_22 rfl
  exact e22_23 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e19_28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_29 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e23_29 rfl
  exact e2_29 rfl
  exact e18_23 rfl
  exact e13_18 rfl
  exact e12_19 rfl
  exact e6_11 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e9_13 rfl
  exact e13_21 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e9_23 rfl
  exact e18_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e20_22 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  exact e21_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e0_14 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_4 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  exact e3_12 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e3_28 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e28_32 rfl
  exact e18_19 rfl
  exact e12_19 rfl
  exact e14_16 rfl
  exact e3_27 rfl
  exact e4_10 rfl
  exact e4_14 rfl
  exact e10_30 rfl
  exact e2_30 rfl
  exact e10_27 rfl
  exact e22_23 rfl
  exact e13_18 rfl
  exact e11_21 rfl
  exact e6_11 rfl
  exact e7_21 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e18_19 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e9_13 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e9_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e22_23 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e19_28 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_29 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e23_29 rfl
  exact e2_29 rfl
  exact e18_23 rfl
  exact e13_18 rfl
  exact e12_19 rfl
  exact e6_11 rfl
  exact e7_21 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e9_13 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e13_18 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e9_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e22_23 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_29 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e23_29 rfl
  exact e2_29 rfl
  exact e21_27 rfl
  exact e18_23 rfl
  exact e13_21 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_8 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e5_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e5_24 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_28 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  exact e3_12 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_28 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  exact e3_27 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e10_11 rfl
  exact e11_12 rfl
  exact e10_27 rfl
  exact e19_21 rfl
  exact e21_27 rfl
  exact e12_19 rfl
  exact e3_4 rfl
  exact e4_32 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e12_19 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e6_11 rfl
  exact e3_12 rfl
  exact e20_22 rfl
  exact e22_25 rfl
  exact e20_28 rfl
  exact e28_32 rfl
  exact e16_17 rfl
  exact e8_20 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e20_22 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e9_23 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e24_29 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e23_29 rfl
  exact e2_29 rfl
  exact e22_23 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_8 rfl
  exact e20_31 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e9_13 rfl
  exact e13_15 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  exact e15_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e10_30 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_21 rfl
  exact e7_15 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e28_32 rfl
  exact e12_19 rfl
  exact e3_4 rfl
  exact e3_27 rfl
  exact e4_32 rfl
  exact e16_17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e18_19 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e3_27 rfl
  exact e11_12 rfl
  exact e12_19 rfl
  exact e13_18 rfl
  exact e8_20 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e12_19 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  exact e3_4 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e3_27 rfl
  exact e5_31 rfl
  exact e20_31 rfl
  exact e7_8 rfl
  exact e2_30 rfl
  exact e10_11 rfl
  exact e10_27 rfl
  exact e6_11 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  exact e12_15 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e9_23 rfl
  exact e18_23 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e20_22 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e20_31 rfl
  exact e5_31 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e21_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e2_30 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e10_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e3_28 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e3_4 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e2_30 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e4_10 rfl
  exact e8_32 rfl
  exact e28_32 rfl
  exact e3_12 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e21_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e2_30 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e10_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e3_28 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e2_30 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e4_10 rfl
  exact e3_12 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_21 rfl
  exact e7_8 rfl
  exact e22_23 rfl
  exact e18_20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e21_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e2_30 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e10_27 rfl
  exact e3_28 rfl
  exact e3_12 rfl
  exact e20_28 rfl
  exact e13_18 rfl
  exact e19_21 rfl
  exact e12_19 rfl
  exact e11_21 rfl
  exact e6_11 rfl
  exact e13_21 rfl
  exact e6_15 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e6_30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e6_15 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e15_27 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_13 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_21 rfl
  exact e7_15 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e12_15 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e28_32 rfl
  exact e12_19 rfl
  exact e11_12 rfl
  exact e3_4 rfl
  exact e3_27 rfl
  exact e4_32 rfl
  exact e16_17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e18_19 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e3_27 rfl
  exact e12_15 rfl
  exact e12_19 rfl
  exact e13_18 rfl
  exact e8_20 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e12_15 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e12_19 rfl
  exact e11_12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  exact e3_4 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e3_27 rfl
  exact e5_31 rfl
  exact e20_31 rfl
  exact e7_8 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e11_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  exact e3_4 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e19_21 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e16_32 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e8_32 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_28 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e9_13 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e9_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e20_22 rfl
  exact e22_23 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e8_20 rfl
  exact e5_17 rfl
  exact e16_17 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e3_27 rfl
  exact e12_15 rfl
  exact e11_12 rfl
  exact e21_27 rfl
  exact e10_30 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_27 rfl
  exact e11_21 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e20_31 rfl
  exact e5_31 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e3_28 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e28_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e3_12 rfl
  exact e8_20 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e11_12 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e3_12 rfl
  exact e18_19 rfl
  exact e19_21 rfl
  exact e18_20 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e20_31 rfl
  exact e5_31 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e3_12 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e20_22 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e16_32 rfl
  exact e14_16 rfl
  exact e4_32 rfl
  exact e4_10 rfl
  exact e8_32 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e3_12 rfl
  exact e24_29 rfl
  exact e22_24 rfl
  exact e2_29 rfl
  exact e9_23 rfl
  exact e18_23 rfl
  exact e8_20 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_15 rfl
  exact e7_21 rfl
  exact e9_13 rfl
  exact e13_21 rfl
  exact e15_27 rfl
  exact e10_27 rfl
  exact e10_11 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_31 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_20 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_23 rfl
  exact e20_22 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e8_20 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  exact e11_21 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  exact e10_30 rfl
  exact e10_11 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e10_11 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  exact e3_27 rfl
  exact e21_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  exact e10_11 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e16_32 rfl
  exact e14_16 rfl
  exact e4_32 rfl
  exact e3_4 rfl
  exact e8_32 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  exact e11_21 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e5_25 rfl
  exact e22_25 rfl
  exact e24_29 rfl
  exact e22_24 rfl
  exact e2_29 rfl
  exact e9_23 rfl
  exact e18_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  exact e11_21 rfl
  exact e7_15 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  exact e11_21 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  exact e10_30 rfl
  exact e10_11 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  exact e11_21 rfl
  exact e7_8 rfl
  exact e7_15 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e5_31 rfl
  exact e15_31 rfl
  exact e9_13 rfl
  exact e13_15 rfl
  exact e2_30 rfl
  exact e6_9 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_15 rfl
  exact e9_13 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e15_31 rfl
  exact e5_31 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  exact e7_8 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e18_19 rfl
  exact e12_19 rfl
  exact e6_11 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  exact e21_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e0_14 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_4 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  exact e3_12 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e3_28 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e28_32 rfl
  exact e18_19 rfl
  exact e12_19 rfl
  exact e14_16 rfl
  exact e3_27 rfl
  exact e4_10 rfl
  exact e4_14 rfl
  exact e10_30 rfl
  exact e2_30 rfl
  exact e10_27 rfl
  exact e11_21 rfl
  exact e6_11 rfl
  exact e7_21 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e18_19 rfl
  exact e12_19 rfl
  exact e6_11 rfl
  exact e7_21 rfl
  exact e13_21 rfl
  exact e7_8 rfl
  exact e13_18 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e9_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e5_24 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e5_25 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  exact e11_12 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_28 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  exact e10_11 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e10_27 rfl
  exact e3_4 rfl
  exact e4_32 rfl
  exact e3_12 rfl
  exact e6_11 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e19_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e3_12 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e12_19 rfl
  exact e11_21 rfl
  exact e6_11 rfl
  exact e13_21 rfl
  exact e20_28 rfl
  exact e28_32 rfl
  exact e16_17 rfl
  exact e8_20 rfl
  exact e8_25 rfl
  exact e20_22 rfl
  exact e22_23 rfl
  exact e18_20 rfl
  exact e13_18 rfl
  exact e20_31 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  exact e12_15 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e21_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e2_30 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e10_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e3_28 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e20_31 rfl
  exact e5_31 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e3_4 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e2_30 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e4_10 rfl
  exact e8_32 rfl
  exact e28_32 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e2_30 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e4_10 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_21 rfl
  exact e7_8 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e18_20 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_23 rfl
  exact e20_22 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e8_20 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e2_30 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e4_10 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_21 rfl
  exact e7_8 rfl
  exact e5_25 rfl
  exact e22_25 rfl
  exact e24_29 rfl
  exact e22_24 rfl
  exact e2_29 rfl
  exact e9_23 rfl
  exact e18_23 rfl
  exact e9_13 rfl
  exact e13_18 rfl
  exact e20_28 rfl
  exact e3_12 rfl
  exact e19_21 rfl
  exact e12_19 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e3_28 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e3_4 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e2_30 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e4_10 rfl
  exact e8_32 rfl
  exact e28_32 rfl
  exact e8_20 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e18_19 rfl
  exact e12_19 rfl
  exact e18_20 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e3_28 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e20_31 rfl
  exact e5_31 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e2_30 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e4_10 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e20_22 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e2_30 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e4_10 rfl
  exact e24_29 rfl
  exact e22_24 rfl
  exact e2_29 rfl
  exact e9_23 rfl
  exact e18_23 rfl
  exact e8_20 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_15 rfl
  exact e7_21 rfl
  exact e3_12 rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e9_13 rfl
  exact e13_21 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_13 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  exact e15_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e10_30 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_21 rfl
  exact e7_15 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e28_32 rfl
  exact e12_19 rfl
  exact e3_4 rfl
  exact e3_27 rfl
  exact e4_32 rfl
  exact e16_17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e18_19 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e3_27 rfl
  exact e11_12 rfl
  exact e12_19 rfl
  exact e13_18 rfl
  exact e8_20 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e12_19 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  exact e3_4 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e0_14 rfl
  exact e4_14 rfl
  exact e3_27 rfl
  exact e5_31 rfl
  exact e20_31 rfl
  exact e7_8 rfl
  exact e2_30 rfl
  exact e10_11 rfl
  exact e10_27 rfl
  exact e11_21 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e10_11 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e20_31 rfl
  exact e5_31 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e3_28 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e28_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e3_12 rfl
  exact e8_20 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e11_12 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e3_12 rfl
  exact e18_19 rfl
  exact e19_21 rfl
  exact e18_20 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e20_31 rfl
  exact e5_31 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e3_12 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e20_22 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e16_32 rfl
  exact e8_32 rfl
  exact e14_16 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e16_32 rfl
  exact e14_16 rfl
  exact e4_32 rfl
  exact e4_10 rfl
  exact e8_32 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e3_12 rfl
  exact e24_29 rfl
  exact e22_24 rfl
  exact e2_29 rfl
  exact e9_23 rfl
  exact e18_23 rfl
  exact e8_20 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_15 rfl
  exact e7_21 rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e9_13 rfl
  exact e13_21 rfl
  exact e6_11 rfl
  exact e6_15 rfl
  exact e2_9 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e2_9 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e6_15 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_13 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  exact e15_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_21 rfl
  exact e7_15 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e28_32 rfl
  exact e12_19 rfl
  exact e3_4 rfl
  exact e3_27 rfl
  exact e4_32 rfl
  exact e14_16 rfl
  exact e0_14 rfl
  exact e16_17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e18_19 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e3_27 rfl
  exact e11_12 rfl
  exact e12_19 rfl
  exact e13_18 rfl
  exact e8_20 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e12_19 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  exact e3_4 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e3_27 rfl
  exact e5_31 rfl
  exact e20_31 rfl
  exact e7_8 rfl
  exact e10_11 rfl
  exact e10_27 rfl
  exact e11_21 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e10_11 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e3_4 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_19 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_28 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_23 rfl
  exact e20_22 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e4_32 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  exact e7_15 rfl
  exact e7_21 rfl
  exact e8_20 rfl
  exact e8_32 rfl
  exact e18_20 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e9_23 rfl
  exact e18_23 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e3_12 rfl
  exact e4_10 rfl
  exact e14_30 rfl
  exact e0_14 rfl
  exact e10_30 rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e9_13 rfl
  exact e13_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_13 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  exact e15_27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_21 rfl
  exact e7_15 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e3_4 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  exact e4_32 rfl
  exact e14_16 rfl
  exact e0_14 rfl
  exact e16_17 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e13_18 rfl
  exact e8_20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e10_27 rfl
  exact e3_4 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e7_8 rfl
  exact e3_27 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e19_21 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_28 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e9_13 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e9_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e24_29 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e5_25 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  exact e7_21 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e3_4 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  exact e4_32 rfl
  exact e14_16 rfl
  exact e0_14 rfl
  exact e16_17 rfl
  exact e8_20 rfl
  exact e8_25 rfl
  exact e23_29 rfl
  exact e20_22 rfl
  exact e22_23 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  exact e7_21 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e3_4 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  exact e4_32 rfl
  exact e14_16 rfl
  exact e0_14 rfl
  exact e16_17 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e10_11 rfl
  exact e3_4 rfl
  exact e4_32 rfl
  exact e8_20 rfl
  exact e5_31 rfl
  exact e20_31 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e10_30 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e8_32 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_28 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e9_13 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e9_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e20_22 rfl
  exact e22_23 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e8_20 rfl
  exact e5_17 rfl
  exact e16_17 rfl
  exact e28_32 rfl
  exact e19_28 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e3_4 rfl
  exact e10_11 rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e11_21 rfl
  exact e12_15 rfl
  exact e11_12 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_31 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_20 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_23 rfl
  exact e20_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e8_20 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  exact e11_21 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  exact e11_12 rfl
  exact e19_21 rfl
  exact e18_19 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e10_11 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e0_14 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  exact e3_27 rfl
  exact e21_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  exact e10_11 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e0_14 rfl
  exact e4_32 rfl
  exact e3_4 rfl
  exact e8_32 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  exact e11_21 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e5_25 rfl
  exact e22_25 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e9_23 rfl
  exact e18_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  exact e11_21 rfl
  exact e7_15 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  exact e11_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e10_30 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e3_12 rfl
  exact e11_12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e3_4 rfl
  exact e10_11 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  exact e11_21 rfl
  exact e7_8 rfl
  exact e7_15 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e5_31 rfl
  exact e15_31 rfl
  exact e9_13 rfl
  exact e13_15 rfl
  exact e6_9 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_15 rfl
  exact e9_13 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e15_31 rfl
  exact e5_31 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  exact e7_8 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e18_19 rfl
  exact e12_19 rfl
  exact e6_11 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e10_30 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e10_27 rfl
  exact e11_21 rfl
  exact e6_11 rfl
  exact e7_21 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e18_19 rfl
  exact e12_19 rfl
  exact e6_11 rfl
  exact e7_21 rfl
  exact e13_21 rfl
  exact e7_8 rfl
  exact e13_18 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e9_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e24_29 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e5_25 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e3_4 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e13_21 rfl
  exact e11_12 rfl
  exact e6_11 rfl
  exact e3_12 rfl
  exact e20_28 rfl
  exact e28_32 rfl
  exact e4_32 rfl
  exact e16_17 rfl
  exact e8_20 rfl
  exact e8_25 rfl
  exact e23_29 rfl
  exact e20_22 rfl
  exact e22_23 rfl
  exact e18_20 rfl
  exact e13_18 rfl
  exact e20_31 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e12_15 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e15_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_13 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  exact e9_23 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e19_28 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e8_20 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_21 rfl
  exact e7_15 rfl
  exact e7_8 rfl
  exact e4_32 rfl
  exact e28_32 rfl
  exact e23_29 rfl
  exact e20_22 rfl
  exact e22_23 rfl
  exact e20_28 rfl
  exact e18_19 rfl
  exact e13_18 rfl
  exact e12_19 rfl
  exact e11_21 rfl
  exact e21_27 rfl
  exact e11_12 rfl
  exact e4_10 rfl
  exact e10_27 rfl
  exact e3_4 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_27 rfl
  exact e11_21 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e10_11 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_19 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_28 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_23 rfl
  exact e20_22 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e4_32 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  exact e7_15 rfl
  exact e7_21 rfl
  exact e8_20 rfl
  exact e8_32 rfl
  exact e18_20 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e9_23 rfl
  exact e18_23 rfl
  exact e19_21 rfl
  exact e9_13 rfl
  exact e13_21 rfl
  exact e15_27 rfl
  exact e3_27 rfl
  exact e6_11 rfl
  exact e12_15 rfl
  exact e3_12 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e15_27 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_13 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_21 rfl
  exact e7_15 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e16_32 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  exact e16_17 rfl
  exact e4_32 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e18_19 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e3_27 rfl
  exact e11_12 rfl
  exact e12_19 rfl
  exact e13_18 rfl
  exact e8_20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e28_32 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e19_28 rfl
  exact e12_19 rfl
  exact e3_28 rfl
  exact e3_27 rfl
  exact e20_28 rfl
  exact e8_32 rfl
  exact e4_32 rfl
  exact e7_8 rfl
  exact e11_21 rfl
  exact e21_27 rfl
  exact e6_11 rfl
  exact e10_30 rfl
  exact e4_10 rfl
  exact e6_15 rfl
  exact e14_30 rfl
  exact e0_14 rfl
  exact e6_30 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e6_15 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  exact e11_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e19_21 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e3_28 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e28_32 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e3_4 rfl
  exact e10_11 rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e19_28 rfl
  exact e18_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_23 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  exact e7_21 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e3_4 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e4_10 rfl
  exact e10_11 rfl
  exact e4_32 rfl
  exact e14_16 rfl
  exact e0_14 rfl
  exact e16_17 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e10_11 rfl
  exact e3_4 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e3_4 rfl
  exact e10_11 rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e8_20 rfl
  exact e5_31 rfl
  exact e20_31 rfl
  exact e20_22 rfl
  exact e18_23 rfl
  exact e9_23 rfl
  exact e18_19 rfl
  exact e12_15 rfl
  exact e11_12 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e10_11 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e3_4 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_28 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e4_32 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  exact e7_15 rfl
  exact e7_21 rfl
  exact e8_20 rfl
  exact e8_32 rfl
  exact e18_20 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e3_12 rfl
  exact e4_10 rfl
  exact e14_30 rfl
  exact e0_14 rfl
  exact e10_30 rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e11_21 rfl
  exact e13_15 rfl
  exact e9_13 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_31 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e3_4 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e5_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e22_23 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e5_24 rfl
  exact e24_29 rfl
  exact e9_23 rfl
  exact e20_22 rfl
  exact e22_25 rfl
  exact e20_28 rfl
  exact e28_32 rfl
  exact e4_32 rfl
  exact e14_16 rfl
  exact e0_14 rfl
  exact e16_17 rfl
  exact e7_15 rfl
  exact e8_20 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e20_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e3_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  exact e10_27 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e0_14 rfl
  exact e4_32 rfl
  exact e3_4 rfl
  exact e8_32 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e15_27 rfl
  exact e9_13 rfl
  exact e11_21 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e10_11 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e0_14 rfl
  exact e3_4 rfl
  exact e4_10 rfl
  exact e3_27 rfl
  exact e21_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  exact e10_11 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e14_30 rfl
  exact e10_30 rfl
  exact e0_14 rfl
  exact e4_32 rfl
  exact e3_4 rfl
  exact e8_32 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_21 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e11_12 rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e4_14 rfl
  exact e0_14 rfl
  exact e3_4 rfl
  exact e7_8 rfl
  exact e10_27 rfl
  exact e10_11 rfl
  exact e15_27 rfl
  exact e9_13 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  exact e11_12 rfl
  exact e19_21 rfl
  exact e18_19 rfl
  exact e13_21 rfl
  exact e9_13 rfl
  exact e11_21 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e5_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e5_24 rfl
  exact e24_29 rfl
  exact e15_27 rfl
  exact e22_23 rfl
  exact e22_25 rfl
  exact e9_23 rfl
  exact e13_18 rfl
  exact e18_20 rfl
  exact e9_13 rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e3_4 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e5_24 rfl
  exact e24_29 rfl
  exact e19_28 rfl
  exact e28_32 rfl
  exact e22_23 rfl
  exact e22_25 rfl
  exact e9_23 rfl
  exact e9_13 rfl
  exact e18_19 rfl
  exact e18_20 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  exact e11_21 rfl
  exact e4_32 rfl
  exact e14_16 rfl
  exact e0_14 rfl
  exact e16_17 rfl
  exact e7_15 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  exact e11_21 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_23 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e10_30 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e3_12 rfl
  exact e11_12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e3_4 rfl
  exact e10_11 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  exact e20_22 rfl
  exact e18_23 rfl
  exact e9_23 rfl
  exact e18_20 rfl
  exact e13_21 rfl
  exact e9_13 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e5_24 rfl
  exact e24_29 rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e22_23 rfl
  exact e20_22 rfl
  exact e9_23 rfl
  exact e9_13 rfl
  exact e18_19 rfl
  exact e18_20 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  exact e11_21 rfl
  exact e7_8 rfl
  exact e7_15 rfl
  exact e8_20 rfl
  exact e5_31 rfl
  exact e15_31 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e2_30 rfl
  exact e6_30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_15 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e15_31 rfl
  exact e5_31 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e13_18 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  exact e7_8 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e13_21 rfl
  exact e7_21 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  exact e10_27 rfl
  exact e21_27 rfl
  exact e10_30 rfl
  exact e6_11 rfl
  exact e11_21 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_8 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e6_11 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e3_4 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e20_22 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e5_25 rfl
  exact e22_25 rfl
  exact e5_24 rfl
  exact e24_29 rfl
  exact e3_27 rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e9_23 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e13_21 rfl
  exact e11_21 rfl
  exact e4_10 rfl
  exact e10_30 rfl
  exact e4_32 rfl
  exact e14_16 rfl
  exact e0_14 rfl
  exact e16_17 rfl
  exact e8_20 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e20_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e3_12 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e3_4 rfl
  exact e10_27 rfl
  exact e10_11 rfl
  exact e3_27 rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e9_23 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  exact e10_27 rfl
  exact e21_27 rfl
  exact e10_30 rfl
  exact e6_11 rfl
  exact e11_21 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_8 rfl
  exact e20_31 rfl
  exact e9_13 rfl
  exact e6_15 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_31 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e6_11 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e3_27 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e5_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e22_23 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e5_24 rfl
  exact e24_29 rfl
  exact e9_23 rfl
  exact e20_22 rfl
  exact e22_25 rfl
  exact e20_28 rfl
  exact e28_32 rfl
  exact e15_27 rfl
  exact e9_13 rfl
  exact e7_21 rfl
  exact e11_21 rfl
  exact e4_10 rfl
  exact e10_30 rfl
  exact e4_32 rfl
  exact e14_16 rfl
  exact e0_14 rfl
  exact e16_17 rfl
  exact e7_15 rfl
  exact e8_20 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e20_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e6_11 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_21 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e11_12 rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e4_14 rfl
  exact e0_14 rfl
  exact e3_4 rfl
  exact e7_8 rfl
  exact e9_13 rfl
  exact e21_27 rfl
  exact e11_21 rfl
  exact e15_27 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_27 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e12_15 rfl
  exact e19_21 rfl
  exact e18_19 rfl
  exact e13_21 rfl
  exact e9_13 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e3_12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e12_19 rfl
  exact e19_21 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e3_4 rfl
  exact e12_15 rfl
  exact e10_11 rfl
  exact e11_21 rfl
  exact e10_27 rfl
  exact e15_27 rfl
  exact e10_30 rfl
  exact e5_24 rfl
  exact e22_24 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e6_11 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e2_29 rfl
  exact e23_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e5_24 rfl
  exact e24_29 rfl
  exact e15_27 rfl
  exact e22_23 rfl
  exact e20_22 rfl
  exact e9_23 rfl
  exact e13_18 rfl
  exact e18_20 rfl
  exact e9_13 rfl
  exact e7_21 rfl
  exact e11_21 rfl
  exact e4_10 rfl
  exact e10_30 rfl
  exact e4_32 rfl
  exact e14_16 rfl
  exact e0_14 rfl
  exact e16_17 rfl
  exact e7_15 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e7_21 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_23 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_12 rfl
  exact e10_11 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e3_12 rfl
  exact e12_15 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e3_4 rfl
  exact e10_30 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  exact e20_22 rfl
  exact e18_23 rfl
  exact e9_23 rfl
  exact e18_20 rfl
  exact e13_21 rfl
  exact e9_13 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_23 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e3_12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e3_4 rfl
  exact e10_27 rfl
  exact e21_27 rfl
  exact e20_22 rfl
  exact e18_23 rfl
  exact e9_23 rfl
  exact e13_18 rfl
  exact e9_13 rfl
  exact e18_20 rfl
  exact e12_19 rfl
  exact e19_21 rfl
  exact e12_15 rfl
  exact e10_30 rfl
  exact e6_11 rfl
  exact e11_21 rfl
  exact e7_8 rfl
  exact e7_15 rfl
  exact e8_20 rfl
  exact e5_31 rfl
  exact e15_31 rfl
  exact e6_9 rfl
  rcases fin3 a29 with rfl | rfl | rfl
  exact e26_29 rfl
  exact e2_29 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e9_23 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e22_23 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_25 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e18_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e9_13 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e20_31 rfl
  exact e5_31 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  exact e7_8 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  exact e12_19 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_9 rfl
  exact e6_11 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e19_28 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_30 rfl
  exact e10_11 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e14_30 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e28_32 rfl
  exact e4_14 rfl
  exact e4_10 rfl
  exact e0_14 rfl
  exact e2_30 rfl
  exact e6_30 rfl
  exact e11_12 rfl
  exact e18_19 rfl
  exact e13_21 rfl
  exact e7_21 rfl
  exact e13_15 rfl
  exact e15_31 rfl
  exact e13_18 rfl
  exact e8_20 rfl
  exact e20_22 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e18_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e9_13 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e20_31 rfl
  exact e5_31 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  exact e12_19 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_9 rfl
  exact e6_11 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  exact e19_28 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_30 rfl
  exact e10_11 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e14_30 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_4 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e10_27 rfl
  exact e3_28 rfl
  exact e4_14 rfl
  exact e4_10 rfl
  exact e0_14 rfl
  exact e2_30 rfl
  exact e6_30 rfl
  exact e11_12 rfl
  exact e18_19 rfl
  exact e7_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e3_4 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e2_30 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_9 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e6_11 rfl
  exact e11_21 rfl
  exact e10_27 rfl
  exact e10_30 rfl
  exact e6_30 rfl
  exact e4_14 rfl
  exact e0_14 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_9 rfl
  exact e6_11 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e10_30 rfl
  exact e2_30 rfl
  exact e6_30 rfl
  exact e11_21 rfl
  exact e10_27 rfl
  exact e4_10 rfl
  exact e3_27 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e10_27 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e14_30 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e28_32 rfl
  exact e8_32 rfl
  exact e4_14 rfl
  exact e4_10 rfl
  exact e0_14 rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e3_28 rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e11_21 rfl
  exact e3_12 rfl
  exact e21_27 rfl
  exact e7_8 rfl
  exact e13_15 rfl
  exact e15_31 rfl
  exact e13_18 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_9 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e15_31 rfl
  exact e20_31 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e3_12 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e3_4 rfl
  exact e10_27 rfl
  exact e10_11 rfl
  exact e3_27 rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e9_13 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e10_27 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e14_30 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_4 rfl
  exact e3_27 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e12_19 rfl
  exact e19_21 rfl
  exact e3_12 rfl
  exact e4_14 rfl
  exact e4_10 rfl
  exact e0_14 rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e21_27 rfl
  exact e13_21 rfl
  exact e6_11 rfl
  exact e11_21 rfl
  exact e7_8 rfl
  exact e6_15 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e9_13 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e6_11 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e10_30 rfl
  exact e2_30 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_21 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e11_12 rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e4_14 rfl
  exact e0_14 rfl
  exact e3_4 rfl
  exact e7_8 rfl
  exact e10_27 rfl
  exact e10_11 rfl
  exact e15_27 rfl
  exact e13_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e18_20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e20_28 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e10_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e3_4 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e4_14 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e21_27 rfl
  exact e3_12 rfl
  exact e3_28 rfl
  exact e12_19 rfl
  exact e19_21 rfl
  exact e12_15 rfl
  exact e6_11 rfl
  exact e11_21 rfl
  exact e20_31 rfl
  exact e15_31 rfl
  exact e13_15 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e14_30 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e15_31 rfl
  exact e20_31 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_30 rfl
  exact e10_11 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  exact e11_12 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_4 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e10_27 rfl
  exact e3_12 rfl
  exact e4_14 rfl
  exact e4_10 rfl
  exact e6_11 rfl
  exact e7_21 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e9_13 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_30 rfl
  exact e10_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_4 rfl
  exact e3_27 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e12_19 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e10_11 rfl
  exact e3_12 rfl
  exact e4_14 rfl
  exact e4_10 rfl
  exact e21_27 rfl
  exact e13_21 rfl
  exact e7_8 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e9_13 rfl
  exact e13_15 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  exact e12_15 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e19_21 rfl
  exact e12_19 rfl
  exact e11_21 rfl
  exact e6_11 rfl
  exact e13_21 rfl
  exact e7_15 rfl
  exact e7_8 rfl
  exact e18_20 rfl
  exact e13_18 rfl
  exact e6_15 rfl
  exact e0_14 rfl
  exact e2_30 rfl
  exact e6_30 rfl
  exact e8_20 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e5_25 rfl
  exact e22_25 rfl
  exact e23_29 rfl
  exact e2_9 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e6_30 rfl
  exact e2_30 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e6_15 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  exact e11_21 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e19_21 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e20_28 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e3_28 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e28_32 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e3_4 rfl
  exact e10_11 rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e19_28 rfl
  exact e18_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_24 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  exact e7_21 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e8_17 rfl
  exact e5_17 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e16_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e3_4 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e4_10 rfl
  exact e10_11 rfl
  exact e4_32 rfl
  exact e14_16 rfl
  exact e0_14 rfl
  exact e16_17 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e10_11 rfl
  exact e3_4 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e3_4 rfl
  exact e10_11 rfl
  exact e21_27 rfl
  exact e3_27 rfl
  exact e8_20 rfl
  exact e5_31 rfl
  exact e20_31 rfl
  exact e20_22 rfl
  exact e18_23 rfl
  exact e9_23 rfl
  exact e18_19 rfl
  exact e12_15 rfl
  exact e11_12 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e15_27 rfl
  exact e21_27 rfl
  exact e10_11 rfl
  exact e10_30 rfl
  exact e11_21 rfl
  exact e13_15 rfl
  exact e9_13 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_31 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e20_22 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e8_20 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_21 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e12_15 rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e4_14 rfl
  exact e0_14 rfl
  exact e3_4 rfl
  exact e7_8 rfl
  exact e9_13 rfl
  exact e21_27 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_12 rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e19_28 rfl
  exact e3_28 rfl
  exact e19_21 rfl
  exact e4_14 rfl
  exact e0_14 rfl
  exact e3_4 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  exact e11_21 rfl
  exact e15_27 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  exact e10_11 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_27 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e11_12 rfl
  exact e19_21 rfl
  exact e18_19 rfl
  exact e13_21 rfl
  exact e9_13 rfl
  exact e11_21 rfl
  exact e10_27 rfl
  exact e15_27 rfl
  exact e10_30 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e5_25 rfl
  exact e22_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_24 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  exact e10_11 rfl
  exact e10_30 rfl
  exact e11_21 rfl
  exact e7_15 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  exact e11_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e3_12 rfl
  exact e11_12 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e3_4 rfl
  exact e10_11 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e6_11 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e19_21 rfl
  exact e11_12 rfl
  exact e12_15 rfl
  exact e10_11 rfl
  exact e10_30 rfl
  exact e11_21 rfl
  exact e7_8 rfl
  exact e7_15 rfl
  exact e8_20 rfl
  exact e13_18 rfl
  exact e9_13 rfl
  exact e18_20 rfl
  exact e22_23 rfl
  exact e9_23 rfl
  exact e20_22 rfl
  exact e5_31 rfl
  exact e15_31 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_15 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  exact e15_31 rfl
  exact e5_31 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e13_18 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  exact e7_8 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e13_21 rfl
  exact e7_21 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e10_27 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e14_30 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_4 rfl
  exact e3_27 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e28_32 rfl
  exact e8_32 rfl
  exact e3_28 rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e3_12 rfl
  exact e4_14 rfl
  exact e4_10 rfl
  exact e0_14 rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e21_27 rfl
  exact e6_11 rfl
  exact e11_21 rfl
  exact e5_25 rfl
  exact e8_25 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_8 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e20_22 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e8_20 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_15 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_21 rfl
  exact e6_11 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_15 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e3_12 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e3_4 rfl
  exact e10_27 rfl
  exact e10_11 rfl
  exact e3_27 rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e9_23 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e11_12 rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e15_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e10_27 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e14_30 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_4 rfl
  exact e3_27 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e12_19 rfl
  exact e19_21 rfl
  exact e3_12 rfl
  exact e4_14 rfl
  exact e4_10 rfl
  exact e0_14 rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e21_27 rfl
  exact e6_11 rfl
  exact e11_21 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e7_8 rfl
  exact e5_25 rfl
  exact e22_25 rfl
  exact e20_31 rfl
  exact e9_13 rfl
  exact e6_15 rfl
  rcases fin3 a31 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e20_31 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e20_22 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e8_25 rfl
  exact e8_20 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e11_21 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  exact e12_19 rfl
  exact e18_19 rfl
  exact e13_21 rfl
  exact e9_13 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e18_20 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e20_28 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e10_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e3_4 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e4_14 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e21_27 rfl
  exact e3_12 rfl
  exact e3_28 rfl
  exact e12_19 rfl
  exact e19_21 rfl
  exact e12_15 rfl
  exact e6_11 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e21_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e10_30 rfl
  exact e2_30 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_21 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e3_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_21 rfl
  exact e12_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e3_28 rfl
  exact e20_28 rfl
  exact e19_28 rfl
  exact e11_12 rfl
  exact e3_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e4_14 rfl
  exact e0_14 rfl
  exact e3_4 rfl
  exact e7_8 rfl
  exact e10_27 rfl
  exact e10_11 rfl
  exact e15_27 rfl
  exact e9_13 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e13_18 rfl
  exact e18_20 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e12_19 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  exact e3_12 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  exact e20_28 rfl
  exact e3_28 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  exact e11_12 rfl
  exact e19_21 rfl
  exact e18_19 rfl
  exact e13_21 rfl
  exact e9_13 rfl
  exact e11_21 rfl
  exact e5_17 rfl
  exact e8_17 rfl
  exact e5_25 rfl
  exact e22_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_24 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e7_8 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e7_21 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e8_32 rfl
  exact e28_32 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e4_10 rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e4_32 rfl
  exact e14_16 rfl
  exact e0_14 rfl
  exact e16_32 rfl
  exact e20_28 rfl
  exact e18_19 rfl
  exact e19_21 rfl
  exact e12_15 rfl
  exact e6_11 rfl
  exact e11_21 rfl
  exact e7_15 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e7_21 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_12 rfl
  exact e11_21 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e12_19 rfl
  exact e18_19 rfl
  rcases fin3 a28 with rfl | rfl | rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e28_32 rfl
  exact e8_32 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e4_32 rfl
  exact e3_28 rfl
  exact e19_28 rfl
  exact e10_11 rfl
  exact e3_12 rfl
  exact e12_15 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_27 rfl
  exact e4_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e4_14 rfl
  exact e0_14 rfl
  exact e3_12 rfl
  exact e11_21 rfl
  exact e10_11 rfl
  exact e3_4 rfl
  exact e21_27 rfl
  exact e15_27 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e11_12 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a28 with rfl | rfl | rfl
  exact e19_28 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e3_27 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e10_27 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e3_4 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e4_14 rfl
  exact e0_14 rfl
  exact e4_10 rfl
  exact e21_27 rfl
  exact e3_28 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e1_16 rfl
  exact e14_16 rfl
  rcases fin3 a32 with rfl | rfl | rfl
  exact e4_32 rfl
  exact e8_32 rfl
  exact e16_32 rfl
  exact e0_14 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e4_10 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a30 with rfl | rfl | rfl
  exact e14_30 rfl
  exact e2_30 rfl
  exact e10_30 rfl
  exact e4_14 rfl
  exact e0_14 rfl
  exact e3_4 rfl
  exact e20_28 rfl
  exact e18_19 rfl
  exact e19_21 rfl
  exact e12_15 rfl
  exact e6_11 rfl
  exact e11_21 rfl
  exact e7_8 rfl
  exact e7_15 rfl
  exact e8_20 rfl
  exact e13_18 rfl
  exact e9_13 rfl
  exact e18_20 rfl
  exact e22_23 rfl
  exact e9_23 rfl
  exact e20_22 rfl
  exact e5_31 rfl
  exact e15_31 rfl
  exact e6_9 rfl
  exact e5_24 rfl
  exact e24_29 rfl
  exact e0_2 rfl
  exact e5_26 rfl
  exact e0_26 rfl
