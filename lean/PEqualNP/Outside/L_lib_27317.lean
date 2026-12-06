import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27317_aux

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

end PEqualNP.Outside.L_lib_27317_aux

open PEqualNP.Outside.L_lib_27317_aux in
theorem PEqualNP.Outside.L_lib_27317 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 8), (0, 10), (0, 13), (0, 22), (0, 23), (1, 9), (1, 20), (1, 21), (1, 26), (2, 4), (2, 5), (2, 6), (2, 7), (2, 26), (3, 19), (3, 20), (3, 26), (4, 20), (4, 21), (4, 26), (5, 12), (5, 14), (5, 19), (5, 23), (6, 11), (6, 13), (6, 15), (6, 18), (6, 23), (6, 25), (7, 15), (7, 19), (7, 20), (8, 11), (8, 16), (8, 18), (9, 14), (9, 17), (9, 26), (10, 18), (10, 24), (11, 24), (12, 21), (12, 26), (13, 20), (13, 24), (14, 21), (14, 23), (14, 25), (15, 17), (15, 24), (15, 26), (16, 23), (16, 24), (17, 20), (17, 21), (17, 24), (17, 25), (18, 22), (18, 23), (19, 22), (19, 26), (20, 22), (20, 24), (22, 24), (22, 26), (25, 26)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have e0_4 : col 0 ≠ col 4 := h (0, 4) (by simp)
  have e0_8 : col 0 ≠ col 8 := h (0, 8) (by simp)
  have e0_10 : col 0 ≠ col 10 := h (0, 10) (by simp)
  have e0_13 : col 0 ≠ col 13 := h (0, 13) (by simp)
  have e0_22 : col 0 ≠ col 22 := h (0, 22) (by simp)
  have e0_23 : col 0 ≠ col 23 := h (0, 23) (by simp)
  have e1_9 : col 1 ≠ col 9 := h (1, 9) (by simp)
  have e1_20 : col 1 ≠ col 20 := h (1, 20) (by simp)
  have e1_21 : col 1 ≠ col 21 := h (1, 21) (by simp)
  have e1_26 : col 1 ≠ col 26 := h (1, 26) (by simp)
  have e2_4 : col 2 ≠ col 4 := h (2, 4) (by simp)
  have e2_5 : col 2 ≠ col 5 := h (2, 5) (by simp)
  have e2_6 : col 2 ≠ col 6 := h (2, 6) (by simp)
  have e2_7 : col 2 ≠ col 7 := h (2, 7) (by simp)
  have e2_26 : col 2 ≠ col 26 := h (2, 26) (by simp)
  have e3_19 : col 3 ≠ col 19 := h (3, 19) (by simp)
  have e3_20 : col 3 ≠ col 20 := h (3, 20) (by simp)
  have e3_26 : col 3 ≠ col 26 := h (3, 26) (by simp)
  have e4_20 : col 4 ≠ col 20 := h (4, 20) (by simp)
  have e4_21 : col 4 ≠ col 21 := h (4, 21) (by simp)
  have e4_26 : col 4 ≠ col 26 := h (4, 26) (by simp)
  have e5_12 : col 5 ≠ col 12 := h (5, 12) (by simp)
  have e5_14 : col 5 ≠ col 14 := h (5, 14) (by simp)
  have e5_19 : col 5 ≠ col 19 := h (5, 19) (by simp)
  have e5_23 : col 5 ≠ col 23 := h (5, 23) (by simp)
  have e6_11 : col 6 ≠ col 11 := h (6, 11) (by simp)
  have e6_13 : col 6 ≠ col 13 := h (6, 13) (by simp)
  have e6_15 : col 6 ≠ col 15 := h (6, 15) (by simp)
  have e6_18 : col 6 ≠ col 18 := h (6, 18) (by simp)
  have e6_23 : col 6 ≠ col 23 := h (6, 23) (by simp)
  have e6_25 : col 6 ≠ col 25 := h (6, 25) (by simp)
  have e7_15 : col 7 ≠ col 15 := h (7, 15) (by simp)
  have e7_19 : col 7 ≠ col 19 := h (7, 19) (by simp)
  have e7_20 : col 7 ≠ col 20 := h (7, 20) (by simp)
  have e8_11 : col 8 ≠ col 11 := h (8, 11) (by simp)
  have e8_16 : col 8 ≠ col 16 := h (8, 16) (by simp)
  have e8_18 : col 8 ≠ col 18 := h (8, 18) (by simp)
  have e9_14 : col 9 ≠ col 14 := h (9, 14) (by simp)
  have e9_17 : col 9 ≠ col 17 := h (9, 17) (by simp)
  have e9_26 : col 9 ≠ col 26 := h (9, 26) (by simp)
  have e10_18 : col 10 ≠ col 18 := h (10, 18) (by simp)
  have e10_24 : col 10 ≠ col 24 := h (10, 24) (by simp)
  have e11_24 : col 11 ≠ col 24 := h (11, 24) (by simp)
  have e12_21 : col 12 ≠ col 21 := h (12, 21) (by simp)
  have e12_26 : col 12 ≠ col 26 := h (12, 26) (by simp)
  have e13_20 : col 13 ≠ col 20 := h (13, 20) (by simp)
  have e13_24 : col 13 ≠ col 24 := h (13, 24) (by simp)
  have e14_21 : col 14 ≠ col 21 := h (14, 21) (by simp)
  have e14_23 : col 14 ≠ col 23 := h (14, 23) (by simp)
  have e14_25 : col 14 ≠ col 25 := h (14, 25) (by simp)
  have e15_17 : col 15 ≠ col 17 := h (15, 17) (by simp)
  have e15_24 : col 15 ≠ col 24 := h (15, 24) (by simp)
  have e15_26 : col 15 ≠ col 26 := h (15, 26) (by simp)
  have e16_23 : col 16 ≠ col 23 := h (16, 23) (by simp)
  have e16_24 : col 16 ≠ col 24 := h (16, 24) (by simp)
  have e17_20 : col 17 ≠ col 20 := h (17, 20) (by simp)
  have e17_21 : col 17 ≠ col 21 := h (17, 21) (by simp)
  have e17_24 : col 17 ≠ col 24 := h (17, 24) (by simp)
  have e17_25 : col 17 ≠ col 25 := h (17, 25) (by simp)
  have e18_22 : col 18 ≠ col 22 := h (18, 22) (by simp)
  have e18_23 : col 18 ≠ col 23 := h (18, 23) (by simp)
  have e19_22 : col 19 ≠ col 22 := h (19, 22) (by simp)
  have e19_26 : col 19 ≠ col 26 := h (19, 26) (by simp)
  have e20_22 : col 20 ≠ col 22 := h (20, 22) (by simp)
  have e20_24 : col 20 ≠ col 24 := h (20, 24) (by simp)
  have e22_24 : col 22 ≠ col 24 := h (22, 24) (by simp)
  have e22_26 : col 22 ≠ col 26 := h (22, 26) (by simp)
  have e25_26 : col 25 ≠ col 26 := h (25, 26) (by simp)
  obtain ⟨σ, hσ, hU, hW⟩ := perm3 (col 22) (col 26) e22_26
  replace e0_4 : σ (col 0) ≠ σ (col 4) := fun h' => e0_4 (hσ h')
  replace e0_8 : σ (col 0) ≠ σ (col 8) := fun h' => e0_8 (hσ h')
  replace e0_10 : σ (col 0) ≠ σ (col 10) := fun h' => e0_10 (hσ h')
  replace e0_13 : σ (col 0) ≠ σ (col 13) := fun h' => e0_13 (hσ h')
  replace e0_22 : σ (col 0) ≠ σ (col 22) := fun h' => e0_22 (hσ h')
  replace e0_23 : σ (col 0) ≠ σ (col 23) := fun h' => e0_23 (hσ h')
  replace e1_9 : σ (col 1) ≠ σ (col 9) := fun h' => e1_9 (hσ h')
  replace e1_20 : σ (col 1) ≠ σ (col 20) := fun h' => e1_20 (hσ h')
  replace e1_21 : σ (col 1) ≠ σ (col 21) := fun h' => e1_21 (hσ h')
  replace e1_26 : σ (col 1) ≠ σ (col 26) := fun h' => e1_26 (hσ h')
  replace e2_4 : σ (col 2) ≠ σ (col 4) := fun h' => e2_4 (hσ h')
  replace e2_5 : σ (col 2) ≠ σ (col 5) := fun h' => e2_5 (hσ h')
  replace e2_6 : σ (col 2) ≠ σ (col 6) := fun h' => e2_6 (hσ h')
  replace e2_7 : σ (col 2) ≠ σ (col 7) := fun h' => e2_7 (hσ h')
  replace e2_26 : σ (col 2) ≠ σ (col 26) := fun h' => e2_26 (hσ h')
  replace e3_19 : σ (col 3) ≠ σ (col 19) := fun h' => e3_19 (hσ h')
  replace e3_20 : σ (col 3) ≠ σ (col 20) := fun h' => e3_20 (hσ h')
  replace e3_26 : σ (col 3) ≠ σ (col 26) := fun h' => e3_26 (hσ h')
  replace e4_20 : σ (col 4) ≠ σ (col 20) := fun h' => e4_20 (hσ h')
  replace e4_21 : σ (col 4) ≠ σ (col 21) := fun h' => e4_21 (hσ h')
  replace e4_26 : σ (col 4) ≠ σ (col 26) := fun h' => e4_26 (hσ h')
  replace e5_12 : σ (col 5) ≠ σ (col 12) := fun h' => e5_12 (hσ h')
  replace e5_14 : σ (col 5) ≠ σ (col 14) := fun h' => e5_14 (hσ h')
  replace e5_19 : σ (col 5) ≠ σ (col 19) := fun h' => e5_19 (hσ h')
  replace e5_23 : σ (col 5) ≠ σ (col 23) := fun h' => e5_23 (hσ h')
  replace e6_11 : σ (col 6) ≠ σ (col 11) := fun h' => e6_11 (hσ h')
  replace e6_13 : σ (col 6) ≠ σ (col 13) := fun h' => e6_13 (hσ h')
  replace e6_15 : σ (col 6) ≠ σ (col 15) := fun h' => e6_15 (hσ h')
  replace e6_18 : σ (col 6) ≠ σ (col 18) := fun h' => e6_18 (hσ h')
  replace e6_23 : σ (col 6) ≠ σ (col 23) := fun h' => e6_23 (hσ h')
  replace e6_25 : σ (col 6) ≠ σ (col 25) := fun h' => e6_25 (hσ h')
  replace e7_15 : σ (col 7) ≠ σ (col 15) := fun h' => e7_15 (hσ h')
  replace e7_19 : σ (col 7) ≠ σ (col 19) := fun h' => e7_19 (hσ h')
  replace e7_20 : σ (col 7) ≠ σ (col 20) := fun h' => e7_20 (hσ h')
  replace e8_11 : σ (col 8) ≠ σ (col 11) := fun h' => e8_11 (hσ h')
  replace e8_16 : σ (col 8) ≠ σ (col 16) := fun h' => e8_16 (hσ h')
  replace e8_18 : σ (col 8) ≠ σ (col 18) := fun h' => e8_18 (hσ h')
  replace e9_14 : σ (col 9) ≠ σ (col 14) := fun h' => e9_14 (hσ h')
  replace e9_17 : σ (col 9) ≠ σ (col 17) := fun h' => e9_17 (hσ h')
  replace e9_26 : σ (col 9) ≠ σ (col 26) := fun h' => e9_26 (hσ h')
  replace e10_18 : σ (col 10) ≠ σ (col 18) := fun h' => e10_18 (hσ h')
  replace e10_24 : σ (col 10) ≠ σ (col 24) := fun h' => e10_24 (hσ h')
  replace e11_24 : σ (col 11) ≠ σ (col 24) := fun h' => e11_24 (hσ h')
  replace e12_21 : σ (col 12) ≠ σ (col 21) := fun h' => e12_21 (hσ h')
  replace e12_26 : σ (col 12) ≠ σ (col 26) := fun h' => e12_26 (hσ h')
  replace e13_20 : σ (col 13) ≠ σ (col 20) := fun h' => e13_20 (hσ h')
  replace e13_24 : σ (col 13) ≠ σ (col 24) := fun h' => e13_24 (hσ h')
  replace e14_21 : σ (col 14) ≠ σ (col 21) := fun h' => e14_21 (hσ h')
  replace e14_23 : σ (col 14) ≠ σ (col 23) := fun h' => e14_23 (hσ h')
  replace e14_25 : σ (col 14) ≠ σ (col 25) := fun h' => e14_25 (hσ h')
  replace e15_17 : σ (col 15) ≠ σ (col 17) := fun h' => e15_17 (hσ h')
  replace e15_24 : σ (col 15) ≠ σ (col 24) := fun h' => e15_24 (hσ h')
  replace e15_26 : σ (col 15) ≠ σ (col 26) := fun h' => e15_26 (hσ h')
  replace e16_23 : σ (col 16) ≠ σ (col 23) := fun h' => e16_23 (hσ h')
  replace e16_24 : σ (col 16) ≠ σ (col 24) := fun h' => e16_24 (hσ h')
  replace e17_20 : σ (col 17) ≠ σ (col 20) := fun h' => e17_20 (hσ h')
  replace e17_21 : σ (col 17) ≠ σ (col 21) := fun h' => e17_21 (hσ h')
  replace e17_24 : σ (col 17) ≠ σ (col 24) := fun h' => e17_24 (hσ h')
  replace e17_25 : σ (col 17) ≠ σ (col 25) := fun h' => e17_25 (hσ h')
  replace e18_22 : σ (col 18) ≠ σ (col 22) := fun h' => e18_22 (hσ h')
  replace e18_23 : σ (col 18) ≠ σ (col 23) := fun h' => e18_23 (hσ h')
  replace e19_22 : σ (col 19) ≠ σ (col 22) := fun h' => e19_22 (hσ h')
  replace e19_26 : σ (col 19) ≠ σ (col 26) := fun h' => e19_26 (hσ h')
  replace e20_22 : σ (col 20) ≠ σ (col 22) := fun h' => e20_22 (hσ h')
  replace e20_24 : σ (col 20) ≠ σ (col 24) := fun h' => e20_24 (hσ h')
  replace e22_24 : σ (col 22) ≠ σ (col 24) := fun h' => e22_24 (hσ h')
  replace e22_26 : σ (col 22) ≠ σ (col 26) := fun h' => e22_26 (hσ h')
  replace e25_26 : σ (col 25) ≠ σ (col 26) := fun h' => e25_26 (hσ h')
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
  rcases fin3 a19 with rfl | rfl | rfl
  exact e19_22 rfl
  exact e19_26 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e3_20 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  exact e20_24 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_17 rfl
  exact e15_26 rfl
  exact e15_24 rfl
  exact e17_20 rfl
  exact e17_24 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e22_24 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact e2_4 rfl
  exact e2_26 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e15_17 rfl
  exact e15_24 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e1_9 rfl
  exact e9_26 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_13 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_22 rfl
  exact e6_18 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_23 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e5_14 rfl
  exact e9_14 rfl
  exact e2_5 rfl
  exact e6_23 rfl
  exact e18_23 rfl
  exact e2_6 rfl
  exact e13_24 rfl
  exact e13_20 rfl
  exact e1_26 rfl
  exact e1_20 rfl
  exact e4_26 rfl
  exact e4_20 rfl
  exact e17_24 rfl
  exact e17_20 rfl
  exact e20_24 rfl
  exact e3_26 rfl
  exact e3_19 rfl
