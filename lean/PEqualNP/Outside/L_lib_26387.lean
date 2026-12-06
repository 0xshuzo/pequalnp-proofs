import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26387_aux

theorem fin3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

end PEqualNP.Outside.L_lib_26387_aux

open PEqualNP.Outside.L_lib_26387_aux in
theorem PEqualNP.Outside.L_lib_26387 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 10), (3, 11), (4, 12), (4, 13), (4, 14), (5, 9), (5, 14), (5, 15), (6, 10), (6, 16), (7, 12), (7, 17), (8, 18), (8, 19), (8, 20), (9, 19), (9, 21), (10, 11), (11, 13), (12, 17), (13, 21), (13, 22), (14, 15), (14, 23), (15, 17), (15, 23), (16, 20), (16, 24), (16, 25), (18, 19), (18, 20), (18, 26), (19, 25), (20, 26), (21, 22), (22, 25), (23, 24), (23, 27), (24, 27), (25, 26), (26, 27)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have e0_1 : col 0 ≠ col 1 := h (0, 1) (by simp)
  have e0_2 : col 0 ≠ col 2 := h (0, 2) (by simp)
  have e0_3 : col 0 ≠ col 3 := h (0, 3) (by simp)
  have e0_4 : col 0 ≠ col 4 := h (0, 4) (by simp)
  have e1_5 : col 1 ≠ col 5 := h (1, 5) (by simp)
  have e1_6 : col 1 ≠ col 6 := h (1, 6) (by simp)
  have e2_7 : col 2 ≠ col 7 := h (2, 7) (by simp)
  have e2_8 : col 2 ≠ col 8 := h (2, 8) (by simp)
  have e2_9 : col 2 ≠ col 9 := h (2, 9) (by simp)
  have e3_10 : col 3 ≠ col 10 := h (3, 10) (by simp)
  have e3_11 : col 3 ≠ col 11 := h (3, 11) (by simp)
  have e4_12 : col 4 ≠ col 12 := h (4, 12) (by simp)
  have e4_13 : col 4 ≠ col 13 := h (4, 13) (by simp)
  have e4_14 : col 4 ≠ col 14 := h (4, 14) (by simp)
  have e5_9 : col 5 ≠ col 9 := h (5, 9) (by simp)
  have e5_14 : col 5 ≠ col 14 := h (5, 14) (by simp)
  have e5_15 : col 5 ≠ col 15 := h (5, 15) (by simp)
  have e6_10 : col 6 ≠ col 10 := h (6, 10) (by simp)
  have e6_16 : col 6 ≠ col 16 := h (6, 16) (by simp)
  have e7_12 : col 7 ≠ col 12 := h (7, 12) (by simp)
  have e7_17 : col 7 ≠ col 17 := h (7, 17) (by simp)
  have e8_18 : col 8 ≠ col 18 := h (8, 18) (by simp)
  have e8_19 : col 8 ≠ col 19 := h (8, 19) (by simp)
  have e8_20 : col 8 ≠ col 20 := h (8, 20) (by simp)
  have e9_19 : col 9 ≠ col 19 := h (9, 19) (by simp)
  have e9_21 : col 9 ≠ col 21 := h (9, 21) (by simp)
  have e10_11 : col 10 ≠ col 11 := h (10, 11) (by simp)
  have e11_13 : col 11 ≠ col 13 := h (11, 13) (by simp)
  have e12_17 : col 12 ≠ col 17 := h (12, 17) (by simp)
  have e13_21 : col 13 ≠ col 21 := h (13, 21) (by simp)
  have e13_22 : col 13 ≠ col 22 := h (13, 22) (by simp)
  have e14_15 : col 14 ≠ col 15 := h (14, 15) (by simp)
  have e14_23 : col 14 ≠ col 23 := h (14, 23) (by simp)
  have e15_17 : col 15 ≠ col 17 := h (15, 17) (by simp)
  have e15_23 : col 15 ≠ col 23 := h (15, 23) (by simp)
  have e16_20 : col 16 ≠ col 20 := h (16, 20) (by simp)
  have e16_24 : col 16 ≠ col 24 := h (16, 24) (by simp)
  have e16_25 : col 16 ≠ col 25 := h (16, 25) (by simp)
  have e18_19 : col 18 ≠ col 19 := h (18, 19) (by simp)
  have e18_20 : col 18 ≠ col 20 := h (18, 20) (by simp)
  have e18_26 : col 18 ≠ col 26 := h (18, 26) (by simp)
  have e19_25 : col 19 ≠ col 25 := h (19, 25) (by simp)
  have e20_26 : col 20 ≠ col 26 := h (20, 26) (by simp)
  have e21_22 : col 21 ≠ col 22 := h (21, 22) (by simp)
  have e22_25 : col 22 ≠ col 25 := h (22, 25) (by simp)
  have e23_24 : col 23 ≠ col 24 := h (23, 24) (by simp)
  have e23_27 : col 23 ≠ col 27 := h (23, 27) (by simp)
  have e24_27 : col 24 ≠ col 27 := h (24, 27) (by simp)
  have e25_26 : col 25 ≠ col 26 := h (25, 26) (by simp)
  have e26_27 : col 26 ≠ col 27 := h (26, 27) (by simp)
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
  generalize col 10 = a10 at *
  generalize col 11 = a11 at *
  generalize col 12 = a12 at *
  generalize col 13 = a13 at *
  generalize col 14 = a14 at *
  generalize col 15 = a15 at *
  generalize col 16 = a16 at *
  generalize col 17 = a17 at *
  generalize col 18 = a18 at *
  generalize col 19 = a19 at *
  generalize col 20 = a20 at *
  generalize col 21 = a21 at *
  generalize col 22 = a22 at *
  generalize col 23 = a23 at *
  generalize col 24 = a24 at *
  generalize col 25 = a25 at *
  generalize col 26 = a26 at *
  generalize col 27 = a27 at *
  clear h
  rcases fin3 a0 with rfl | rfl | rfl
  rcases fin3 a2 with rfl | rfl | rfl
  exact e0_2 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e0_4 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  exact e1_5 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e21_22 rfl
  exact e1_6 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e22_25 rfl
  exact e1_6 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e21_22 rfl
  exact e1_6 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e22_25 rfl
  exact e1_6 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e1_6 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e1_6 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e1_6 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e1_6 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e21_22 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e22_25 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  exact e1_5 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e5_14 rfl
  exact e2_9 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e22_25 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e3_11 rfl
  exact e11_13 rfl
  exact e3_10 rfl
  exact e6_10 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e7_12 rfl
  exact e4_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e7_17 rfl
  exact e15_17 rfl
  exact e12_17 rfl
  exact e2_7 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e12_17 rfl
  exact e15_17 rfl
  exact e7_17 rfl
  exact e4_12 rfl
  exact e7_12 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e3_10 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e7_12 rfl
  exact e4_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e7_17 rfl
  exact e15_17 rfl
  exact e12_17 rfl
  exact e2_7 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e12_17 rfl
  exact e15_17 rfl
  exact e7_17 rfl
  exact e4_12 rfl
  exact e7_12 rfl
  exact e3_11 rfl
  exact e11_13 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e7_12 rfl
  exact e4_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e7_17 rfl
  exact e15_17 rfl
  exact e12_17 rfl
  exact e2_7 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e12_17 rfl
  exact e15_17 rfl
  exact e7_17 rfl
  exact e4_12 rfl
  exact e7_12 rfl
  exact e3_11 rfl
  exact e6_10 rfl
  exact e3_10 rfl
  exact e1_6 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  exact e1_5 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e22_25 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e1_6 rfl
  exact e5_9 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e9_19 rfl
  exact e2_8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e9_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  exact e1_5 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e6_10 rfl
  exact e3_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_13 rfl
  exact e3_11 rfl
  exact e10_11 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_13 rfl
  exact e10_11 rfl
  exact e3_11 rfl
  exact e3_10 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e1_5 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e5_14 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_18 rfl
  exact e8_19 rfl
  exact e2_9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  exact e1_5 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e5_9 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  exact e1_5 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e21_22 rfl
  exact e1_6 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e22_25 rfl
  exact e1_6 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e1_6 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e1_6 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  exact e15_23 rfl
  exact e5_14 rfl
  exact e4_14 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e21_22 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e22_25 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e21_22 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e22_25 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  exact e1_5 rfl
  exact e2_9 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e22_25 rfl
  exact e9_21 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  exact e1_5 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e1_6 rfl
  exact e15_23 rfl
  exact e5_14 rfl
  exact e4_14 rfl
  exact e5_9 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e9_19 rfl
  exact e2_8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e9_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  exact e1_5 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e15_23 rfl
  exact e5_14 rfl
  exact e4_14 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e6_10 rfl
  exact e3_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_13 rfl
  exact e3_11 rfl
  exact e10_11 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_13 rfl
  exact e10_11 rfl
  exact e3_11 rfl
  exact e3_10 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e6_10 rfl
  exact e3_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_13 rfl
  exact e3_11 rfl
  exact e10_11 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_13 rfl
  exact e10_11 rfl
  exact e3_11 rfl
  exact e3_10 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e1_5 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_18 rfl
  exact e8_19 rfl
  exact e2_9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e9_21 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  exact e1_5 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e9_21 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  exact e15_23 rfl
  exact e5_14 rfl
  exact e4_14 rfl
  exact e5_9 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  exact e0_4 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  exact e1_5 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e21_22 rfl
  exact e1_6 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e22_25 rfl
  exact e1_6 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e21_22 rfl
  exact e1_6 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e22_25 rfl
  exact e1_6 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e1_6 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e1_6 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e1_6 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e1_6 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e21_22 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e22_25 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  exact e1_5 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e5_14 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e9_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e1_5 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e5_14 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  exact e18_19 rfl
  exact e2_9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e9_19 rfl
  exact e8_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  exact e1_5 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e6_10 rfl
  exact e3_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_13 rfl
  exact e3_11 rfl
  exact e10_11 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_13 rfl
  exact e10_11 rfl
  exact e3_11 rfl
  exact e3_10 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e6_10 rfl
  exact e3_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_13 rfl
  exact e3_11 rfl
  exact e10_11 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_13 rfl
  exact e10_11 rfl
  exact e3_11 rfl
  exact e3_10 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e1_5 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e5_14 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  exact e18_19 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e1_5 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e5_14 rfl
  exact e2_9 rfl
  exact e2_8 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  exact e1_5 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e21_22 rfl
  exact e1_6 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e22_25 rfl
  exact e1_6 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e1_6 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e1_6 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  exact e15_23 rfl
  exact e5_14 rfl
  exact e4_14 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e21_22 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e22_25 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e21_22 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e22_25 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  exact e1_5 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e9_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e21_22 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e3_11 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e7_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e7_17 rfl
  exact e12_17 rfl
  exact e15_17 rfl
  exact e4_12 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e12_17 rfl
  exact e7_17 rfl
  exact e15_17 rfl
  exact e7_12 rfl
  exact e4_12 rfl
  exact e2_7 rfl
  exact e3_10 rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e10_11 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e7_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e7_17 rfl
  exact e12_17 rfl
  exact e15_17 rfl
  exact e4_12 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e12_17 rfl
  exact e7_17 rfl
  exact e15_17 rfl
  exact e7_12 rfl
  exact e4_12 rfl
  exact e2_7 rfl
  exact e3_10 rfl
  exact e11_13 rfl
  exact e3_11 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e7_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e7_17 rfl
  exact e12_17 rfl
  exact e15_17 rfl
  exact e4_12 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e12_17 rfl
  exact e7_17 rfl
  exact e15_17 rfl
  exact e7_12 rfl
  exact e4_12 rfl
  exact e2_7 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e11_13 rfl
  exact e3_11 rfl
  exact e6_10 rfl
  exact e3_10 rfl
  exact e1_6 rfl
  exact e4_13 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  exact e5_9 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e21_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e4_13 rfl
  exact e1_5 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  exact e18_19 rfl
  exact e2_9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e9_19 rfl
  exact e8_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  exact e1_5 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e6_10 rfl
  exact e3_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_13 rfl
  exact e3_11 rfl
  exact e10_11 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_13 rfl
  exact e10_11 rfl
  exact e3_11 rfl
  exact e3_10 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e15_23 rfl
  exact e5_14 rfl
  exact e4_14 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  exact e1_5 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  exact e18_19 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e4_13 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  exact e5_9 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e0_1 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e21_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e4_13 rfl
  exact e1_5 rfl
  exact e2_9 rfl
  exact e2_8 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e2_8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e2_9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  exact e0_1 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e0_1 rfl
  exact e1_5 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e5_14 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_18 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  exact e0_1 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  exact e10_11 rfl
  exact e11_13 rfl
  exact e6_10 rfl
  exact e0_3 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e2_7 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e4_12 rfl
  exact e7_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e15_17 rfl
  exact e7_17 rfl
  exact e12_17 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e4_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e15_17 rfl
  exact e12_17 rfl
  exact e7_17 rfl
  exact e7_12 rfl
  exact e0_1 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  exact e10_11 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e2_7 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e4_12 rfl
  exact e7_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e15_17 rfl
  exact e7_17 rfl
  exact e12_17 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e4_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e15_17 rfl
  exact e12_17 rfl
  exact e7_17 rfl
  exact e7_12 rfl
  exact e11_13 rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e2_7 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e4_12 rfl
  exact e7_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e15_17 rfl
  exact e7_17 rfl
  exact e12_17 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e4_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e15_17 rfl
  exact e12_17 rfl
  exact e7_17 rfl
  exact e7_12 rfl
  exact e10_11 rfl
  exact e3_11 rfl
  exact e3_10 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e5_9 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e9_19 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e2_9 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  exact e0_1 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  exact e11_13 rfl
  exact e10_11 rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e11_13 rfl
  exact e3_11 rfl
  exact e6_10 rfl
  exact e3_10 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e6_16 rfl
  exact e0_1 rfl
  exact e1_5 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e5_14 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e8_18 rfl
  exact e9_19 rfl
  exact e8_19 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  exact e0_1 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e5_9 rfl
  exact e0_4 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e2_8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e2_9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  exact e0_1 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e4_13 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  exact e5_9 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e21_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e4_13 rfl
  exact e0_1 rfl
  exact e1_5 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_18 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  exact e0_1 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e22_25 rfl
  exact e9_21 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  exact e15_23 rfl
  exact e5_14 rfl
  exact e4_14 rfl
  exact e5_9 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e9_19 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e2_9 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  exact e0_1 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  exact e5_9 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e21_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  exact e11_13 rfl
  exact e10_11 rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e11_13 rfl
  exact e3_11 rfl
  exact e6_10 rfl
  exact e3_10 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  exact e11_13 rfl
  exact e10_11 rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e11_13 rfl
  exact e3_11 rfl
  exact e6_10 rfl
  exact e3_10 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e4_13 rfl
  exact e6_16 rfl
  exact e0_1 rfl
  exact e1_5 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e8_18 rfl
  exact e9_19 rfl
  exact e8_19 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  exact e0_1 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e9_21 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e9_21 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  exact e15_23 rfl
  exact e5_14 rfl
  exact e4_14 rfl
  exact e5_9 rfl
  exact e0_2 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  exact e0_1 rfl
  exact e1_5 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e5_14 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e9_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  exact e0_1 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  exact e11_13 rfl
  exact e10_11 rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e11_13 rfl
  exact e3_11 rfl
  exact e6_10 rfl
  exact e3_10 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  exact e11_13 rfl
  exact e10_11 rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e11_13 rfl
  exact e3_11 rfl
  exact e6_10 rfl
  exact e3_10 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e1_6 rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e0_1 rfl
  exact e1_5 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e5_14 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  exact e18_19 rfl
  exact e2_9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e9_19 rfl
  exact e8_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e0_1 rfl
  exact e1_5 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e5_14 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  exact e18_19 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  exact e0_1 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e0_1 rfl
  exact e1_5 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e5_14 rfl
  exact e2_9 rfl
  exact e2_8 rfl
  exact e0_4 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e21_22 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e22_25 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  exact e15_23 rfl
  exact e5_14 rfl
  exact e4_14 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e21_22 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e22_25 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e21_22 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e22_25 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  exact e0_1 rfl
  exact e1_5 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e9_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  exact e0_1 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e21_22 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  exact e11_13 rfl
  exact e10_11 rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e11_13 rfl
  exact e3_11 rfl
  exact e6_10 rfl
  exact e3_10 rfl
  exact e4_13 rfl
  exact e1_6 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  exact e5_9 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e21_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e4_13 rfl
  exact e0_1 rfl
  exact e1_5 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  exact e18_19 rfl
  exact e2_9 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e9_19 rfl
  exact e8_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  exact e10_11 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e7_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e7_17 rfl
  exact e12_17 rfl
  exact e15_17 rfl
  exact e4_12 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e12_17 rfl
  exact e7_17 rfl
  exact e15_17 rfl
  exact e7_12 rfl
  exact e4_12 rfl
  exact e2_7 rfl
  exact e6_10 rfl
  exact e0_3 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_13 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e7_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e7_17 rfl
  exact e12_17 rfl
  exact e15_17 rfl
  exact e4_12 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e12_17 rfl
  exact e7_17 rfl
  exact e15_17 rfl
  exact e7_12 rfl
  exact e4_12 rfl
  exact e2_7 rfl
  exact e10_11 rfl
  exact e3_10 rfl
  exact e3_11 rfl
  exact e0_1 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e7_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e7_17 rfl
  exact e12_17 rfl
  exact e15_17 rfl
  exact e4_12 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e12_17 rfl
  exact e7_17 rfl
  exact e15_17 rfl
  exact e7_12 rfl
  exact e4_12 rfl
  exact e2_7 rfl
  exact e0_3 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_13 rfl
  exact e10_11 rfl
  exact e3_11 rfl
  exact e3_10 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  exact e15_23 rfl
  exact e5_14 rfl
  exact e4_14 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  exact e0_1 rfl
  exact e1_5 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  exact e18_19 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  exact e0_1 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e6_16 rfl
  exact e1_6 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e4_13 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  exact e5_9 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e21_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e5_15 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e4_13 rfl
  exact e0_1 rfl
  exact e1_5 rfl
  exact e2_9 rfl
  exact e2_8 rfl
  rcases fin3 a2 with rfl | rfl | rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e2_8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e2_9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e0_1 rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e9_21 rfl
  exact e21_22 rfl
  exact e16_20 rfl
  exact e25_26 rfl
  exact e19_25 rfl
  exact e20_26 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e5_14 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_18 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  exact e0_1 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  exact e10_11 rfl
  exact e11_13 rfl
  exact e6_10 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e3_11 rfl
  exact e11_13 rfl
  exact e3_10 rfl
  exact e6_10 rfl
  exact e0_3 rfl
  exact e1_5 rfl
  exact e0_1 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e5_9 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e9_19 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e2_9 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e0_1 rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  exact e11_13 rfl
  exact e10_11 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e2_7 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e4_12 rfl
  exact e7_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e15_17 rfl
  exact e7_17 rfl
  exact e12_17 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e4_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e15_17 rfl
  exact e12_17 rfl
  exact e7_17 rfl
  exact e7_12 rfl
  exact e0_3 rfl
  exact e6_16 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  exact e11_13 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e2_7 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e4_12 rfl
  exact e7_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e15_17 rfl
  exact e7_17 rfl
  exact e12_17 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e4_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e15_17 rfl
  exact e12_17 rfl
  exact e7_17 rfl
  exact e7_12 rfl
  exact e10_11 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e6_10 rfl
  exact e3_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  exact e2_7 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e4_12 rfl
  exact e7_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e15_17 rfl
  exact e7_17 rfl
  exact e12_17 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e4_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e15_17 rfl
  exact e12_17 rfl
  exact e7_17 rfl
  exact e7_12 rfl
  exact e3_11 rfl
  exact e10_11 rfl
  exact e0_3 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e0_1 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e5_14 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e8_18 rfl
  exact e9_19 rfl
  exact e8_19 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  exact e0_1 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e6_16 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e6_16 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e1_5 rfl
  exact e0_1 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e5_9 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  exact e2_8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e2_9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e0_1 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e16_20 rfl
  exact e22_25 rfl
  exact e19_25 rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e16_24 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e16_25 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e18_19 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e5_14 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_19 rfl
  exact e8_18 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e0_1 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  exact e6_16 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e22_25 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  exact e10_11 rfl
  exact e11_13 rfl
  exact e6_10 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e3_11 rfl
  exact e11_13 rfl
  exact e3_10 rfl
  exact e6_10 rfl
  exact e0_3 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  exact e10_11 rfl
  exact e11_13 rfl
  exact e6_10 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e3_11 rfl
  exact e11_13 rfl
  exact e3_10 rfl
  exact e6_10 rfl
  exact e0_3 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e1_5 rfl
  exact e0_1 rfl
  exact e5_9 rfl
  exact e16_25 rfl
  exact e18_26 rfl
  exact e8_20 rfl
  exact e18_20 rfl
  exact e8_19 rfl
  exact e9_19 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  exact e2_9 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e0_1 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e21_22 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e9_21 rfl
  exact e13_21 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e5_14 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e8_18 rfl
  exact e9_19 rfl
  exact e8_19 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e0_1 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e6_16 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e6_16 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e6_16 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e6_16 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e1_5 rfl
  exact e0_1 rfl
  exact e5_9 rfl
  exact e0_4 rfl
  rcases fin3 a4 with rfl | rfl | rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  exact e1_5 rfl
  exact e0_1 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e5_14 rfl
  exact e2_9 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e22_25 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  exact e10_11 rfl
  exact e11_13 rfl
  exact e6_10 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e3_11 rfl
  exact e11_13 rfl
  exact e3_10 rfl
  exact e6_10 rfl
  exact e0_3 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  exact e10_11 rfl
  exact e11_13 rfl
  exact e6_10 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e3_11 rfl
  exact e11_13 rfl
  exact e3_10 rfl
  exact e6_10 rfl
  exact e0_3 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  exact e0_1 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e1_5 rfl
  exact e0_1 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e5_9 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e9_19 rfl
  exact e2_8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e9_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e6_16 rfl
  exact e1_5 rfl
  exact e0_1 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  exact e14_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e21_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  exact e14_15 rfl
  exact e5_15 rfl
  exact e5_14 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_18 rfl
  exact e8_19 rfl
  exact e2_9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  exact e0_1 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e4_14 rfl
  exact e5_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e21_22 rfl
  exact e13_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e6_16 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e13_21 rfl
  exact e9_21 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e6_16 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e1_5 rfl
  exact e0_1 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e5_9 rfl
  rcases fin3 a8 with rfl | rfl | rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e21_22 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e22_25 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e21_22 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e22_25 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  exact e1_5 rfl
  exact e0_1 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e21_22 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e22_25 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e25_26 rfl
  exact e20_26 rfl
  exact e16_25 rfl
  exact e16_20 rfl
  exact e19_25 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e23_24 rfl
  exact e20_26 rfl
  exact e25_26 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e18_20 rfl
  exact e18_19 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e5_14 rfl
  exact e2_9 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e8_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  exact e8_18 rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e8_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e6_16 rfl
  exact e1_6 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e22_25 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  exact e10_11 rfl
  exact e11_13 rfl
  exact e6_10 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e10_11 rfl
  exact e3_11 rfl
  exact e11_13 rfl
  exact e3_10 rfl
  exact e6_10 rfl
  exact e0_3 rfl
  exact e0_1 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  exact e22_25 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e16_24 rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e26_27 rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e1_5 rfl
  exact e0_1 rfl
  exact e5_9 rfl
  exact e16_20 rfl
  exact e16_25 rfl
  exact e20_26 rfl
  exact e18_26 rfl
  exact e18_20 rfl
  exact e9_19 rfl
  exact e2_8 rfl
  rcases fin3 a9 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e9_19 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  exact e5_9 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  exact e6_16 rfl
  exact e1_5 rfl
  exact e0_1 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  exact e15_23 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e3_10 rfl
  exact e6_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e3_11 rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e7_12 rfl
  exact e4_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e7_17 rfl
  exact e15_17 rfl
  exact e12_17 rfl
  exact e2_7 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e12_17 rfl
  exact e15_17 rfl
  exact e7_17 rfl
  exact e4_12 rfl
  exact e7_12 rfl
  exact e10_11 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_13 rfl
  exact e3_11 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e7_12 rfl
  exact e4_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e7_17 rfl
  exact e15_17 rfl
  exact e12_17 rfl
  exact e2_7 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e12_17 rfl
  exact e15_17 rfl
  exact e7_17 rfl
  exact e4_12 rfl
  exact e7_12 rfl
  exact e3_10 rfl
  exact e10_11 rfl
  exact e0_3 rfl
  exact e6_16 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a3 with rfl | rfl | rfl
  rcases fin3 a7 with rfl | rfl | rfl
  rcases fin3 a12 with rfl | rfl | rfl
  exact e7_12 rfl
  exact e4_12 rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e7_17 rfl
  exact e15_17 rfl
  exact e12_17 rfl
  exact e2_7 rfl
  rcases fin3 a12 with rfl | rfl | rfl
  rcases fin3 a17 with rfl | rfl | rfl
  exact e12_17 rfl
  exact e15_17 rfl
  exact e7_17 rfl
  exact e4_12 rfl
  exact e7_12 rfl
  rcases fin3 a10 with rfl | rfl | rfl
  exact e6_10 rfl
  exact e3_10 rfl
  rcases fin3 a11 with rfl | rfl | rfl
  exact e11_13 rfl
  exact e3_11 rfl
  exact e10_11 rfl
  exact e0_3 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e0_1 rfl
  exact e4_13 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e9_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  exact e21_22 rfl
  exact e13_22 rfl
  exact e13_21 rfl
  exact e5_15 rfl
  exact e4_14 rfl
  exact e5_14 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_18 rfl
  exact e8_19 rfl
  exact e2_9 rfl
  rcases fin3 a5 with rfl | rfl | rfl
  rcases fin3 a14 with rfl | rfl | rfl
  exact e5_14 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  rcases fin3 a1 with rfl | rfl | rfl
  exact e1_5 rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  exact e23_24 rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e23_27 rfl
  exact e24_27 rfl
  exact e26_27 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e1_6 rfl
  exact e6_16 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e0_1 rfl
  exact e15_23 rfl
  exact e14_23 rfl
  exact e14_15 rfl
  rcases fin3 a1 with rfl | rfl | rfl
  rcases fin3 a13 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e13_21 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e13_22 rfl
  exact e21_22 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e6_16 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e25_26 rfl
  exact e20_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e22_25 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e25_26 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e6_16 rfl
  exact e22_25 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e9_21 rfl
  exact e4_13 rfl
  rcases fin3 a14 with rfl | rfl | rfl
  rcases fin3 a15 with rfl | rfl | rfl
  exact e14_15 rfl
  exact e5_15 rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e14_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e6_16 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e15_23 rfl
  exact e4_14 rfl
  rcases fin3 a15 with rfl | rfl | rfl
  rcases fin3 a23 with rfl | rfl | rfl
  exact e15_23 rfl
  rcases fin3 a18 with rfl | rfl | rfl
  rcases fin3 a19 with rfl | rfl | rfl
  exact e18_19 rfl
  rcases fin3 a20 with rfl | rfl | rfl
  exact e18_20 rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e18_26 rfl
  exact e20_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_25 rfl
  exact e16_20 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  exact e22_25 rfl
  rcases fin3 a21 with rfl | rfl | rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e21_22 rfl
  exact e9_21 rfl
  exact e13_22 rfl
  exact e6_16 rfl
  exact e19_25 rfl
  exact e25_26 rfl
  exact e8_20 rfl
  exact e8_19 rfl
  rcases fin3 a19 with rfl | rfl | rfl
  rcases fin3 a20 with rfl | rfl | rfl
  rcases fin3 a26 with rfl | rfl | rfl
  exact e20_26 rfl
  exact e18_26 rfl
  rcases fin3 a25 with rfl | rfl | rfl
  exact e19_25 rfl
  rcases fin3 a16 with rfl | rfl | rfl
  exact e16_20 rfl
  exact e16_25 rfl
  rcases fin3 a6 with rfl | rfl | rfl
  exact e1_6 rfl
  rcases fin3 a22 with rfl | rfl | rfl
  rcases fin3 a21 with rfl | rfl | rfl
  exact e21_22 rfl
  rcases fin3 a24 with rfl | rfl | rfl
  rcases fin3 a27 with rfl | rfl | rfl
  exact e24_27 rfl
  exact e23_27 rfl
  exact e26_27 rfl
  exact e23_24 rfl
  exact e16_24 rfl
  exact e9_21 rfl
  exact e22_25 rfl
  exact e13_22 rfl
  exact e6_16 rfl
  exact e25_26 rfl
  exact e18_20 rfl
  exact e8_20 rfl
  exact e18_19 rfl
  exact e8_19 rfl
  exact e8_18 rfl
  exact e14_23 rfl
  exact e5_15 rfl
  exact e14_15 rfl
  exact e1_5 rfl
  exact e0_1 rfl
  exact e5_9 rfl
  exact e0_4 rfl
  exact e0_2 rfl
