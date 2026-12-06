import PEqualNP.Defs
import Mathlib.Tactic.LinearCombination

namespace PEqualNP.Outside.L_lib_27822_aux

def rise (a b : Fin 3) : ℤ := if a < b then 1 else 0

lemma reverseRise : ∀ {a b : Fin 3}, a ≠ b → rise a b + rise b a = 1 := by decide

lemma square : ∀ {a b c d : Fin 3}, a ≠ b → b ≠ c → c ≠ d → d ≠ a →
    rise a b + rise b c + rise c d + rise d a = 2 := by decide

end PEqualNP.Outside.L_lib_27822_aux

open PEqualNP.Outside.L_lib_27822_aux

set_option maxHeartbeats 12000000 in
theorem PEqualNP.Outside.L_lib_27822 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 25), (0, 35), (0, 40), (1, 10), (1, 13), (1, 43), (1, 47), (2, 7), (2, 11), (2, 14), (2, 43), (3, 5), (3, 16), (3, 45), (4, 18), (4, 24), (4, 46), (5, 6), (5, 34), (5, 53), (6, 38), (6, 39), (6, 54), (7, 15), (7, 48), (7, 57), (8, 28), (8, 51), (8, 56), (9, 14), (9, 36), (9, 37), (9, 41), (10, 16), (10, 31), (11, 31), (11, 38), (11, 39), (12, 19), (12, 25), (12, 35), (12, 47), (13, 16), (13, 30), (14, 39), (14, 57), (15, 29), (15, 45), (15, 50), (16, 20), (16, 21), (16, 32), (16, 34), (16, 42), (16, 55), (17, 30), (17, 36), (17, 41), (17, 44), (18, 40), (18, 51), (19, 51), (19, 56), (20, 29), (20, 37), (21, 29), (21, 45), (22, 23), (22, 26), (22, 27), (22, 49), (23, 25), (23, 28), (23, 40), (24, 26), (24, 35), (24, 49), (25, 27), (26, 28), (26, 56), (27, 44), (27, 52), (28, 33), (29, 57), (30, 32), (30, 47), (31, 43), (31, 55), (32, 36), (33, 40), (33, 51), (34, 38), (35, 56), (36, 42), (37, 42), (37, 57), (38, 55), (39, 41), (41, 54), (43, 48), (44, 50), (44, 54), (45, 53), (46, 49), (46, 51), (47, 48), (47, 51), (48, 50), (49, 52), (50, 53), (51, 52), (53, 54)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro E rfl ⟨col, h⟩
  have e0_4 : col 0 ≠ col 4 := h (0, 4) (by decide)
  have e0_25 : col 0 ≠ col 25 := h (0, 25) (by decide)
  have e0_35 : col 0 ≠ col 35 := h (0, 35) (by decide)
  have e0_40 : col 0 ≠ col 40 := h (0, 40) (by decide)
  have e1_10 : col 1 ≠ col 10 := h (1, 10) (by decide)
  have e1_13 : col 1 ≠ col 13 := h (1, 13) (by decide)
  have e1_43 : col 1 ≠ col 43 := h (1, 43) (by decide)
  have e1_47 : col 1 ≠ col 47 := h (1, 47) (by decide)
  have e2_7 : col 2 ≠ col 7 := h (2, 7) (by decide)
  have e2_11 : col 2 ≠ col 11 := h (2, 11) (by decide)
  have e2_14 : col 2 ≠ col 14 := h (2, 14) (by decide)
  have e2_43 : col 2 ≠ col 43 := h (2, 43) (by decide)
  have e3_5 : col 3 ≠ col 5 := h (3, 5) (by decide)
  have e3_16 : col 3 ≠ col 16 := h (3, 16) (by decide)
  have e3_45 : col 3 ≠ col 45 := h (3, 45) (by decide)
  have e4_18 : col 4 ≠ col 18 := h (4, 18) (by decide)
  have e4_24 : col 4 ≠ col 24 := h (4, 24) (by decide)
  have e4_46 : col 4 ≠ col 46 := h (4, 46) (by decide)
  have e5_6 : col 5 ≠ col 6 := h (5, 6) (by decide)
  have e5_34 : col 5 ≠ col 34 := h (5, 34) (by decide)
  have e5_53 : col 5 ≠ col 53 := h (5, 53) (by decide)
  have e6_38 : col 6 ≠ col 38 := h (6, 38) (by decide)
  have e6_39 : col 6 ≠ col 39 := h (6, 39) (by decide)
  have e6_54 : col 6 ≠ col 54 := h (6, 54) (by decide)
  have e7_15 : col 7 ≠ col 15 := h (7, 15) (by decide)
  have e7_48 : col 7 ≠ col 48 := h (7, 48) (by decide)
  have e7_57 : col 7 ≠ col 57 := h (7, 57) (by decide)
  have e8_28 : col 8 ≠ col 28 := h (8, 28) (by decide)
  have e8_51 : col 8 ≠ col 51 := h (8, 51) (by decide)
  have e8_56 : col 8 ≠ col 56 := h (8, 56) (by decide)
  have e9_14 : col 9 ≠ col 14 := h (9, 14) (by decide)
  have e9_36 : col 9 ≠ col 36 := h (9, 36) (by decide)
  have e9_37 : col 9 ≠ col 37 := h (9, 37) (by decide)
  have e9_41 : col 9 ≠ col 41 := h (9, 41) (by decide)
  have e10_16 : col 10 ≠ col 16 := h (10, 16) (by decide)
  have e10_31 : col 10 ≠ col 31 := h (10, 31) (by decide)
  have e11_31 : col 11 ≠ col 31 := h (11, 31) (by decide)
  have e11_38 : col 11 ≠ col 38 := h (11, 38) (by decide)
  have e11_39 : col 11 ≠ col 39 := h (11, 39) (by decide)
  have e12_19 : col 12 ≠ col 19 := h (12, 19) (by decide)
  have e12_25 : col 12 ≠ col 25 := h (12, 25) (by decide)
  have e12_35 : col 12 ≠ col 35 := h (12, 35) (by decide)
  have e12_47 : col 12 ≠ col 47 := h (12, 47) (by decide)
  have e13_16 : col 13 ≠ col 16 := h (13, 16) (by decide)
  have e13_30 : col 13 ≠ col 30 := h (13, 30) (by decide)
  have e14_39 : col 14 ≠ col 39 := h (14, 39) (by decide)
  have e14_57 : col 14 ≠ col 57 := h (14, 57) (by decide)
  have e15_29 : col 15 ≠ col 29 := h (15, 29) (by decide)
  have e15_45 : col 15 ≠ col 45 := h (15, 45) (by decide)
  have e15_50 : col 15 ≠ col 50 := h (15, 50) (by decide)
  have e16_20 : col 16 ≠ col 20 := h (16, 20) (by decide)
  have e16_21 : col 16 ≠ col 21 := h (16, 21) (by decide)
  have e16_32 : col 16 ≠ col 32 := h (16, 32) (by decide)
  have e16_34 : col 16 ≠ col 34 := h (16, 34) (by decide)
  have e16_42 : col 16 ≠ col 42 := h (16, 42) (by decide)
  have e16_55 : col 16 ≠ col 55 := h (16, 55) (by decide)
  have e17_30 : col 17 ≠ col 30 := h (17, 30) (by decide)
  have e17_36 : col 17 ≠ col 36 := h (17, 36) (by decide)
  have e17_41 : col 17 ≠ col 41 := h (17, 41) (by decide)
  have e17_44 : col 17 ≠ col 44 := h (17, 44) (by decide)
  have e18_40 : col 18 ≠ col 40 := h (18, 40) (by decide)
  have e18_51 : col 18 ≠ col 51 := h (18, 51) (by decide)
  have e19_51 : col 19 ≠ col 51 := h (19, 51) (by decide)
  have e19_56 : col 19 ≠ col 56 := h (19, 56) (by decide)
  have e20_29 : col 20 ≠ col 29 := h (20, 29) (by decide)
  have e20_37 : col 20 ≠ col 37 := h (20, 37) (by decide)
  have e21_29 : col 21 ≠ col 29 := h (21, 29) (by decide)
  have e21_45 : col 21 ≠ col 45 := h (21, 45) (by decide)
  have e22_23 : col 22 ≠ col 23 := h (22, 23) (by decide)
  have e22_26 : col 22 ≠ col 26 := h (22, 26) (by decide)
  have e22_27 : col 22 ≠ col 27 := h (22, 27) (by decide)
  have e22_49 : col 22 ≠ col 49 := h (22, 49) (by decide)
  have e23_25 : col 23 ≠ col 25 := h (23, 25) (by decide)
  have e23_28 : col 23 ≠ col 28 := h (23, 28) (by decide)
  have e23_40 : col 23 ≠ col 40 := h (23, 40) (by decide)
  have e24_26 : col 24 ≠ col 26 := h (24, 26) (by decide)
  have e24_35 : col 24 ≠ col 35 := h (24, 35) (by decide)
  have e24_49 : col 24 ≠ col 49 := h (24, 49) (by decide)
  have e25_27 : col 25 ≠ col 27 := h (25, 27) (by decide)
  have e26_28 : col 26 ≠ col 28 := h (26, 28) (by decide)
  have e26_56 : col 26 ≠ col 56 := h (26, 56) (by decide)
  have e27_44 : col 27 ≠ col 44 := h (27, 44) (by decide)
  have e27_52 : col 27 ≠ col 52 := h (27, 52) (by decide)
  have e28_33 : col 28 ≠ col 33 := h (28, 33) (by decide)
  have e29_57 : col 29 ≠ col 57 := h (29, 57) (by decide)
  have e30_32 : col 30 ≠ col 32 := h (30, 32) (by decide)
  have e30_47 : col 30 ≠ col 47 := h (30, 47) (by decide)
  have e31_43 : col 31 ≠ col 43 := h (31, 43) (by decide)
  have e31_55 : col 31 ≠ col 55 := h (31, 55) (by decide)
  have e32_36 : col 32 ≠ col 36 := h (32, 36) (by decide)
  have e33_40 : col 33 ≠ col 40 := h (33, 40) (by decide)
  have e33_51 : col 33 ≠ col 51 := h (33, 51) (by decide)
  have e34_38 : col 34 ≠ col 38 := h (34, 38) (by decide)
  have e35_56 : col 35 ≠ col 56 := h (35, 56) (by decide)
  have e36_42 : col 36 ≠ col 42 := h (36, 42) (by decide)
  have e37_42 : col 37 ≠ col 42 := h (37, 42) (by decide)
  have e37_57 : col 37 ≠ col 57 := h (37, 57) (by decide)
  have e38_55 : col 38 ≠ col 55 := h (38, 55) (by decide)
  have e39_41 : col 39 ≠ col 41 := h (39, 41) (by decide)
  have e41_54 : col 41 ≠ col 54 := h (41, 54) (by decide)
  have e43_48 : col 43 ≠ col 48 := h (43, 48) (by decide)
  have e44_50 : col 44 ≠ col 50 := h (44, 50) (by decide)
  have e44_54 : col 44 ≠ col 54 := h (44, 54) (by decide)
  have e45_53 : col 45 ≠ col 53 := h (45, 53) (by decide)
  have e46_49 : col 46 ≠ col 49 := h (46, 49) (by decide)
  have e46_51 : col 46 ≠ col 51 := h (46, 51) (by decide)
  have e47_48 : col 47 ≠ col 48 := h (47, 48) (by decide)
  have e47_51 : col 47 ≠ col 51 := h (47, 51) (by decide)
  have e48_50 : col 48 ≠ col 50 := h (48, 50) (by decide)
  have e49_52 : col 49 ≠ col 52 := h (49, 52) (by decide)
  have e50_53 : col 50 ≠ col 53 := h (50, 53) (by decide)
  have e51_52 : col 51 ≠ col 52 := h (51, 52) (by decide)
  have e53_54 : col 53 ≠ col 54 := h (53, 54) (by decide)
  clear h
  have side0 : col 27 = col 47 := by
    by_contra hh
    have e27_47 : col 27 ≠ col 47 := hh
    have q0 := square e0_4 e4_18 e18_40 e0_40.symm
    have q1 := square e24_35.symm e4_24.symm e0_4.symm e0_35
    have q2 := square e0_25 e12_25.symm e12_35 e0_35.symm
    have q3 := square e23_40.symm e23_25 e0_25.symm e0_40
    have q4 := square e46_51 e18_51.symm e4_18.symm e4_46
    have q5 := square e4_24 e24_49 e46_49.symm e4_46.symm
    have q6 := square e33_51.symm e33_40 e18_40.symm e18_51
    have q7 := square e33_40.symm e28_33.symm e23_28.symm e23_40
    have q8 := square e8_28 e28_33 e33_51 e8_51.symm
    have q9 := square e46_49 e49_52 e51_52.symm e46_51.symm
    have q10 := square e26_56.symm e26_28 e8_28.symm e8_56
    have q11 := square e8_51 e19_51.symm e19_56 e8_56.symm
    have q12 := square e12_19 e19_56 e35_56.symm e12_35.symm
    have q13 := square e35_56 e26_56.symm e24_26.symm e24_35
    have q14 := square e12_19 e19_51 e47_51.symm e12_47.symm
    have q15 := square e12_25 e25_27 e27_47 e12_47.symm
    have q16 := square e27_47 e47_51 e51_52 e27_52.symm
    have q17 := square e25_27.symm e23_25.symm e22_23.symm e22_27
    have q18 := square e22_23 e23_28 e26_28.symm e22_26.symm
    have q19 := square e24_49.symm e24_26 e22_26.symm e22_49
    have q20 := square e22_27 e27_52 e49_52.symm e22_49.symm
    have oddSum : 2 * (rise (col 56) (col 26) + rise (col 19) (col 56) + rise (col 12) (col 19) + rise (col 47) (col 12) + rise (col 27) (col 47) + rise (col 22) (col 27) + rise (col 26) (col 22)) = 7 := by
      linear_combination q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7 + q8 + q9 + q10 + q11 + q12 + q13 + q14 + q15 + q16 + q17 + q18 + q19 + q20
        - (reverseRise e0_4)
        - (reverseRise e0_25)
        - (reverseRise e0_35)
        - (reverseRise e0_40)
        - (reverseRise e4_18)
        - (reverseRise e4_24)
        - (reverseRise e4_46)
        - (reverseRise e8_28)
        - (reverseRise e8_51)
        - (reverseRise e8_56)
        - (reverseRise e12_25)
        - (reverseRise e12_35)
        - (reverseRise e18_40)
        - (reverseRise e18_51)
        - (reverseRise e19_51)
        - (reverseRise e22_23)
        - (reverseRise e22_49)
        - (reverseRise e23_25)
        - (reverseRise e23_28)
        - (reverseRise e23_40)
        - (reverseRise e24_26)
        - (reverseRise e24_35)
        - (reverseRise e24_49)
        - (reverseRise e25_27)
        - (reverseRise e26_28)
        - (reverseRise e27_52)
        - (reverseRise e28_33)
        - (reverseRise e33_40)
        - (reverseRise e33_51)
        - (reverseRise e35_56)
        - (reverseRise e46_49)
        - (reverseRise e46_51)
        - (reverseRise e47_51)
        - (reverseRise e49_52)
        - (reverseRise e51_52)
    exact (show ∀ n : ℤ, 2 * n ≠ 7 by omega) _ oddSum
  have side1 : col 44 = col 47 := by
    by_contra hh
    have e44_47 : col 44 ≠ col 47 := hh
    have q0 := square e1_10 e10_16 e13_16.symm e1_13.symm
    have q1 := square e31_43.symm e10_31.symm e1_10.symm e1_43
    have q2 := square e31_55 e16_55.symm e10_16.symm e10_31
    have q3 := square e1_13 e13_30 e30_47 e1_47.symm
    have q4 := square e47_48 e43_48.symm e1_43.symm e1_47
    have q5 := square e13_16 e16_32 e30_32.symm e13_30.symm
    have q6 := square e43_48 e7_48.symm e2_7.symm e2_43
    have q7 := square e2_11 e11_31 e31_43 e2_43.symm
    have q8 := square e38_55 e31_55.symm e11_31.symm e11_38
    have q9 := square e38_55.symm e34_38.symm e16_34.symm e16_55
    have q10 := square e2_7 e7_57 e14_57.symm e2_14.symm
    have q11 := square e14_39 e11_39.symm e2_11.symm e2_14
    have q12 := square e6_38 e11_38.symm e11_39 e6_39.symm
    have q13 := square e34_38 e6_38.symm e5_6.symm e5_34
    have q14 := square e16_34 e5_34.symm e3_5.symm e3_16
    have q15 := square e3_5 e5_53 e45_53.symm e3_45.symm
    have q16 := square e21_45.symm e16_21.symm e3_16.symm e3_45
    have q17 := square e5_6 e6_54 e53_54.symm e5_53.symm
    have q18 := square e6_39 e39_41 e41_54 e6_54.symm
    have q19 := square e39_41.symm e14_39.symm e9_14.symm e9_41
    have q20 := square e9_14 e14_57 e37_57.symm e9_37.symm
    have q21 := square e7_15 e15_29 e29_57 e7_57.symm
    have q22 := square e48_50 e15_50.symm e7_15.symm e7_48
    have q23 := square e15_29 e21_29.symm e21_45 e15_45.symm
    have q24 := square e15_45 e45_53 e50_53.symm e15_50.symm
    have q25 := square e21_29 e20_29.symm e16_20.symm e16_21
    have q26 := square e37_57 e29_57.symm e20_29.symm e20_37
    have q27 := square e16_20 e20_37 e37_42 e16_42.symm
    have q28 := square e9_36 e36_42 e37_42.symm e9_37.symm
    have q29 := square e36_42.symm e32_36.symm e16_32.symm e16_42
    have q30 := square e9_36 e17_36.symm e17_41 e9_41.symm
    have q31 := square e17_30 e30_32 e32_36 e17_36.symm
    have q32 := square e44_47 e30_47.symm e17_30.symm e17_44
    have q33 := square e44_54 e41_54.symm e17_41.symm e17_44
    have q34 := square e48_50.symm e47_48.symm e44_47.symm e44_50
    have q35 := square e44_50 e50_53 e53_54 e44_54.symm
    have oddSum : 2 * (rise (col 37) (col 9) + rise (col 15) (col 29) + rise (col 50) (col 15) + rise (col 29) (col 20) + rise (col 20) (col 37) + rise (col 9) (col 36) + rise (col 36) (col 17) + rise (col 17) (col 44) + rise (col 44) (col 50)) = 9 := by
      linear_combination q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7 + q8 + q9 + q10 + q11 + q12 + q13 + q14 + q15 + q16 + q17 + q18 + q19 + q20 + q21 + q22 + q23 + q24 + q25 + q26 + q27 + q28 + q29 + q30 + q31 + q32 + q33 + q34 + q35
        - (reverseRise e1_10)
        - (reverseRise e1_13)
        - (reverseRise e1_43)
        - (reverseRise e1_47)
        - (reverseRise e2_7)
        - (reverseRise e2_11)
        - (reverseRise e2_14)
        - (reverseRise e2_43)
        - (reverseRise e3_5)
        - (reverseRise e3_16)
        - (reverseRise e3_45)
        - (reverseRise e5_6)
        - (reverseRise e5_34)
        - (reverseRise e5_53)
        - (reverseRise e6_38)
        - (reverseRise e6_39)
        - (reverseRise e6_54)
        - (reverseRise e7_15)
        - (reverseRise e7_48)
        - (reverseRise e7_57)
        - (reverseRise e9_14)
        - (reverseRise e9_41)
        - (reverseRise e10_16)
        - (reverseRise e10_31)
        - (reverseRise e11_31)
        - (reverseRise e11_38)
        - (reverseRise e11_39)
        - (reverseRise e13_16)
        - (reverseRise e13_30)
        - (reverseRise e14_39)
        - (reverseRise e14_57)
        - (reverseRise e15_45)
        - (reverseRise e16_20)
        - (reverseRise e16_21)
        - (reverseRise e16_32)
        - (reverseRise e16_34)
        - (reverseRise e16_42)
        - (reverseRise e16_55)
        - (reverseRise e17_30)
        - (reverseRise e17_41)
        - (reverseRise e21_29)
        - (reverseRise e21_45)
        - (reverseRise e29_57)
        - (reverseRise e30_32)
        - (reverseRise e30_47)
        - (reverseRise e31_43)
        - (reverseRise e31_55)
        - (reverseRise e32_36)
        - (reverseRise e34_38)
        - (reverseRise e36_42)
        - (reverseRise e37_42)
        - (reverseRise e37_57)
        - (reverseRise e38_55)
        - (reverseRise e39_41)
        - (reverseRise e41_54)
        - (reverseRise e43_48)
        - (reverseRise e44_54)
        - (reverseRise e45_53)
        - (reverseRise e47_48)
        - (reverseRise e48_50)
        - (reverseRise e50_53)
        - (reverseRise e53_54)
        - (reverseRise e44_47)
    exact (show ∀ n : ℤ, 2 * n ≠ 9 by omega) _ oddSum
  exact e27_44 (side0.trans side1.symm)
