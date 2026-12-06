import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27677

def d (u v : Fin 3) : ℤ := if v = u + 1 then 1 else -1

def pot (a u : Fin 3) : ℤ := if u = a + 1 then 1 else 0

theorem pm : ∀ u v : Fin 3, d u v % 2 = 1 := by decide

theorem swap : ∀ u v m m' : Fin 3, u ≠ m → m ≠ v → u ≠ m' → m' ≠ v →
    d u m + d m v = d u m' + d m' v := by decide

theorem top : ∀ a u v m : Fin 3, u ≠ a → v ≠ a → u ≠ m → m ≠ v →
    d u m + d m v = 2 * (pot a v - pot a u) := by decide

end PEqualNP.Outside.L_lib_27677

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_27677 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 7), (0, 27), (0, 32), (0, 50), (1, 12), (1, 29), (1, 49), (1, 50), (2, 16), (2, 22), (2, 35), (2, 40), (3, 23), (3, 28), (3, 52), (4, 11), (4, 25), (4, 37), (4, 48), (5, 8), (5, 10), (5, 21), (5, 30), (6, 28), (6, 52), (6, 56), (7, 9), (7, 34), (8, 20), (8, 37), (8, 48), (9, 27), (9, 44), (9, 47), (10, 20), (10, 34), (11, 16), (11, 39), (11, 40), (12, 13), (12, 24), (12, 52), (13, 18), (13, 33), (13, 45), (14, 15), (14, 19), (14, 23), (14, 28), (15, 29), (15, 31), (16, 51), (16, 53), (17, 25), (17, 26), (17, 37), (17, 55), (18, 20), (18, 34), (19, 36), (19, 52), (20, 33), (21, 34), (21, 38), (22, 27), (22, 49), (22, 50), (23, 31), (23, 54), (24, 32), (24, 45), (24, 50), (25, 40), (25, 46), (26, 46), (26, 51), (26, 53), (27, 35), (28, 36), (29, 46), (29, 51), (30, 37), (30, 38), (30, 55), (31, 41), (31, 43), (32, 34), (33, 48), (33, 52), (34, 44), (34, 45), (35, 47), (35, 53), (36, 42), (36, 56), (38, 44), (38, 47), (39, 48), (39, 51), (39, 52), (40, 49), (41, 52), (41, 56), (42, 43), (42, 52), (43, 54), (43, 56), (46, 49), (47, 55), (52, 54), (53, 55)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have n0_7 : col 0 ≠ col 7 := h (0, 7) (by decide)
  have n0_27 : col 0 ≠ col 27 := h (0, 27) (by decide)
  have n0_32 : col 0 ≠ col 32 := h (0, 32) (by decide)
  have n0_50 : col 0 ≠ col 50 := h (0, 50) (by decide)
  have n1_12 : col 1 ≠ col 12 := h (1, 12) (by decide)
  have n1_29 : col 1 ≠ col 29 := h (1, 29) (by decide)
  have n1_49 : col 1 ≠ col 49 := h (1, 49) (by decide)
  have n1_50 : col 1 ≠ col 50 := h (1, 50) (by decide)
  have n2_16 : col 2 ≠ col 16 := h (2, 16) (by decide)
  have n2_22 : col 2 ≠ col 22 := h (2, 22) (by decide)
  have n2_35 : col 2 ≠ col 35 := h (2, 35) (by decide)
  have n2_40 : col 2 ≠ col 40 := h (2, 40) (by decide)
  have n3_23 : col 3 ≠ col 23 := h (3, 23) (by decide)
  have n3_28 : col 3 ≠ col 28 := h (3, 28) (by decide)
  have n3_52 : col 3 ≠ col 52 := h (3, 52) (by decide)
  have n4_11 : col 4 ≠ col 11 := h (4, 11) (by decide)
  have n4_25 : col 4 ≠ col 25 := h (4, 25) (by decide)
  have n4_37 : col 4 ≠ col 37 := h (4, 37) (by decide)
  have n4_48 : col 4 ≠ col 48 := h (4, 48) (by decide)
  have n5_8 : col 5 ≠ col 8 := h (5, 8) (by decide)
  have n5_10 : col 5 ≠ col 10 := h (5, 10) (by decide)
  have n5_21 : col 5 ≠ col 21 := h (5, 21) (by decide)
  have n5_30 : col 5 ≠ col 30 := h (5, 30) (by decide)
  have n6_28 : col 6 ≠ col 28 := h (6, 28) (by decide)
  have n6_52 : col 6 ≠ col 52 := h (6, 52) (by decide)
  have n6_56 : col 6 ≠ col 56 := h (6, 56) (by decide)
  have n7_9 : col 7 ≠ col 9 := h (7, 9) (by decide)
  have n7_34 : col 7 ≠ col 34 := h (7, 34) (by decide)
  have n8_20 : col 8 ≠ col 20 := h (8, 20) (by decide)
  have n8_37 : col 8 ≠ col 37 := h (8, 37) (by decide)
  have n8_48 : col 8 ≠ col 48 := h (8, 48) (by decide)
  have n9_27 : col 9 ≠ col 27 := h (9, 27) (by decide)
  have n9_44 : col 9 ≠ col 44 := h (9, 44) (by decide)
  have n9_47 : col 9 ≠ col 47 := h (9, 47) (by decide)
  have n10_20 : col 10 ≠ col 20 := h (10, 20) (by decide)
  have n10_34 : col 10 ≠ col 34 := h (10, 34) (by decide)
  have n11_16 : col 11 ≠ col 16 := h (11, 16) (by decide)
  have n11_39 : col 11 ≠ col 39 := h (11, 39) (by decide)
  have n11_40 : col 11 ≠ col 40 := h (11, 40) (by decide)
  have n12_13 : col 12 ≠ col 13 := h (12, 13) (by decide)
  have n12_24 : col 12 ≠ col 24 := h (12, 24) (by decide)
  have n12_52 : col 12 ≠ col 52 := h (12, 52) (by decide)
  have n13_18 : col 13 ≠ col 18 := h (13, 18) (by decide)
  have n13_33 : col 13 ≠ col 33 := h (13, 33) (by decide)
  have n13_45 : col 13 ≠ col 45 := h (13, 45) (by decide)
  have n14_15 : col 14 ≠ col 15 := h (14, 15) (by decide)
  have n14_19 : col 14 ≠ col 19 := h (14, 19) (by decide)
  have n14_23 : col 14 ≠ col 23 := h (14, 23) (by decide)
  have n14_28 : col 14 ≠ col 28 := h (14, 28) (by decide)
  have n15_29 : col 15 ≠ col 29 := h (15, 29) (by decide)
  have n15_31 : col 15 ≠ col 31 := h (15, 31) (by decide)
  have n16_51 : col 16 ≠ col 51 := h (16, 51) (by decide)
  have n16_53 : col 16 ≠ col 53 := h (16, 53) (by decide)
  have n17_25 : col 17 ≠ col 25 := h (17, 25) (by decide)
  have n17_26 : col 17 ≠ col 26 := h (17, 26) (by decide)
  have n17_37 : col 17 ≠ col 37 := h (17, 37) (by decide)
  have n17_55 : col 17 ≠ col 55 := h (17, 55) (by decide)
  have n18_20 : col 18 ≠ col 20 := h (18, 20) (by decide)
  have n18_34 : col 18 ≠ col 34 := h (18, 34) (by decide)
  have n19_36 : col 19 ≠ col 36 := h (19, 36) (by decide)
  have n19_52 : col 19 ≠ col 52 := h (19, 52) (by decide)
  have n20_33 : col 20 ≠ col 33 := h (20, 33) (by decide)
  have n21_34 : col 21 ≠ col 34 := h (21, 34) (by decide)
  have n21_38 : col 21 ≠ col 38 := h (21, 38) (by decide)
  have n22_27 : col 22 ≠ col 27 := h (22, 27) (by decide)
  have n22_49 : col 22 ≠ col 49 := h (22, 49) (by decide)
  have n22_50 : col 22 ≠ col 50 := h (22, 50) (by decide)
  have n23_31 : col 23 ≠ col 31 := h (23, 31) (by decide)
  have n23_54 : col 23 ≠ col 54 := h (23, 54) (by decide)
  have n24_32 : col 24 ≠ col 32 := h (24, 32) (by decide)
  have n24_45 : col 24 ≠ col 45 := h (24, 45) (by decide)
  have n24_50 : col 24 ≠ col 50 := h (24, 50) (by decide)
  have n25_40 : col 25 ≠ col 40 := h (25, 40) (by decide)
  have n25_46 : col 25 ≠ col 46 := h (25, 46) (by decide)
  have n26_46 : col 26 ≠ col 46 := h (26, 46) (by decide)
  have n26_51 : col 26 ≠ col 51 := h (26, 51) (by decide)
  have n26_53 : col 26 ≠ col 53 := h (26, 53) (by decide)
  have n27_35 : col 27 ≠ col 35 := h (27, 35) (by decide)
  have n28_36 : col 28 ≠ col 36 := h (28, 36) (by decide)
  have n29_46 : col 29 ≠ col 46 := h (29, 46) (by decide)
  have n29_51 : col 29 ≠ col 51 := h (29, 51) (by decide)
  have n30_37 : col 30 ≠ col 37 := h (30, 37) (by decide)
  have n30_38 : col 30 ≠ col 38 := h (30, 38) (by decide)
  have n30_55 : col 30 ≠ col 55 := h (30, 55) (by decide)
  have n31_41 : col 31 ≠ col 41 := h (31, 41) (by decide)
  have n31_43 : col 31 ≠ col 43 := h (31, 43) (by decide)
  have n32_34 : col 32 ≠ col 34 := h (32, 34) (by decide)
  have n33_48 : col 33 ≠ col 48 := h (33, 48) (by decide)
  have n33_52 : col 33 ≠ col 52 := h (33, 52) (by decide)
  have n34_44 : col 34 ≠ col 44 := h (34, 44) (by decide)
  have n34_45 : col 34 ≠ col 45 := h (34, 45) (by decide)
  have n35_47 : col 35 ≠ col 47 := h (35, 47) (by decide)
  have n35_53 : col 35 ≠ col 53 := h (35, 53) (by decide)
  have n36_42 : col 36 ≠ col 42 := h (36, 42) (by decide)
  have n36_56 : col 36 ≠ col 56 := h (36, 56) (by decide)
  have n38_44 : col 38 ≠ col 44 := h (38, 44) (by decide)
  have n38_47 : col 38 ≠ col 47 := h (38, 47) (by decide)
  have n39_48 : col 39 ≠ col 48 := h (39, 48) (by decide)
  have n39_51 : col 39 ≠ col 51 := h (39, 51) (by decide)
  have n39_52 : col 39 ≠ col 52 := h (39, 52) (by decide)
  have n40_49 : col 40 ≠ col 49 := h (40, 49) (by decide)
  have n41_52 : col 41 ≠ col 52 := h (41, 52) (by decide)
  have n41_56 : col 41 ≠ col 56 := h (41, 56) (by decide)
  have n42_43 : col 42 ≠ col 43 := h (42, 43) (by decide)
  have n42_52 : col 42 ≠ col 52 := h (42, 52) (by decide)
  have n43_54 : col 43 ≠ col 54 := h (43, 54) (by decide)
  have n43_56 : col 43 ≠ col 56 := h (43, 56) (by decide)
  have n46_49 : col 46 ≠ col 49 := h (46, 49) (by decide)
  have n47_55 : col 47 ≠ col 55 := h (47, 55) (by decide)
  have n52_54 : col 52 ≠ col 54 := h (52, 54) (by decide)
  have n53_55 : col 53 ≠ col 55 := h (53, 55) (by decide)
  have hA : col 52 = col 15 := by
    by_contra hne
    have q1 := PEqualNP.Outside.L_lib_27677.swap (col 28) (col 23) (col 3) (col 14) n3_28.symm n3_23 n14_28.symm n14_23
    have q2 := PEqualNP.Outside.L_lib_27677.pm (col 14) (col 23)
    have q3 := PEqualNP.Outside.L_lib_27677.swap (col 14) (col 31) (col 15) (col 23) n14_15 n15_31 n14_23 n23_31
    have q4 := PEqualNP.Outside.L_lib_27677.pm (col 23) (col 31)
    have q5 := PEqualNP.Outside.L_lib_27677.swap (col 23) (col 43) (col 54) (col 31) n23_54 n43_54.symm n23_31 n31_43
    have q6 := PEqualNP.Outside.L_lib_27677.pm (col 31) (col 43)
    have q7 := PEqualNP.Outside.L_lib_27677.swap (col 31) (col 56) (col 41) (col 43) n31_41 n41_56 n31_43 n43_56
    have q8 := PEqualNP.Outside.L_lib_27677.pm (col 43) (col 56)
    have q9 := PEqualNP.Outside.L_lib_27677.swap (col 43) (col 36) (col 42) (col 56) n42_43.symm n36_42.symm n43_56 n36_56.symm
    have q10 := PEqualNP.Outside.L_lib_27677.pm (col 56) (col 36)
    have q11 := PEqualNP.Outside.L_lib_27677.swap (col 56) (col 28) (col 6) (col 36) n6_56.symm n6_28 n36_56.symm n28_36.symm
    have q12 := PEqualNP.Outside.L_lib_27677.pm (col 36) (col 28)
    have q13 := PEqualNP.Outside.L_lib_27677.swap (col 36) (col 14) (col 19) (col 28) n19_36.symm n14_19.symm n28_36.symm n14_28.symm
    have q14 := PEqualNP.Outside.L_lib_27677.pm (col 28) (col 14)
    have q15 := PEqualNP.Outside.L_lib_27677.top (col 52) (col 19) (col 15) (col 14) n19_52 (Ne.symm hne) n14_19.symm n14_15
    have q16 := PEqualNP.Outside.L_lib_27677.top (col 52) (col 3) (col 54) (col 23) n3_52 n52_54.symm n3_23 n23_54
    have q17 := PEqualNP.Outside.L_lib_27677.top (col 52) (col 15) (col 41) (col 31) (Ne.symm hne) n41_52 n15_31 n31_41
    have q18 := PEqualNP.Outside.L_lib_27677.top (col 52) (col 54) (col 42) (col 43) n52_54.symm n42_52 n43_54.symm n42_43.symm
    have q19 := PEqualNP.Outside.L_lib_27677.top (col 52) (col 41) (col 6) (col 56) n41_52 n6_52 n41_56 n6_56.symm
    have q20 := PEqualNP.Outside.L_lib_27677.top (col 52) (col 42) (col 19) (col 36) n42_52 n19_52 n36_42.symm n19_36.symm
    have q21 := PEqualNP.Outside.L_lib_27677.top (col 52) (col 6) (col 3) (col 28) n6_52 n3_52 n6_28 n3_28.symm
    omega
  have hB : col 52 = col 29 := by
    by_contra hne
    have q1 := PEqualNP.Outside.L_lib_27677.swap (col 40) (col 16) (col 2) (col 11) n2_40.symm n2_16 n11_40.symm n11_16
    have q2 := PEqualNP.Outside.L_lib_27677.pm (col 11) (col 16)
    have q3 := PEqualNP.Outside.L_lib_27677.swap (col 11) (col 51) (col 39) (col 16) n11_39 n39_51 n11_16 n16_51
    have q4 := PEqualNP.Outside.L_lib_27677.pm (col 16) (col 51)
    have q5 := PEqualNP.Outside.L_lib_27677.swap (col 16) (col 26) (col 53) (col 51) n16_53 n26_53.symm n16_51 n26_51.symm
    have q6 := PEqualNP.Outside.L_lib_27677.pm (col 51) (col 26)
    have q7 := PEqualNP.Outside.L_lib_27677.swap (col 51) (col 46) (col 29) (col 26) n29_51.symm n29_46 n26_51.symm n26_46
    have q8 := PEqualNP.Outside.L_lib_27677.pm (col 26) (col 46)
    have q9 := PEqualNP.Outside.L_lib_27677.swap (col 26) (col 25) (col 17) (col 46) n17_26.symm n17_25 n26_46 n25_46.symm
    have q10 := PEqualNP.Outside.L_lib_27677.pm (col 46) (col 25)
    have q11 := PEqualNP.Outside.L_lib_27677.swap (col 46) (col 40) (col 49) (col 25) n46_49 n40_49.symm n25_46.symm n25_40
    have q12 := PEqualNP.Outside.L_lib_27677.pm (col 25) (col 40)
    have q13 := PEqualNP.Outside.L_lib_27677.swap (col 25) (col 11) (col 4) (col 40) n4_25.symm n4_11 n25_40 n11_40.symm
    have q14 := PEqualNP.Outside.L_lib_27677.pm (col 40) (col 11)
    have q15 := PEqualNP.Outside.L_lib_27677.swap (col 4) (col 39) (col 48) (col 11) n4_48 n39_48.symm n4_11 n11_39
    have q16 := PEqualNP.Outside.L_lib_27677.swap (col 2) (col 53) (col 35) (col 16) n2_35 n35_53 n2_16 n16_53
    have q17 := PEqualNP.Outside.L_lib_27677.swap (col 39) (col 29) (col 52) (col 51) n39_52 hne n39_51 n29_51.symm
    have q18 := PEqualNP.Outside.L_lib_27677.swap (col 53) (col 17) (col 55) (col 26) n53_55 n17_55.symm n26_53.symm n17_26.symm
    have q19 := PEqualNP.Outside.L_lib_27677.swap (col 29) (col 49) (col 1) (col 46) n1_29.symm n1_49 n29_46 n46_49
    have q20 := PEqualNP.Outside.L_lib_27677.swap (col 17) (col 4) (col 37) (col 25) n17_37 n4_37.symm n17_25 n4_25.symm
    have q21 := PEqualNP.Outside.L_lib_27677.swap (col 49) (col 2) (col 22) (col 40) n22_49.symm n2_22.symm n40_49.symm n2_40.symm
    have q22 := PEqualNP.Outside.L_lib_27677.swap (col 22) (col 35) (col 27) (col 2) n22_27 n27_35 n2_22.symm n2_35
    have q23 := PEqualNP.Outside.L_lib_27677.swap (col 48) (col 52) (col 33) (col 39) n33_48.symm n33_52 n39_48.symm n39_52
    have q24 := PEqualNP.Outside.L_lib_27677.swap (col 35) (col 55) (col 47) (col 53) n35_47 n47_55 n35_53 n53_55
    have q25 := PEqualNP.Outside.L_lib_27677.swap (col 52) (col 1) (col 12) (col 29) n12_52.symm n1_12.symm hne n1_29.symm
    have q26 := PEqualNP.Outside.L_lib_27677.swap (col 55) (col 37) (col 30) (col 17) n30_55.symm n30_37 n17_55.symm n17_37
    have q27 := PEqualNP.Outside.L_lib_27677.swap (col 1) (col 22) (col 50) (col 49) n1_50 n22_50.symm n1_49 n22_49.symm
    have q28 := PEqualNP.Outside.L_lib_27677.swap (col 37) (col 48) (col 8) (col 4) n8_37.symm n8_48 n4_37.symm n4_48
    have q29 := PEqualNP.Outside.L_lib_27677.swap (col 8) (col 33) (col 20) (col 48) n8_20 n20_33 n8_48 n33_48.symm
    have q30 := PEqualNP.Outside.L_lib_27677.swap (col 27) (col 47) (col 9) (col 35) n9_27.symm n9_47 n27_35 n35_47
    have q31 := PEqualNP.Outside.L_lib_27677.swap (col 33) (col 12) (col 13) (col 52) n13_33.symm n12_13.symm n33_52 n12_52.symm
    have q32 := PEqualNP.Outside.L_lib_27677.swap (col 47) (col 30) (col 38) (col 55) n38_47.symm n30_38.symm n47_55 n30_55.symm
    have q33 := PEqualNP.Outside.L_lib_27677.swap (col 12) (col 50) (col 24) (col 1) n12_24 n24_50 n1_12.symm n1_50
    have q34 := PEqualNP.Outside.L_lib_27677.swap (col 30) (col 8) (col 5) (col 37) n5_30.symm n5_8 n30_37 n8_37.symm
    have q35 := PEqualNP.Outside.L_lib_27677.swap (col 50) (col 27) (col 0) (col 22) n0_50.symm n0_27 n22_50.symm n22_27
    have q36 := PEqualNP.Outside.L_lib_27677.swap (col 0) (col 9) (col 7) (col 27) n0_7 n7_9 n0_27 n9_27.symm
    have q37 := PEqualNP.Outside.L_lib_27677.swap (col 20) (col 13) (col 18) (col 33) n18_20.symm n13_18.symm n20_33 n13_33.symm
    have q38 := PEqualNP.Outside.L_lib_27677.swap (col 9) (col 38) (col 44) (col 47) n9_44 n38_44.symm n9_47 n38_47.symm
    have q39 := PEqualNP.Outside.L_lib_27677.swap (col 13) (col 24) (col 45) (col 12) n13_45 n24_45.symm n12_13.symm n12_24
    have q40 := PEqualNP.Outside.L_lib_27677.swap (col 38) (col 5) (col 21) (col 30) n21_38.symm n5_21.symm n30_38.symm n5_30.symm
    have q41 := PEqualNP.Outside.L_lib_27677.swap (col 24) (col 0) (col 32) (col 50) n24_32 n0_32.symm n24_50 n0_50.symm
    have q42 := PEqualNP.Outside.L_lib_27677.swap (col 5) (col 20) (col 10) (col 8) n5_10 n10_20 n5_8 n8_20
    have q43 := PEqualNP.Outside.L_lib_27677.top (col 34) (col 10) (col 18) (col 20) n10_34 n18_34 n10_20 n18_20.symm
    have q44 := PEqualNP.Outside.L_lib_27677.top (col 34) (col 7) (col 44) (col 9) n7_34 n34_44.symm n7_9 n9_44
    have q45 := PEqualNP.Outside.L_lib_27677.top (col 34) (col 18) (col 45) (col 13) n18_34 n34_45.symm n13_18.symm n13_45
    have q46 := PEqualNP.Outside.L_lib_27677.top (col 34) (col 44) (col 21) (col 38) n34_44.symm n21_34 n38_44.symm n21_38.symm
    have q47 := PEqualNP.Outside.L_lib_27677.top (col 34) (col 45) (col 32) (col 24) n34_45.symm n32_34 n24_45.symm n24_32
    have q48 := PEqualNP.Outside.L_lib_27677.top (col 34) (col 21) (col 10) (col 5) n21_34 n10_34 n5_21.symm n5_10
    have q49 := PEqualNP.Outside.L_lib_27677.top (col 34) (col 32) (col 7) (col 0) n32_34 n7_34 n0_32.symm n0_7
    omega
  exact n15_29 (hA.symm.trans hB)
