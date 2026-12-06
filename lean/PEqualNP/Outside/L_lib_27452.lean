import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27452

def d (u v : Fin 3) : ℤ := if v = u + 1 then 1 else -1

def pot (a u : Fin 3) : ℤ := if u = a + 1 then 1 else 0

theorem pm : ∀ u v : Fin 3, d u v % 2 = 1 := by decide

theorem swap : ∀ u v m m' : Fin 3, u ≠ m → m ≠ v → u ≠ m' → m' ≠ v →
    d u m + d m v = d u m' + d m' v := by decide

theorem top : ∀ a u v m : Fin 3, u ≠ a → v ≠ a → u ≠ m → m ≠ v →
    d u m + d m v = 2 * (pot a v - pot a u) := by decide

end PEqualNP.Outside.L_lib_27452

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_27452 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 19), (0, 35), (0, 36), (1, 4), (1, 5), (1, 16), (1, 18), (1, 35), (2, 7), (2, 23), (2, 29), (2, 31), (3, 15), (3, 16), (3, 21), (4, 6), (4, 30), (5, 18), (6, 9), (6, 13), (6, 36), (7, 15), (7, 27), (7, 28), (8, 24), (8, 25), (8, 28), (8, 34), (9, 11), (9, 21), (9, 24), (10, 17), (10, 25), (10, 26), (10, 27), (10, 28), (10, 32), (11, 14), (11, 33), (11, 36), (12, 19), (12, 22), (12, 26), (12, 27), (13, 24), (13, 30), (13, 34), (14, 16), (14, 20), (15, 31), (15, 37), (16, 22), (16, 23), (16, 25), (16, 26), (16, 30), (16, 31), (16, 33), (16, 34), (17, 32), (19, 20), (19, 29), (20, 22), (20, 36), (21, 33), (21, 37), (23, 35), (24, 37), (27, 29), (28, 37), (29, 35)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have n0_4 : col 0 ≠ col 4 := h (0, 4) (by decide)
  have n0_19 : col 0 ≠ col 19 := h (0, 19) (by decide)
  have n0_35 : col 0 ≠ col 35 := h (0, 35) (by decide)
  have n0_36 : col 0 ≠ col 36 := h (0, 36) (by decide)
  have n1_4 : col 1 ≠ col 4 := h (1, 4) (by decide)
  have n1_16 : col 1 ≠ col 16 := h (1, 16) (by decide)
  have n1_35 : col 1 ≠ col 35 := h (1, 35) (by decide)
  have n2_7 : col 2 ≠ col 7 := h (2, 7) (by decide)
  have n2_23 : col 2 ≠ col 23 := h (2, 23) (by decide)
  have n2_29 : col 2 ≠ col 29 := h (2, 29) (by decide)
  have n2_31 : col 2 ≠ col 31 := h (2, 31) (by decide)
  have n3_15 : col 3 ≠ col 15 := h (3, 15) (by decide)
  have n3_16 : col 3 ≠ col 16 := h (3, 16) (by decide)
  have n3_21 : col 3 ≠ col 21 := h (3, 21) (by decide)
  have n4_6 : col 4 ≠ col 6 := h (4, 6) (by decide)
  have n4_30 : col 4 ≠ col 30 := h (4, 30) (by decide)
  have n6_9 : col 6 ≠ col 9 := h (6, 9) (by decide)
  have n6_13 : col 6 ≠ col 13 := h (6, 13) (by decide)
  have n6_36 : col 6 ≠ col 36 := h (6, 36) (by decide)
  have n7_15 : col 7 ≠ col 15 := h (7, 15) (by decide)
  have n7_27 : col 7 ≠ col 27 := h (7, 27) (by decide)
  have n7_28 : col 7 ≠ col 28 := h (7, 28) (by decide)
  have n8_24 : col 8 ≠ col 24 := h (8, 24) (by decide)
  have n8_25 : col 8 ≠ col 25 := h (8, 25) (by decide)
  have n8_28 : col 8 ≠ col 28 := h (8, 28) (by decide)
  have n8_34 : col 8 ≠ col 34 := h (8, 34) (by decide)
  have n9_11 : col 9 ≠ col 11 := h (9, 11) (by decide)
  have n9_21 : col 9 ≠ col 21 := h (9, 21) (by decide)
  have n9_24 : col 9 ≠ col 24 := h (9, 24) (by decide)
  have n10_25 : col 10 ≠ col 25 := h (10, 25) (by decide)
  have n10_26 : col 10 ≠ col 26 := h (10, 26) (by decide)
  have n10_27 : col 10 ≠ col 27 := h (10, 27) (by decide)
  have n10_28 : col 10 ≠ col 28 := h (10, 28) (by decide)
  have n11_14 : col 11 ≠ col 14 := h (11, 14) (by decide)
  have n11_33 : col 11 ≠ col 33 := h (11, 33) (by decide)
  have n11_36 : col 11 ≠ col 36 := h (11, 36) (by decide)
  have n12_19 : col 12 ≠ col 19 := h (12, 19) (by decide)
  have n12_22 : col 12 ≠ col 22 := h (12, 22) (by decide)
  have n12_26 : col 12 ≠ col 26 := h (12, 26) (by decide)
  have n12_27 : col 12 ≠ col 27 := h (12, 27) (by decide)
  have n13_24 : col 13 ≠ col 24 := h (13, 24) (by decide)
  have n13_30 : col 13 ≠ col 30 := h (13, 30) (by decide)
  have n13_34 : col 13 ≠ col 34 := h (13, 34) (by decide)
  have n14_16 : col 14 ≠ col 16 := h (14, 16) (by decide)
  have n14_20 : col 14 ≠ col 20 := h (14, 20) (by decide)
  have n15_31 : col 15 ≠ col 31 := h (15, 31) (by decide)
  have n15_37 : col 15 ≠ col 37 := h (15, 37) (by decide)
  have n16_22 : col 16 ≠ col 22 := h (16, 22) (by decide)
  have n16_23 : col 16 ≠ col 23 := h (16, 23) (by decide)
  have n16_25 : col 16 ≠ col 25 := h (16, 25) (by decide)
  have n16_26 : col 16 ≠ col 26 := h (16, 26) (by decide)
  have n16_30 : col 16 ≠ col 30 := h (16, 30) (by decide)
  have n16_31 : col 16 ≠ col 31 := h (16, 31) (by decide)
  have n16_33 : col 16 ≠ col 33 := h (16, 33) (by decide)
  have n16_34 : col 16 ≠ col 34 := h (16, 34) (by decide)
  have n19_20 : col 19 ≠ col 20 := h (19, 20) (by decide)
  have n19_29 : col 19 ≠ col 29 := h (19, 29) (by decide)
  have n20_22 : col 20 ≠ col 22 := h (20, 22) (by decide)
  have n20_36 : col 20 ≠ col 36 := h (20, 36) (by decide)
  have n21_33 : col 21 ≠ col 33 := h (21, 33) (by decide)
  have n21_37 : col 21 ≠ col 37 := h (21, 37) (by decide)
  have n23_35 : col 23 ≠ col 35 := h (23, 35) (by decide)
  have n24_37 : col 24 ≠ col 37 := h (24, 37) (by decide)
  have n27_29 : col 27 ≠ col 29 := h (27, 29) (by decide)
  have n28_37 : col 28 ≠ col 37 := h (28, 37) (by decide)
  have n29_35 : col 29 ≠ col 35 := h (29, 35) (by decide)
  have q1 := PEqualNP.Outside.L_lib_27452.swap (col 36) (col 19) (col 20) (col 0) n20_36.symm n19_20.symm n0_36.symm n0_19
  have q2 := PEqualNP.Outside.L_lib_27452.pm (col 0) (col 19)
  have q3 := PEqualNP.Outside.L_lib_27452.swap (col 0) (col 29) (col 35) (col 19) n0_35 n29_35.symm n0_19 n19_29
  have q4 := PEqualNP.Outside.L_lib_27452.pm (col 19) (col 29)
  have q5 := PEqualNP.Outside.L_lib_27452.swap (col 19) (col 27) (col 12) (col 29) n12_19.symm n12_27 n19_29 n27_29.symm
  have q6 := PEqualNP.Outside.L_lib_27452.pm (col 29) (col 27)
  have q7 := PEqualNP.Outside.L_lib_27452.swap (col 29) (col 7) (col 2) (col 27) n2_29.symm n2_7 n27_29.symm n7_27.symm
  have q8 := PEqualNP.Outside.L_lib_27452.pm (col 27) (col 7)
  have q9 := PEqualNP.Outside.L_lib_27452.swap (col 27) (col 28) (col 10) (col 7) n10_27.symm n10_28 n7_27.symm n7_28
  have q10 := PEqualNP.Outside.L_lib_27452.pm (col 7) (col 28)
  have q11 := PEqualNP.Outside.L_lib_27452.swap (col 7) (col 37) (col 15) (col 28) n7_15 n15_37 n7_28 n28_37
  have q12 := PEqualNP.Outside.L_lib_27452.pm (col 28) (col 37)
  have q13 := PEqualNP.Outside.L_lib_27452.swap (col 28) (col 24) (col 8) (col 37) n8_28.symm n8_24 n28_37 n24_37.symm
  have q14 := PEqualNP.Outside.L_lib_27452.pm (col 37) (col 24)
  have q15 := PEqualNP.Outside.L_lib_27452.swap (col 37) (col 9) (col 21) (col 24) n21_37.symm n9_21.symm n24_37.symm n9_24.symm
  have q16 := PEqualNP.Outside.L_lib_27452.pm (col 24) (col 9)
  have q17 := PEqualNP.Outside.L_lib_27452.swap (col 24) (col 6) (col 13) (col 9) n13_24.symm n6_13.symm n9_24.symm n6_9.symm
  have q18 := PEqualNP.Outside.L_lib_27452.pm (col 9) (col 6)
  have q19 := PEqualNP.Outside.L_lib_27452.swap (col 9) (col 36) (col 11) (col 6) n9_11 n11_36 n6_9.symm n6_36
  have q20 := PEqualNP.Outside.L_lib_27452.pm (col 6) (col 36)
  have q21 := PEqualNP.Outside.L_lib_27452.swap (col 6) (col 0) (col 4) (col 36) n4_6.symm n0_4.symm n6_36 n0_36.symm
  have q22 := PEqualNP.Outside.L_lib_27452.pm (col 36) (col 0)
  have q23 := PEqualNP.Outside.L_lib_27452.swap (col 4) (col 35) (col 1) (col 0) n1_4.symm n1_35 n0_4.symm n0_35
  have q24 := PEqualNP.Outside.L_lib_27452.swap (col 20) (col 12) (col 22) (col 19) n20_22 n12_22.symm n19_20.symm n12_19.symm
  have q25 := PEqualNP.Outside.L_lib_27452.swap (col 35) (col 2) (col 23) (col 29) n23_35.symm n2_23.symm n29_35.symm n2_29.symm
  have q26 := PEqualNP.Outside.L_lib_27452.swap (col 12) (col 10) (col 26) (col 27) n12_26 n10_26.symm n12_27 n10_27.symm
  have q27 := PEqualNP.Outside.L_lib_27452.swap (col 2) (col 15) (col 31) (col 7) n2_31 n15_31.symm n2_7 n7_15
  have q28 := PEqualNP.Outside.L_lib_27452.swap (col 10) (col 8) (col 25) (col 28) n10_25 n8_25.symm n10_28 n8_28.symm
  have q29 := PEqualNP.Outside.L_lib_27452.swap (col 15) (col 21) (col 3) (col 37) n3_15.symm n3_21 n15_37 n21_37.symm
  have q30 := PEqualNP.Outside.L_lib_27452.swap (col 8) (col 13) (col 34) (col 24) n8_34 n13_34.symm n8_24 n13_24.symm
  have q31 := PEqualNP.Outside.L_lib_27452.swap (col 21) (col 11) (col 33) (col 9) n21_33 n11_33.symm n9_21.symm n9_11
  have q32 := PEqualNP.Outside.L_lib_27452.swap (col 13) (col 4) (col 30) (col 6) n13_30 n4_30.symm n6_13.symm n4_6.symm
  have q33 := PEqualNP.Outside.L_lib_27452.swap (col 11) (col 20) (col 14) (col 36) n11_14 n14_20 n11_36 n20_36.symm
  have q34 := PEqualNP.Outside.L_lib_27452.top (col 16) (col 14) (col 22) (col 20) n14_16 n16_22.symm n14_20 n20_22
  have q35 := PEqualNP.Outside.L_lib_27452.top (col 16) (col 1) (col 23) (col 35) n1_16 n16_23.symm n1_35 n23_35.symm
  have q36 := PEqualNP.Outside.L_lib_27452.top (col 16) (col 22) (col 26) (col 12) n16_22.symm n16_26.symm n12_22.symm n12_26
  have q37 := PEqualNP.Outside.L_lib_27452.top (col 16) (col 23) (col 31) (col 2) n16_23.symm n16_31.symm n2_23.symm n2_31
  have q38 := PEqualNP.Outside.L_lib_27452.top (col 16) (col 26) (col 25) (col 10) n16_26.symm n16_25.symm n10_26.symm n10_25
  have q39 := PEqualNP.Outside.L_lib_27452.top (col 16) (col 31) (col 3) (col 15) n16_31.symm n3_16 n15_31.symm n3_15.symm
  have q40 := PEqualNP.Outside.L_lib_27452.top (col 16) (col 25) (col 34) (col 8) n16_25.symm n16_34.symm n8_25.symm n8_34
  have q41 := PEqualNP.Outside.L_lib_27452.top (col 16) (col 3) (col 33) (col 21) n3_16 n16_33.symm n3_21 n21_33
  have q42 := PEqualNP.Outside.L_lib_27452.top (col 16) (col 34) (col 30) (col 13) n16_34.symm n16_30.symm n13_34.symm n13_30
  have q43 := PEqualNP.Outside.L_lib_27452.top (col 16) (col 33) (col 14) (col 11) n16_33.symm n14_16 n11_33.symm n11_14
  have q44 := PEqualNP.Outside.L_lib_27452.top (col 16) (col 30) (col 1) (col 4) n16_30.symm n1_16 n4_30.symm n1_4.symm
  omega
