import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27485_aux

def upStepCount (a b : Fin 3) : Nat := if a < b then 1 else 0

theorem squareRise : ∀ {a b c d : Fin 3}, a ≠ b → b ≠ c → a ≠ d → d ≠ c →
    upStepCount a b + upStepCount b c = upStepCount a d + upStepCount d c := by decide +kernel

theorem reverseRise : ∀ {a b : Fin 3}, a ≠ b → upStepCount a b + upStepCount b a = 1 := by decide +kernel

theorem combineRise {a b c d : Nat} (x : a = b) (y : c = d) : a + c = b + d := by
  rw [x, y]

theorem oddRiseCount (m : Nat) (h : m + m = 13) : False := by omega

end PEqualNP.Outside.L_lib_27485_aux

open PEqualNP.Outside.L_lib_27485_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem PEqualNP.Outside.L_lib_27485 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 5), (0, 8), (0, 10), (0, 11), (0, 12), (0, 17), (0, 19), (0, 20), (0, 21), (0, 22), (0, 27), (0, 34), (0, 35), (1, 3), (1, 31), (1, 37), (1, 38), (2, 6), (2, 18), (2, 30), (2, 36), (3, 13), (3, 17), (3, 34), (4, 5), (4, 8), (4, 14), (4, 37), (5, 6), (6, 14), (6, 21), (7, 11), (7, 12), (7, 25), (7, 32), (8, 39), (9, 11), (9, 23), (9, 27), (9, 32), (10, 15), (10, 39), (12, 31), (13, 14), (13, 29), (13, 37), (14, 18), (15, 22), (15, 26), (15, 38), (16, 23), (16, 24), (16, 28), (16, 32), (17, 29), (18, 29), (18, 33), (19, 24), (19, 28), (20, 24), (20, 33), (21, 36), (22, 28), (23, 30), (23, 36), (24, 30), (25, 26), (25, 31), (25, 38), (26, 28), (26, 32), (27, 36), (29, 35), (30, 33), (31, 34), (33, 35), (37, 39), (38, 39)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  rintro ⟨col, h⟩
  have h14_18 : col 14 ≠ col 18 := h (14, 18) (by decide +kernel)
  have h13_14 : col 13 ≠ col 14 := h (13, 14) (by decide +kernel)
  have h18_29 : col 18 ≠ col 29 := h (18, 29) (by decide +kernel)
  have h13_29 : col 13 ≠ col 29 := h (13, 29) (by decide +kernel)
  have h13_37 : col 13 ≠ col 37 := h (13, 37) (by decide +kernel)
  have h4_14 : col 4 ≠ col 14 := h (4, 14) (by decide +kernel)
  have h4_37 : col 4 ≠ col 37 := h (4, 37) (by decide +kernel)
  have h1_37 : col 1 ≠ col 37 := h (1, 37) (by decide +kernel)
  have h3_13 : col 3 ≠ col 13 := h (3, 13) (by decide +kernel)
  have h1_3 : col 1 ≠ col 3 := h (1, 3) (by decide +kernel)
  have h1_38 : col 1 ≠ col 38 := h (1, 38) (by decide +kernel)
  have h37_39 : col 37 ≠ col 39 := h (37, 39) (by decide +kernel)
  have h38_39 : col 38 ≠ col 39 := h (38, 39) (by decide +kernel)
  have h25_38 : col 25 ≠ col 38 := h (25, 38) (by decide +kernel)
  have h1_31 : col 1 ≠ col 31 := h (1, 31) (by decide +kernel)
  have h25_31 : col 25 ≠ col 31 := h (25, 31) (by decide +kernel)
  have h25_26 : col 25 ≠ col 26 := h (25, 26) (by decide +kernel)
  have h15_38 : col 15 ≠ col 38 := h (15, 38) (by decide +kernel)
  have h15_26 : col 15 ≠ col 26 := h (15, 26) (by decide +kernel)
  have h26_32 : col 26 ≠ col 32 := h (26, 32) (by decide +kernel)
  have h7_25 : col 7 ≠ col 25 := h (7, 25) (by decide +kernel)
  have h7_32 : col 7 ≠ col 32 := h (7, 32) (by decide +kernel)
  have h16_32 : col 16 ≠ col 32 := h (16, 32) (by decide +kernel)
  have h26_28 : col 26 ≠ col 28 := h (26, 28) (by decide +kernel)
  have h16_28 : col 16 ≠ col 28 := h (16, 28) (by decide +kernel)
  have h16_23 : col 16 ≠ col 23 := h (16, 23) (by decide +kernel)
  have h9_32 : col 9 ≠ col 32 := h (9, 32) (by decide +kernel)
  have h9_23 : col 9 ≠ col 23 := h (9, 23) (by decide +kernel)
  have h23_30 : col 23 ≠ col 30 := h (23, 30) (by decide +kernel)
  have h16_24 : col 16 ≠ col 24 := h (16, 24) (by decide +kernel)
  have h24_30 : col 24 ≠ col 30 := h (24, 30) (by decide +kernel)
  have h2_30 : col 2 ≠ col 30 := h (2, 30) (by decide +kernel)
  have h23_36 : col 23 ≠ col 36 := h (23, 36) (by decide +kernel)
  have h2_36 : col 2 ≠ col 36 := h (2, 36) (by decide +kernel)
  have h2_18 : col 2 ≠ col 18 := h (2, 18) (by decide +kernel)
  have h30_33 : col 30 ≠ col 33 := h (30, 33) (by decide +kernel)
  have h18_33 : col 18 ≠ col 33 := h (18, 33) (by decide +kernel)
  have h2_6 : col 2 ≠ col 6 := h (2, 6) (by decide +kernel)
  have h6_14 : col 6 ≠ col 14 := h (6, 14) (by decide +kernel)
  have h5_6 : col 5 ≠ col 6 := h (5, 6) (by decide +kernel)
  have h4_5 : col 4 ≠ col 5 := h (4, 5) (by decide +kernel)
  have h17_29 : col 17 ≠ col 29 := h (17, 29) (by decide +kernel)
  have h3_17 : col 3 ≠ col 17 := h (3, 17) (by decide +kernel)
  have h4_8 : col 4 ≠ col 8 := h (4, 8) (by decide +kernel)
  have h8_39 : col 8 ≠ col 39 := h (8, 39) (by decide +kernel)
  have h3_34 : col 3 ≠ col 34 := h (3, 34) (by decide +kernel)
  have h31_34 : col 31 ≠ col 34 := h (31, 34) (by decide +kernel)
  have h10_39 : col 10 ≠ col 39 := h (10, 39) (by decide +kernel)
  have h10_15 : col 10 ≠ col 15 := h (10, 15) (by decide +kernel)
  have h12_31 : col 12 ≠ col 31 := h (12, 31) (by decide +kernel)
  have h7_12 : col 7 ≠ col 12 := h (7, 12) (by decide +kernel)
  have h15_22 : col 15 ≠ col 22 := h (15, 22) (by decide +kernel)
  have h22_28 : col 22 ≠ col 28 := h (22, 28) (by decide +kernel)
  have h7_11 : col 7 ≠ col 11 := h (7, 11) (by decide +kernel)
  have h9_11 : col 9 ≠ col 11 := h (9, 11) (by decide +kernel)
  have h19_28 : col 19 ≠ col 28 := h (19, 28) (by decide +kernel)
  have h19_24 : col 19 ≠ col 24 := h (19, 24) (by decide +kernel)
  have h9_27 : col 9 ≠ col 27 := h (9, 27) (by decide +kernel)
  have h27_36 : col 27 ≠ col 36 := h (27, 36) (by decide +kernel)
  have h20_24 : col 20 ≠ col 24 := h (20, 24) (by decide +kernel)
  have h20_33 : col 20 ≠ col 33 := h (20, 33) (by decide +kernel)
  have h21_36 : col 21 ≠ col 36 := h (21, 36) (by decide +kernel)
  have h6_21 : col 6 ≠ col 21 := h (6, 21) (by decide +kernel)
  have h33_35 : col 33 ≠ col 35 := h (33, 35) (by decide +kernel)
  have h29_35 : col 29 ≠ col 35 := h (29, 35) (by decide +kernel)
  have h0_35 : col 0 ≠ col 35 := h (0, 35) (by decide +kernel)
  have h0_17 : col 0 ≠ col 17 := h (0, 17) (by decide +kernel)
  have h0_5 : col 0 ≠ col 5 := h (0, 5) (by decide +kernel)
  have h0_8 : col 0 ≠ col 8 := h (0, 8) (by decide +kernel)
  have h0_34 : col 0 ≠ col 34 := h (0, 34) (by decide +kernel)
  have h0_10 : col 0 ≠ col 10 := h (0, 10) (by decide +kernel)
  have h0_12 : col 0 ≠ col 12 := h (0, 12) (by decide +kernel)
  have h0_22 : col 0 ≠ col 22 := h (0, 22) (by decide +kernel)
  have h0_11 : col 0 ≠ col 11 := h (0, 11) (by decide +kernel)
  have h0_19 : col 0 ≠ col 19 := h (0, 19) (by decide +kernel)
  have h0_27 : col 0 ≠ col 27 := h (0, 27) (by decide +kernel)
  have h0_20 : col 0 ≠ col 20 := h (0, 20) (by decide +kernel)
  have h0_21 : col 0 ≠ col 21 := h (0, 21) (by decide +kernel)
  have strip0 := combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (squareRise h14_18.symm h13_14.symm h18_29 h13_29.symm) (squareRise h13_14.symm h13_37 h4_14.symm h4_37)) (squareRise h13_37 h1_37.symm h3_13.symm h1_3.symm)) (squareRise h1_37.symm h1_38 h37_39 h38_39.symm)) (squareRise h1_38 h25_38.symm h1_31 h25_31.symm)) (squareRise h25_38.symm h25_26 h15_38.symm h15_26)) (squareRise h25_26 h26_32 h7_25.symm h7_32)) (squareRise h26_32 h16_32.symm h26_28 h16_28.symm)) (squareRise h16_32.symm h16_23 h9_32.symm h9_23)) (squareRise h16_23 h23_30 h16_24 h24_30)) (squareRise h23_30 h2_30.symm h23_36 h2_36.symm)) (squareRise h2_30.symm h2_18 h30_33 h18_33.symm)) (squareRise h2_18 h14_18.symm h2_6 h6_14)
  have strip1 := combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (squareRise h6_14 h4_14.symm h5_6.symm h4_5.symm) (squareRise h13_29.symm h3_13.symm h17_29.symm h3_17.symm)) (squareRise h4_37 h37_39 h4_8 h8_39)) (squareRise h1_3.symm h1_31 h3_34 h31_34.symm)) (squareRise h38_39.symm h15_38.symm h10_39.symm h10_15)) (squareRise h25_31.symm h7_25.symm h12_31.symm h7_12.symm)) (squareRise h15_26 h26_28 h15_22 h22_28)) (squareRise h7_32 h9_32.symm h7_11 h9_11.symm)) (squareRise h16_28.symm h16_24 h19_28.symm h19_24)) (squareRise h9_23 h23_36 h9_27 h27_36)) (squareRise h24_30 h30_33 h20_24.symm h20_33)) (squareRise h2_36.symm h2_6 h21_36.symm h6_21.symm)) (squareRise h18_33.symm h18_29 h33_35 h29_35.symm)
  have strip2 := combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (squareRise h29_35.symm h17_29.symm h0_35.symm h0_17) (squareRise h4_5.symm h4_8 h0_5.symm h0_8)) (squareRise h3_17.symm h3_34 h0_17.symm h0_34)) (squareRise h8_39 h10_39.symm h0_8.symm h0_10)) (squareRise h31_34.symm h12_31.symm h0_34.symm h0_12)) (squareRise h10_15 h15_22 h0_10.symm h0_22)) (squareRise h7_12.symm h7_11 h0_12.symm h0_11)) (squareRise h22_28 h19_28.symm h0_22.symm h0_19)) (squareRise h9_11.symm h9_27 h0_11.symm h0_27)) (squareRise h19_24 h20_24.symm h0_19.symm h0_20)) (squareRise h27_36 h21_36.symm h0_27.symm h0_21)) (squareRise h20_33 h33_35 h0_20.symm h0_35)) (squareRise h6_21.symm h5_6.symm h0_21.symm h0_5)
  have cap := combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (reverseRise h0_5.symm) (reverseRise h0_17.symm)) (reverseRise h0_8.symm)) (reverseRise h0_34.symm)) (reverseRise h0_10.symm)) (reverseRise h0_12.symm)) (reverseRise h0_22.symm)) (reverseRise h0_11.symm)) (reverseRise h0_19.symm)) (reverseRise h0_27.symm)) (reverseRise h0_20.symm)) (reverseRise h0_21.symm)) (reverseRise h0_35.symm)
  let m := upStepCount (col 14) (col 13) + upStepCount (col 13) (col 37) + upStepCount (col 37) (col 1) + upStepCount (col 1) (col 38) + upStepCount (col 38) (col 25) + upStepCount (col 25) (col 26) + upStepCount (col 26) (col 32) + upStepCount (col 32) (col 16) + upStepCount (col 16) (col 23) + upStepCount (col 23) (col 30) + upStepCount (col 30) (col 2) + upStepCount (col 2) (col 18) + upStepCount (col 18) (col 14)
  apply oddRiseCount m
  unfold m
  calc
    _ = (upStepCount (col 18) (col 14) + upStepCount (col 14) (col 13)) + (upStepCount (col 14) (col 13) + upStepCount (col 13) (col 37)) + (upStepCount (col 13) (col 37) + upStepCount (col 37) (col 1)) + (upStepCount (col 37) (col 1) + upStepCount (col 1) (col 38)) + (upStepCount (col 1) (col 38) + upStepCount (col 38) (col 25)) + (upStepCount (col 38) (col 25) + upStepCount (col 25) (col 26)) + (upStepCount (col 25) (col 26) + upStepCount (col 26) (col 32)) + (upStepCount (col 26) (col 32) + upStepCount (col 32) (col 16)) + (upStepCount (col 32) (col 16) + upStepCount (col 16) (col 23)) + (upStepCount (col 16) (col 23) + upStepCount (col 23) (col 30)) + (upStepCount (col 23) (col 30) + upStepCount (col 30) (col 2)) + (upStepCount (col 30) (col 2) + upStepCount (col 2) (col 18)) + (upStepCount (col 2) (col 18) + upStepCount (col 18) (col 14)) := by ac_rfl
    _ = (upStepCount (col 18) (col 29) + upStepCount (col 29) (col 13)) + (upStepCount (col 14) (col 4) + upStepCount (col 4) (col 37)) + (upStepCount (col 13) (col 3) + upStepCount (col 3) (col 1)) + (upStepCount (col 37) (col 39) + upStepCount (col 39) (col 38)) + (upStepCount (col 1) (col 31) + upStepCount (col 31) (col 25)) + (upStepCount (col 38) (col 15) + upStepCount (col 15) (col 26)) + (upStepCount (col 25) (col 7) + upStepCount (col 7) (col 32)) + (upStepCount (col 26) (col 28) + upStepCount (col 28) (col 16)) + (upStepCount (col 32) (col 9) + upStepCount (col 9) (col 23)) + (upStepCount (col 16) (col 24) + upStepCount (col 24) (col 30)) + (upStepCount (col 23) (col 36) + upStepCount (col 36) (col 2)) + (upStepCount (col 30) (col 33) + upStepCount (col 33) (col 18)) + (upStepCount (col 2) (col 6) + upStepCount (col 6) (col 14)) := strip0
    _ = (upStepCount (col 6) (col 14) + upStepCount (col 14) (col 4)) + (upStepCount (col 29) (col 13) + upStepCount (col 13) (col 3)) + (upStepCount (col 4) (col 37) + upStepCount (col 37) (col 39)) + (upStepCount (col 3) (col 1) + upStepCount (col 1) (col 31)) + (upStepCount (col 39) (col 38) + upStepCount (col 38) (col 15)) + (upStepCount (col 31) (col 25) + upStepCount (col 25) (col 7)) + (upStepCount (col 15) (col 26) + upStepCount (col 26) (col 28)) + (upStepCount (col 7) (col 32) + upStepCount (col 32) (col 9)) + (upStepCount (col 28) (col 16) + upStepCount (col 16) (col 24)) + (upStepCount (col 9) (col 23) + upStepCount (col 23) (col 36)) + (upStepCount (col 24) (col 30) + upStepCount (col 30) (col 33)) + (upStepCount (col 36) (col 2) + upStepCount (col 2) (col 6)) + (upStepCount (col 33) (col 18) + upStepCount (col 18) (col 29)) := by ac_rfl
    _ = (upStepCount (col 6) (col 5) + upStepCount (col 5) (col 4)) + (upStepCount (col 29) (col 17) + upStepCount (col 17) (col 3)) + (upStepCount (col 4) (col 8) + upStepCount (col 8) (col 39)) + (upStepCount (col 3) (col 34) + upStepCount (col 34) (col 31)) + (upStepCount (col 39) (col 10) + upStepCount (col 10) (col 15)) + (upStepCount (col 31) (col 12) + upStepCount (col 12) (col 7)) + (upStepCount (col 15) (col 22) + upStepCount (col 22) (col 28)) + (upStepCount (col 7) (col 11) + upStepCount (col 11) (col 9)) + (upStepCount (col 28) (col 19) + upStepCount (col 19) (col 24)) + (upStepCount (col 9) (col 27) + upStepCount (col 27) (col 36)) + (upStepCount (col 24) (col 20) + upStepCount (col 20) (col 33)) + (upStepCount (col 36) (col 21) + upStepCount (col 21) (col 6)) + (upStepCount (col 33) (col 35) + upStepCount (col 35) (col 29)) := strip1
    _ = (upStepCount (col 35) (col 29) + upStepCount (col 29) (col 17)) + (upStepCount (col 5) (col 4) + upStepCount (col 4) (col 8)) + (upStepCount (col 17) (col 3) + upStepCount (col 3) (col 34)) + (upStepCount (col 8) (col 39) + upStepCount (col 39) (col 10)) + (upStepCount (col 34) (col 31) + upStepCount (col 31) (col 12)) + (upStepCount (col 10) (col 15) + upStepCount (col 15) (col 22)) + (upStepCount (col 12) (col 7) + upStepCount (col 7) (col 11)) + (upStepCount (col 22) (col 28) + upStepCount (col 28) (col 19)) + (upStepCount (col 11) (col 9) + upStepCount (col 9) (col 27)) + (upStepCount (col 19) (col 24) + upStepCount (col 24) (col 20)) + (upStepCount (col 27) (col 36) + upStepCount (col 36) (col 21)) + (upStepCount (col 20) (col 33) + upStepCount (col 33) (col 35)) + (upStepCount (col 21) (col 6) + upStepCount (col 6) (col 5)) := by ac_rfl
    _ = (upStepCount (col 35) (col 0) + upStepCount (col 0) (col 17)) + (upStepCount (col 5) (col 0) + upStepCount (col 0) (col 8)) + (upStepCount (col 17) (col 0) + upStepCount (col 0) (col 34)) + (upStepCount (col 8) (col 0) + upStepCount (col 0) (col 10)) + (upStepCount (col 34) (col 0) + upStepCount (col 0) (col 12)) + (upStepCount (col 10) (col 0) + upStepCount (col 0) (col 22)) + (upStepCount (col 12) (col 0) + upStepCount (col 0) (col 11)) + (upStepCount (col 22) (col 0) + upStepCount (col 0) (col 19)) + (upStepCount (col 11) (col 0) + upStepCount (col 0) (col 27)) + (upStepCount (col 19) (col 0) + upStepCount (col 0) (col 20)) + (upStepCount (col 27) (col 0) + upStepCount (col 0) (col 21)) + (upStepCount (col 20) (col 0) + upStepCount (col 0) (col 35)) + (upStepCount (col 21) (col 0) + upStepCount (col 0) (col 5)) := strip2
    _ = (upStepCount (col 5) (col 0) + upStepCount (col 0) (col 5)) + (upStepCount (col 17) (col 0) + upStepCount (col 0) (col 17)) + (upStepCount (col 8) (col 0) + upStepCount (col 0) (col 8)) + (upStepCount (col 34) (col 0) + upStepCount (col 0) (col 34)) + (upStepCount (col 10) (col 0) + upStepCount (col 0) (col 10)) + (upStepCount (col 12) (col 0) + upStepCount (col 0) (col 12)) + (upStepCount (col 22) (col 0) + upStepCount (col 0) (col 22)) + (upStepCount (col 11) (col 0) + upStepCount (col 0) (col 11)) + (upStepCount (col 19) (col 0) + upStepCount (col 0) (col 19)) + (upStepCount (col 27) (col 0) + upStepCount (col 0) (col 27)) + (upStepCount (col 20) (col 0) + upStepCount (col 0) (col 20)) + (upStepCount (col 21) (col 0) + upStepCount (col 0) (col 21)) + (upStepCount (col 35) (col 0) + upStepCount (col 0) (col 35)) := by ac_rfl
    _ = 13 := cap
