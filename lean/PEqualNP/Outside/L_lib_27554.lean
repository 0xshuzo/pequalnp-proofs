import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27554_aux

def upStepCount (a b : Fin 3) : Nat := if a < b then 1 else 0

theorem squareRise : ∀ {a b c d : Fin 3}, a ≠ b → b ≠ c → a ≠ d → d ≠ c →
    upStepCount a b + upStepCount b c = upStepCount a d + upStepCount d c := by decide +kernel

theorem reverseRise : ∀ {a b : Fin 3}, a ≠ b → upStepCount a b + upStepCount b a = 1 := by decide +kernel

theorem combineRise {a b c d : Nat} (x : a = b) (y : c = d) : a + c = b + d := by
  rw [x, y]

theorem oddRiseCount (m : Nat) (h : m + m = 9) : False := by omega

end PEqualNP.Outside.L_lib_27554_aux

open PEqualNP.Outside.L_lib_27554_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem PEqualNP.Outside.L_lib_27554 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 15), (0, 20), (0, 45), (1, 9), (1, 13), (1, 31), (2, 14), (2, 23), (2, 43), (3, 6), (3, 23), (3, 35), (4, 13), (4, 18), (4, 28), (4, 31), (5, 18), (5, 28), (5, 36), (5, 40), (6, 10), (6, 12), (6, 29), (7, 11), (7, 14), (7, 22), (7, 24), (8, 11), (8, 23), (8, 30), (9, 22), (9, 24), (9, 45), (10, 33), (10, 35), (10, 37), (11, 32), (11, 39), (12, 23), (12, 43), (13, 24), (13, 38), (14, 25), (14, 39), (15, 21), (15, 31), (15, 42), (16, 17), (16, 18), (16, 21), (16, 31), (17, 19), (17, 27), (17, 44), (18, 19), (19, 30), (19, 36), (20, 33), (20, 35), (20, 42), (21, 26), (21, 27), (22, 32), (22, 34), (23, 26), (23, 27), (23, 39), (23, 41), (23, 44), (24, 25), (25, 38), (25, 43), (26, 42), (28, 37), (28, 38), (29, 37), (29, 38), (29, 43), (30, 32), (30, 44), (32, 36), (33, 40), (33, 45), (34, 36), (34, 40), (34, 45), (35, 41), (37, 40), (41, 42)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  rintro ⟨col, h⟩
  have h9_45 : col 9 ≠ col 45 := h (9, 45) (by decide +kernel)
  have h1_9 : col 1 ≠ col 9 := h (1, 9) (by decide +kernel)
  have h0_45 : col 0 ≠ col 45 := h (0, 45) (by decide +kernel)
  have h0_1 : col 0 ≠ col 1 := h (0, 1) (by decide +kernel)
  have h1_13 : col 1 ≠ col 13 := h (1, 13) (by decide +kernel)
  have h9_24 : col 9 ≠ col 24 := h (9, 24) (by decide +kernel)
  have h13_24 : col 13 ≠ col 24 := h (13, 24) (by decide +kernel)
  have h4_13 : col 4 ≠ col 13 := h (4, 13) (by decide +kernel)
  have h1_31 : col 1 ≠ col 31 := h (1, 31) (by decide +kernel)
  have h4_31 : col 4 ≠ col 31 := h (4, 31) (by decide +kernel)
  have h4_28 : col 4 ≠ col 28 := h (4, 28) (by decide +kernel)
  have h13_38 : col 13 ≠ col 38 := h (13, 38) (by decide +kernel)
  have h28_38 : col 28 ≠ col 38 := h (28, 38) (by decide +kernel)
  have h5_28 : col 5 ≠ col 28 := h (5, 28) (by decide +kernel)
  have h4_18 : col 4 ≠ col 18 := h (4, 18) (by decide +kernel)
  have h5_18 : col 5 ≠ col 18 := h (5, 18) (by decide +kernel)
  have h5_40 : col 5 ≠ col 40 := h (5, 40) (by decide +kernel)
  have h28_37 : col 28 ≠ col 37 := h (28, 37) (by decide +kernel)
  have h37_40 : col 37 ≠ col 40 := h (37, 40) (by decide +kernel)
  have h34_40 : col 34 ≠ col 40 := h (34, 40) (by decide +kernel)
  have h5_36 : col 5 ≠ col 36 := h (5, 36) (by decide +kernel)
  have h34_36 : col 34 ≠ col 36 := h (34, 36) (by decide +kernel)
  have h34_45 : col 34 ≠ col 45 := h (34, 45) (by decide +kernel)
  have h33_40 : col 33 ≠ col 40 := h (33, 40) (by decide +kernel)
  have h33_45 : col 33 ≠ col 45 := h (33, 45) (by decide +kernel)
  have h22_34 : col 22 ≠ col 34 := h (22, 34) (by decide +kernel)
  have h9_22 : col 9 ≠ col 22 := h (9, 22) (by decide +kernel)
  have h7_22 : col 7 ≠ col 22 := h (7, 22) (by decide +kernel)
  have h7_24 : col 7 ≠ col 24 := h (7, 24) (by decide +kernel)
  have h0_15 : col 0 ≠ col 15 := h (0, 15) (by decide +kernel)
  have h15_31 : col 15 ≠ col 31 := h (15, 31) (by decide +kernel)
  have h24_25 : col 24 ≠ col 25 := h (24, 25) (by decide +kernel)
  have h25_38 : col 25 ≠ col 38 := h (25, 38) (by decide +kernel)
  have h16_31 : col 16 ≠ col 31 := h (16, 31) (by decide +kernel)
  have h16_18 : col 16 ≠ col 18 := h (16, 18) (by decide +kernel)
  have h29_38 : col 29 ≠ col 38 := h (29, 38) (by decide +kernel)
  have h29_37 : col 29 ≠ col 37 := h (29, 37) (by decide +kernel)
  have h18_19 : col 18 ≠ col 19 := h (18, 19) (by decide +kernel)
  have h19_36 : col 19 ≠ col 36 := h (19, 36) (by decide +kernel)
  have h10_37 : col 10 ≠ col 37 := h (10, 37) (by decide +kernel)
  have h10_33 : col 10 ≠ col 33 := h (10, 33) (by decide +kernel)
  have h32_36 : col 32 ≠ col 36 := h (32, 36) (by decide +kernel)
  have h22_32 : col 22 ≠ col 32 := h (22, 32) (by decide +kernel)
  have h20_33 : col 20 ≠ col 33 := h (20, 33) (by decide +kernel)
  have h0_20 : col 0 ≠ col 20 := h (0, 20) (by decide +kernel)
  have h20_42 : col 20 ≠ col 42 := h (20, 42) (by decide +kernel)
  have h15_42 : col 15 ≠ col 42 := h (15, 42) (by decide +kernel)
  have h7_14 : col 7 ≠ col 14 := h (7, 14) (by decide +kernel)
  have h14_25 : col 14 ≠ col 25 := h (14, 25) (by decide +kernel)
  have h15_21 : col 15 ≠ col 21 := h (15, 21) (by decide +kernel)
  have h16_21 : col 16 ≠ col 21 := h (16, 21) (by decide +kernel)
  have h25_43 : col 25 ≠ col 43 := h (25, 43) (by decide +kernel)
  have h29_43 : col 29 ≠ col 43 := h (29, 43) (by decide +kernel)
  have h16_17 : col 16 ≠ col 17 := h (16, 17) (by decide +kernel)
  have h17_19 : col 17 ≠ col 19 := h (17, 19) (by decide +kernel)
  have h6_29 : col 6 ≠ col 29 := h (6, 29) (by decide +kernel)
  have h6_10 : col 6 ≠ col 10 := h (6, 10) (by decide +kernel)
  have h19_30 : col 19 ≠ col 30 := h (19, 30) (by decide +kernel)
  have h30_32 : col 30 ≠ col 32 := h (30, 32) (by decide +kernel)
  have h10_35 : col 10 ≠ col 35 := h (10, 35) (by decide +kernel)
  have h20_35 : col 20 ≠ col 35 := h (20, 35) (by decide +kernel)
  have h11_32 : col 11 ≠ col 32 := h (11, 32) (by decide +kernel)
  have h7_11 : col 7 ≠ col 11 := h (7, 11) (by decide +kernel)
  have h11_39 : col 11 ≠ col 39 := h (11, 39) (by decide +kernel)
  have h14_39 : col 14 ≠ col 39 := h (14, 39) (by decide +kernel)
  have h26_42 : col 26 ≠ col 42 := h (26, 42) (by decide +kernel)
  have h21_26 : col 21 ≠ col 26 := h (21, 26) (by decide +kernel)
  have h2_14 : col 2 ≠ col 14 := h (2, 14) (by decide +kernel)
  have h2_43 : col 2 ≠ col 43 := h (2, 43) (by decide +kernel)
  have h21_27 : col 21 ≠ col 27 := h (21, 27) (by decide +kernel)
  have h17_27 : col 17 ≠ col 27 := h (17, 27) (by decide +kernel)
  have h12_43 : col 12 ≠ col 43 := h (12, 43) (by decide +kernel)
  have h6_12 : col 6 ≠ col 12 := h (6, 12) (by decide +kernel)
  have h17_44 : col 17 ≠ col 44 := h (17, 44) (by decide +kernel)
  have h30_44 : col 30 ≠ col 44 := h (30, 44) (by decide +kernel)
  have h3_6 : col 3 ≠ col 6 := h (3, 6) (by decide +kernel)
  have h3_35 : col 3 ≠ col 35 := h (3, 35) (by decide +kernel)
  have h8_30 : col 8 ≠ col 30 := h (8, 30) (by decide +kernel)
  have h8_11 : col 8 ≠ col 11 := h (8, 11) (by decide +kernel)
  have h35_41 : col 35 ≠ col 41 := h (35, 41) (by decide +kernel)
  have h41_42 : col 41 ≠ col 42 := h (41, 42) (by decide +kernel)
  have h23_41 : col 23 ≠ col 41 := h (23, 41) (by decide +kernel)
  have h23_26 : col 23 ≠ col 26 := h (23, 26) (by decide +kernel)
  have h23_39 : col 23 ≠ col 39 := h (23, 39) (by decide +kernel)
  have h2_23 : col 2 ≠ col 23 := h (2, 23) (by decide +kernel)
  have h23_27 : col 23 ≠ col 27 := h (23, 27) (by decide +kernel)
  have h12_23 : col 12 ≠ col 23 := h (12, 23) (by decide +kernel)
  have h23_44 : col 23 ≠ col 44 := h (23, 44) (by decide +kernel)
  have h3_23 : col 3 ≠ col 23 := h (3, 23) (by decide +kernel)
  have h8_23 : col 8 ≠ col 23 := h (8, 23) (by decide +kernel)
  have strip0 := combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (squareRise h9_45.symm h1_9.symm h0_45.symm h0_1) (squareRise h1_9.symm h1_13 h9_24 h13_24.symm)) (squareRise h1_13 h4_13.symm h1_31 h4_31.symm)) (squareRise h4_13.symm h4_28 h13_38 h28_38.symm)) (squareRise h4_28 h5_28.symm h4_18 h5_18.symm)) (squareRise h5_28.symm h5_40 h28_37 h37_40)) (squareRise h5_40 h34_40.symm h5_36 h34_36.symm)) (squareRise h34_40.symm h34_45 h33_40.symm h33_45)) (squareRise h34_45 h9_45.symm h22_34.symm h9_22.symm)
  have strip1 := combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (squareRise h9_22.symm h9_24 h7_22.symm h7_24) (squareRise h0_1 h1_31 h0_15 h15_31)) (squareRise h13_24.symm h13_38 h24_25 h25_38)) (squareRise h4_31.symm h4_18 h16_31.symm h16_18)) (squareRise h28_38.symm h28_37 h29_38.symm h29_37)) (squareRise h5_18.symm h5_36 h18_19 h19_36)) (squareRise h37_40 h33_40.symm h10_37.symm h10_33)) (squareRise h34_36.symm h22_34.symm h32_36.symm h22_32.symm)) (squareRise h33_45 h0_45.symm h20_33.symm h0_20.symm)
  have strip2 := combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (squareRise h0_20.symm h0_15 h20_42 h15_42.symm) (squareRise h7_24 h24_25 h7_14 h14_25)) (squareRise h15_31 h16_31.symm h15_21 h16_21.symm)) (squareRise h25_38 h29_38.symm h25_43 h29_43.symm)) (squareRise h16_18 h18_19 h16_17 h17_19)) (squareRise h29_37 h10_37.symm h6_29.symm h6_10)) (squareRise h19_36 h32_36.symm h19_30 h30_32)) (squareRise h10_33 h20_33.symm h10_35 h20_35.symm)) (squareRise h22_32.symm h7_22.symm h11_32.symm h7_11.symm)
  have strip3 := combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (squareRise h7_11.symm h7_14 h11_39 h14_39.symm) (squareRise h15_42.symm h15_21 h26_42.symm h21_26.symm)) (squareRise h14_25 h25_43 h2_14.symm h2_43)) (squareRise h16_21.symm h16_17 h21_27 h17_27.symm)) (squareRise h29_43.symm h6_29.symm h12_43.symm h6_12.symm)) (squareRise h17_19 h19_30 h17_44 h30_44.symm)) (squareRise h6_10 h10_35 h3_6.symm h3_35)) (squareRise h30_32 h11_32.symm h8_30.symm h8_11)) (squareRise h20_35.symm h20_42 h35_41 h41_42)
  have strip4 := combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (squareRise h41_42 h26_42.symm h23_41.symm h23_26) (squareRise h14_39.symm h2_14.symm h23_39.symm h2_23.symm)) (squareRise h21_26.symm h21_27 h23_26.symm h23_27)) (squareRise h2_43 h12_43.symm h2_23 h12_23.symm)) (squareRise h17_27.symm h17_44 h23_27.symm h23_44)) (squareRise h6_12.symm h3_6.symm h12_23 h3_23.symm)) (squareRise h30_44.symm h8_30.symm h23_44.symm h8_23.symm)) (squareRise h3_35 h35_41 h3_23 h23_41)) (squareRise h8_11 h11_39 h8_23 h23_39)
  have cap := combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (reverseRise h23_39.symm) (reverseRise h23_26.symm)) (reverseRise h2_23)) (reverseRise h23_27.symm)) (reverseRise h12_23)) (reverseRise h23_44.symm)) (reverseRise h3_23)) (reverseRise h8_23)) (reverseRise h23_41.symm)
  let m := upStepCount (col 9) (col 1) + upStepCount (col 1) (col 13) + upStepCount (col 13) (col 4) + upStepCount (col 4) (col 28) + upStepCount (col 28) (col 5) + upStepCount (col 5) (col 40) + upStepCount (col 40) (col 34) + upStepCount (col 34) (col 45) + upStepCount (col 45) (col 9)
  apply oddRiseCount m
  unfold m
  calc
    _ = (upStepCount (col 45) (col 9) + upStepCount (col 9) (col 1)) + (upStepCount (col 9) (col 1) + upStepCount (col 1) (col 13)) + (upStepCount (col 1) (col 13) + upStepCount (col 13) (col 4)) + (upStepCount (col 13) (col 4) + upStepCount (col 4) (col 28)) + (upStepCount (col 4) (col 28) + upStepCount (col 28) (col 5)) + (upStepCount (col 28) (col 5) + upStepCount (col 5) (col 40)) + (upStepCount (col 5) (col 40) + upStepCount (col 40) (col 34)) + (upStepCount (col 40) (col 34) + upStepCount (col 34) (col 45)) + (upStepCount (col 34) (col 45) + upStepCount (col 45) (col 9)) := by ac_rfl
    _ = (upStepCount (col 45) (col 0) + upStepCount (col 0) (col 1)) + (upStepCount (col 9) (col 24) + upStepCount (col 24) (col 13)) + (upStepCount (col 1) (col 31) + upStepCount (col 31) (col 4)) + (upStepCount (col 13) (col 38) + upStepCount (col 38) (col 28)) + (upStepCount (col 4) (col 18) + upStepCount (col 18) (col 5)) + (upStepCount (col 28) (col 37) + upStepCount (col 37) (col 40)) + (upStepCount (col 5) (col 36) + upStepCount (col 36) (col 34)) + (upStepCount (col 40) (col 33) + upStepCount (col 33) (col 45)) + (upStepCount (col 34) (col 22) + upStepCount (col 22) (col 9)) := strip0
    _ = (upStepCount (col 22) (col 9) + upStepCount (col 9) (col 24)) + (upStepCount (col 0) (col 1) + upStepCount (col 1) (col 31)) + (upStepCount (col 24) (col 13) + upStepCount (col 13) (col 38)) + (upStepCount (col 31) (col 4) + upStepCount (col 4) (col 18)) + (upStepCount (col 38) (col 28) + upStepCount (col 28) (col 37)) + (upStepCount (col 18) (col 5) + upStepCount (col 5) (col 36)) + (upStepCount (col 37) (col 40) + upStepCount (col 40) (col 33)) + (upStepCount (col 36) (col 34) + upStepCount (col 34) (col 22)) + (upStepCount (col 33) (col 45) + upStepCount (col 45) (col 0)) := by ac_rfl
    _ = (upStepCount (col 22) (col 7) + upStepCount (col 7) (col 24)) + (upStepCount (col 0) (col 15) + upStepCount (col 15) (col 31)) + (upStepCount (col 24) (col 25) + upStepCount (col 25) (col 38)) + (upStepCount (col 31) (col 16) + upStepCount (col 16) (col 18)) + (upStepCount (col 38) (col 29) + upStepCount (col 29) (col 37)) + (upStepCount (col 18) (col 19) + upStepCount (col 19) (col 36)) + (upStepCount (col 37) (col 10) + upStepCount (col 10) (col 33)) + (upStepCount (col 36) (col 32) + upStepCount (col 32) (col 22)) + (upStepCount (col 33) (col 20) + upStepCount (col 20) (col 0)) := strip1
    _ = (upStepCount (col 20) (col 0) + upStepCount (col 0) (col 15)) + (upStepCount (col 7) (col 24) + upStepCount (col 24) (col 25)) + (upStepCount (col 15) (col 31) + upStepCount (col 31) (col 16)) + (upStepCount (col 25) (col 38) + upStepCount (col 38) (col 29)) + (upStepCount (col 16) (col 18) + upStepCount (col 18) (col 19)) + (upStepCount (col 29) (col 37) + upStepCount (col 37) (col 10)) + (upStepCount (col 19) (col 36) + upStepCount (col 36) (col 32)) + (upStepCount (col 10) (col 33) + upStepCount (col 33) (col 20)) + (upStepCount (col 32) (col 22) + upStepCount (col 22) (col 7)) := by ac_rfl
    _ = (upStepCount (col 20) (col 42) + upStepCount (col 42) (col 15)) + (upStepCount (col 7) (col 14) + upStepCount (col 14) (col 25)) + (upStepCount (col 15) (col 21) + upStepCount (col 21) (col 16)) + (upStepCount (col 25) (col 43) + upStepCount (col 43) (col 29)) + (upStepCount (col 16) (col 17) + upStepCount (col 17) (col 19)) + (upStepCount (col 29) (col 6) + upStepCount (col 6) (col 10)) + (upStepCount (col 19) (col 30) + upStepCount (col 30) (col 32)) + (upStepCount (col 10) (col 35) + upStepCount (col 35) (col 20)) + (upStepCount (col 32) (col 11) + upStepCount (col 11) (col 7)) := strip2
    _ = (upStepCount (col 11) (col 7) + upStepCount (col 7) (col 14)) + (upStepCount (col 42) (col 15) + upStepCount (col 15) (col 21)) + (upStepCount (col 14) (col 25) + upStepCount (col 25) (col 43)) + (upStepCount (col 21) (col 16) + upStepCount (col 16) (col 17)) + (upStepCount (col 43) (col 29) + upStepCount (col 29) (col 6)) + (upStepCount (col 17) (col 19) + upStepCount (col 19) (col 30)) + (upStepCount (col 6) (col 10) + upStepCount (col 10) (col 35)) + (upStepCount (col 30) (col 32) + upStepCount (col 32) (col 11)) + (upStepCount (col 35) (col 20) + upStepCount (col 20) (col 42)) := by ac_rfl
    _ = (upStepCount (col 11) (col 39) + upStepCount (col 39) (col 14)) + (upStepCount (col 42) (col 26) + upStepCount (col 26) (col 21)) + (upStepCount (col 14) (col 2) + upStepCount (col 2) (col 43)) + (upStepCount (col 21) (col 27) + upStepCount (col 27) (col 17)) + (upStepCount (col 43) (col 12) + upStepCount (col 12) (col 6)) + (upStepCount (col 17) (col 44) + upStepCount (col 44) (col 30)) + (upStepCount (col 6) (col 3) + upStepCount (col 3) (col 35)) + (upStepCount (col 30) (col 8) + upStepCount (col 8) (col 11)) + (upStepCount (col 35) (col 41) + upStepCount (col 41) (col 42)) := strip3
    _ = (upStepCount (col 41) (col 42) + upStepCount (col 42) (col 26)) + (upStepCount (col 39) (col 14) + upStepCount (col 14) (col 2)) + (upStepCount (col 26) (col 21) + upStepCount (col 21) (col 27)) + (upStepCount (col 2) (col 43) + upStepCount (col 43) (col 12)) + (upStepCount (col 27) (col 17) + upStepCount (col 17) (col 44)) + (upStepCount (col 12) (col 6) + upStepCount (col 6) (col 3)) + (upStepCount (col 44) (col 30) + upStepCount (col 30) (col 8)) + (upStepCount (col 3) (col 35) + upStepCount (col 35) (col 41)) + (upStepCount (col 8) (col 11) + upStepCount (col 11) (col 39)) := by ac_rfl
    _ = (upStepCount (col 41) (col 23) + upStepCount (col 23) (col 26)) + (upStepCount (col 39) (col 23) + upStepCount (col 23) (col 2)) + (upStepCount (col 26) (col 23) + upStepCount (col 23) (col 27)) + (upStepCount (col 2) (col 23) + upStepCount (col 23) (col 12)) + (upStepCount (col 27) (col 23) + upStepCount (col 23) (col 44)) + (upStepCount (col 12) (col 23) + upStepCount (col 23) (col 3)) + (upStepCount (col 44) (col 23) + upStepCount (col 23) (col 8)) + (upStepCount (col 3) (col 23) + upStepCount (col 23) (col 41)) + (upStepCount (col 8) (col 23) + upStepCount (col 23) (col 39)) := strip4
    _ = (upStepCount (col 39) (col 23) + upStepCount (col 23) (col 39)) + (upStepCount (col 26) (col 23) + upStepCount (col 23) (col 26)) + (upStepCount (col 2) (col 23) + upStepCount (col 23) (col 2)) + (upStepCount (col 27) (col 23) + upStepCount (col 23) (col 27)) + (upStepCount (col 12) (col 23) + upStepCount (col 23) (col 12)) + (upStepCount (col 44) (col 23) + upStepCount (col 23) (col 44)) + (upStepCount (col 3) (col 23) + upStepCount (col 23) (col 3)) + (upStepCount (col 8) (col 23) + upStepCount (col 23) (col 8)) + (upStepCount (col 41) (col 23) + upStepCount (col 23) (col 41)) := by ac_rfl
    _ = 9 := cap
