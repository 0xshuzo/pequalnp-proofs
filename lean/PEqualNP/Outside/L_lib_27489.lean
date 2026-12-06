import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27489_aux

def upStepCount (a b : Fin 3) : Nat := if a < b then 1 else 0

theorem squareRise : ∀ {a b c d : Fin 3}, a ≠ b → b ≠ c → a ≠ d → d ≠ c →
    upStepCount a b + upStepCount b c = upStepCount a d + upStepCount d c := by decide +kernel

theorem reverseRise : ∀ {a b : Fin 3}, a ≠ b → upStepCount a b + upStepCount b a = 1 := by decide +kernel

theorem combineRise {a b c d : Nat} (x : a = b) (y : c = d) : a + c = b + d := by
  rw [x, y]

theorem oddRiseCount (m : Nat) (h : m + m = 9) : False := by omega

end PEqualNP.Outside.L_lib_27489_aux

open PEqualNP.Outside.L_lib_27489_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem PEqualNP.Outside.L_lib_27489 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 15), (0, 16), (0, 37), (1, 2), (1, 8), (1, 31), (2, 28), (2, 34), (3, 23), (3, 25), (3, 29), (3, 33), (4, 21), (4, 26), (4, 35), (4, 39), (5, 31), (5, 35), (5, 39), (6, 15), (6, 25), (6, 29), (6, 37), (7, 26), (7, 27), (7, 30), (7, 39), (8, 24), (8, 34), (8, 38), (9, 17), (9, 23), (9, 32), (9, 33), (10, 15), (10, 29), (10, 31), (11, 37), (11, 40), (12, 27), (12, 31), (12, 39), (13, 29), (13, 31), (13, 33), (14, 17), (14, 21), (14, 32), (14, 35), (15, 28), (16, 21), (16, 32), (16, 34), (17, 19), (17, 22), (18, 31), (18, 36), (19, 31), (19, 35), (20, 23), (20, 24), (20, 32), (20, 34), (21, 37), (22, 31), (22, 33), (23, 30), (24, 27), (24, 30), (25, 26), (25, 30), (26, 37), (27, 38), (28, 31), (31, 36), (31, 38), (37, 40)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  rintro ⟨col, h⟩
  have h16_32 : col 16 ≠ col 32 := h (16, 32) (by decide +kernel)
  have h16_21 : col 16 ≠ col 21 := h (16, 21) (by decide +kernel)
  have h14_32 : col 14 ≠ col 32 := h (14, 32) (by decide +kernel)
  have h14_21 : col 14 ≠ col 21 := h (14, 21) (by decide +kernel)
  have h21_37 : col 21 ≠ col 37 := h (21, 37) (by decide +kernel)
  have h0_16 : col 0 ≠ col 16 := h (0, 16) (by decide +kernel)
  have h0_37 : col 0 ≠ col 37 := h (0, 37) (by decide +kernel)
  have h26_37 : col 26 ≠ col 37 := h (26, 37) (by decide +kernel)
  have h4_21 : col 4 ≠ col 21 := h (4, 21) (by decide +kernel)
  have h4_26 : col 4 ≠ col 26 := h (4, 26) (by decide +kernel)
  have h25_26 : col 25 ≠ col 26 := h (25, 26) (by decide +kernel)
  have h6_37 : col 6 ≠ col 37 := h (6, 37) (by decide +kernel)
  have h6_25 : col 6 ≠ col 25 := h (6, 25) (by decide +kernel)
  have h25_30 : col 25 ≠ col 30 := h (25, 30) (by decide +kernel)
  have h7_26 : col 7 ≠ col 26 := h (7, 26) (by decide +kernel)
  have h7_30 : col 7 ≠ col 30 := h (7, 30) (by decide +kernel)
  have h23_30 : col 23 ≠ col 30 := h (23, 30) (by decide +kernel)
  have h3_25 : col 3 ≠ col 25 := h (3, 25) (by decide +kernel)
  have h3_23 : col 3 ≠ col 23 := h (3, 23) (by decide +kernel)
  have h20_23 : col 20 ≠ col 23 := h (20, 23) (by decide +kernel)
  have h24_30 : col 24 ≠ col 30 := h (24, 30) (by decide +kernel)
  have h20_24 : col 20 ≠ col 24 := h (20, 24) (by decide +kernel)
  have h20_32 : col 20 ≠ col 32 := h (20, 32) (by decide +kernel)
  have h9_23 : col 9 ≠ col 23 := h (9, 23) (by decide +kernel)
  have h9_32 : col 9 ≠ col 32 := h (9, 32) (by decide +kernel)
  have h20_34 : col 20 ≠ col 34 := h (20, 34) (by decide +kernel)
  have h16_34 : col 16 ≠ col 34 := h (16, 34) (by decide +kernel)
  have h2_34 : col 2 ≠ col 34 := h (2, 34) (by decide +kernel)
  have h0_2 : col 0 ≠ col 2 := h (0, 2) (by decide +kernel)
  have h14_35 : col 14 ≠ col 35 := h (14, 35) (by decide +kernel)
  have h4_35 : col 4 ≠ col 35 := h (4, 35) (by decide +kernel)
  have h0_15 : col 0 ≠ col 15 := h (0, 15) (by decide +kernel)
  have h6_15 : col 6 ≠ col 15 := h (6, 15) (by decide +kernel)
  have h4_39 : col 4 ≠ col 39 := h (4, 39) (by decide +kernel)
  have h7_39 : col 7 ≠ col 39 := h (7, 39) (by decide +kernel)
  have h6_29 : col 6 ≠ col 29 := h (6, 29) (by decide +kernel)
  have h3_29 : col 3 ≠ col 29 := h (3, 29) (by decide +kernel)
  have h7_27 : col 7 ≠ col 27 := h (7, 27) (by decide +kernel)
  have h24_27 : col 24 ≠ col 27 := h (24, 27) (by decide +kernel)
  have h3_33 : col 3 ≠ col 33 := h (3, 33) (by decide +kernel)
  have h9_33 : col 9 ≠ col 33 := h (9, 33) (by decide +kernel)
  have h8_24 : col 8 ≠ col 24 := h (8, 24) (by decide +kernel)
  have h8_34 : col 8 ≠ col 34 := h (8, 34) (by decide +kernel)
  have h9_17 : col 9 ≠ col 17 := h (9, 17) (by decide +kernel)
  have h14_17 : col 14 ≠ col 17 := h (14, 17) (by decide +kernel)
  have h17_19 : col 17 ≠ col 19 := h (17, 19) (by decide +kernel)
  have h19_35 : col 19 ≠ col 35 := h (19, 35) (by decide +kernel)
  have h2_28 : col 2 ≠ col 28 := h (2, 28) (by decide +kernel)
  have h15_28 : col 15 ≠ col 28 := h (15, 28) (by decide +kernel)
  have h5_35 : col 5 ≠ col 35 := h (5, 35) (by decide +kernel)
  have h5_39 : col 5 ≠ col 39 := h (5, 39) (by decide +kernel)
  have h10_15 : col 10 ≠ col 15 := h (10, 15) (by decide +kernel)
  have h10_29 : col 10 ≠ col 29 := h (10, 29) (by decide +kernel)
  have h12_39 : col 12 ≠ col 39 := h (12, 39) (by decide +kernel)
  have h12_27 : col 12 ≠ col 27 := h (12, 27) (by decide +kernel)
  have h13_29 : col 13 ≠ col 29 := h (13, 29) (by decide +kernel)
  have h13_33 : col 13 ≠ col 33 := h (13, 33) (by decide +kernel)
  have h27_38 : col 27 ≠ col 38 := h (27, 38) (by decide +kernel)
  have h8_38 : col 8 ≠ col 38 := h (8, 38) (by decide +kernel)
  have h22_33 : col 22 ≠ col 33 := h (22, 33) (by decide +kernel)
  have h17_22 : col 17 ≠ col 22 := h (17, 22) (by decide +kernel)
  have h1_8 : col 1 ≠ col 8 := h (1, 8) (by decide +kernel)
  have h1_2 : col 1 ≠ col 2 := h (1, 2) (by decide +kernel)
  have h1_31 : col 1 ≠ col 31 := h (1, 31) (by decide +kernel)
  have h28_31 : col 28 ≠ col 31 := h (28, 31) (by decide +kernel)
  have h19_31 : col 19 ≠ col 31 := h (19, 31) (by decide +kernel)
  have h5_31 : col 5 ≠ col 31 := h (5, 31) (by decide +kernel)
  have h10_31 : col 10 ≠ col 31 := h (10, 31) (by decide +kernel)
  have h12_31 : col 12 ≠ col 31 := h (12, 31) (by decide +kernel)
  have h13_31 : col 13 ≠ col 31 := h (13, 31) (by decide +kernel)
  have h31_38 : col 31 ≠ col 38 := h (31, 38) (by decide +kernel)
  have h22_31 : col 22 ≠ col 31 := h (22, 31) (by decide +kernel)
  have strip0 := combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (squareRise h16_32.symm h16_21 h14_32.symm h14_21) (squareRise h16_21 h21_37 h0_16.symm h0_37)) (squareRise h21_37 h26_37.symm h4_21.symm h4_26)) (squareRise h26_37.symm h25_26.symm h6_37.symm h6_25)) (squareRise h25_26.symm h25_30 h7_26.symm h7_30)) (squareRise h25_30 h23_30.symm h3_25.symm h3_23)) (squareRise h23_30.symm h20_23.symm h24_30.symm h20_24.symm)) (squareRise h20_23.symm h20_32 h9_23.symm h9_32)) (squareRise h20_32 h16_32.symm h20_34 h16_34.symm)
  have strip1 := combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (squareRise h16_34.symm h0_16.symm h2_34.symm h0_2.symm) (squareRise h14_21 h4_21.symm h14_35 h4_35.symm)) (squareRise h0_37 h6_37.symm h0_15 h6_15.symm)) (squareRise h4_26 h7_26.symm h4_39 h7_39.symm)) (squareRise h6_25 h3_25.symm h6_29 h3_29.symm)) (squareRise h7_30 h24_30.symm h7_27 h24_27.symm)) (squareRise h3_23 h9_23.symm h3_33 h9_33.symm)) (squareRise h20_24.symm h20_34 h8_24.symm h8_34)) (squareRise h9_32 h14_32.symm h9_17 h14_17.symm)
  have strip2 := combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (squareRise h14_17.symm h14_35 h17_19 h19_35) (squareRise h0_2.symm h0_15 h2_28 h15_28.symm)) (squareRise h4_35.symm h4_39 h5_35.symm h5_39)) (squareRise h6_15.symm h6_29 h10_15.symm h10_29)) (squareRise h7_39.symm h7_27 h12_39.symm h12_27)) (squareRise h3_29.symm h3_33 h13_29.symm h13_33)) (squareRise h24_27.symm h8_24.symm h27_38 h8_38.symm)) (squareRise h9_33.symm h9_17 h22_33.symm h17_22.symm)) (squareRise h8_34 h2_34.symm h1_8.symm h1_2)
  have strip3 := combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (squareRise h1_2 h2_28 h1_31 h28_31.symm) (squareRise h19_35 h5_35.symm h19_31 h5_31.symm)) (squareRise h15_28.symm h10_15.symm h28_31 h10_31.symm)) (squareRise h5_39 h12_39.symm h5_31 h12_31.symm)) (squareRise h10_29 h13_29.symm h10_31 h13_31.symm)) (squareRise h12_27 h27_38 h12_31 h31_38)) (squareRise h13_33 h22_33.symm h13_31 h22_31.symm)) (squareRise h8_38.symm h1_8.symm h31_38.symm h1_31.symm)) (squareRise h17_22.symm h17_19 h22_31 h19_31.symm)
  have cap := combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (combineRise (reverseRise h19_31) (reverseRise h28_31)) (reverseRise h5_31)) (reverseRise h10_31)) (reverseRise h12_31)) (reverseRise h13_31)) (reverseRise h31_38.symm)) (reverseRise h22_31)) (reverseRise h1_31)
  let m := upStepCount (col 16) (col 21) + upStepCount (col 21) (col 37) + upStepCount (col 37) (col 26) + upStepCount (col 26) (col 25) + upStepCount (col 25) (col 30) + upStepCount (col 30) (col 23) + upStepCount (col 23) (col 20) + upStepCount (col 20) (col 32) + upStepCount (col 32) (col 16)
  apply oddRiseCount m
  unfold m
  calc
    _ = (upStepCount (col 32) (col 16) + upStepCount (col 16) (col 21)) + (upStepCount (col 16) (col 21) + upStepCount (col 21) (col 37)) + (upStepCount (col 21) (col 37) + upStepCount (col 37) (col 26)) + (upStepCount (col 37) (col 26) + upStepCount (col 26) (col 25)) + (upStepCount (col 26) (col 25) + upStepCount (col 25) (col 30)) + (upStepCount (col 25) (col 30) + upStepCount (col 30) (col 23)) + (upStepCount (col 30) (col 23) + upStepCount (col 23) (col 20)) + (upStepCount (col 23) (col 20) + upStepCount (col 20) (col 32)) + (upStepCount (col 20) (col 32) + upStepCount (col 32) (col 16)) := by ac_rfl
    _ = (upStepCount (col 32) (col 14) + upStepCount (col 14) (col 21)) + (upStepCount (col 16) (col 0) + upStepCount (col 0) (col 37)) + (upStepCount (col 21) (col 4) + upStepCount (col 4) (col 26)) + (upStepCount (col 37) (col 6) + upStepCount (col 6) (col 25)) + (upStepCount (col 26) (col 7) + upStepCount (col 7) (col 30)) + (upStepCount (col 25) (col 3) + upStepCount (col 3) (col 23)) + (upStepCount (col 30) (col 24) + upStepCount (col 24) (col 20)) + (upStepCount (col 23) (col 9) + upStepCount (col 9) (col 32)) + (upStepCount (col 20) (col 34) + upStepCount (col 34) (col 16)) := strip0
    _ = (upStepCount (col 34) (col 16) + upStepCount (col 16) (col 0)) + (upStepCount (col 14) (col 21) + upStepCount (col 21) (col 4)) + (upStepCount (col 0) (col 37) + upStepCount (col 37) (col 6)) + (upStepCount (col 4) (col 26) + upStepCount (col 26) (col 7)) + (upStepCount (col 6) (col 25) + upStepCount (col 25) (col 3)) + (upStepCount (col 7) (col 30) + upStepCount (col 30) (col 24)) + (upStepCount (col 3) (col 23) + upStepCount (col 23) (col 9)) + (upStepCount (col 24) (col 20) + upStepCount (col 20) (col 34)) + (upStepCount (col 9) (col 32) + upStepCount (col 32) (col 14)) := by ac_rfl
    _ = (upStepCount (col 34) (col 2) + upStepCount (col 2) (col 0)) + (upStepCount (col 14) (col 35) + upStepCount (col 35) (col 4)) + (upStepCount (col 0) (col 15) + upStepCount (col 15) (col 6)) + (upStepCount (col 4) (col 39) + upStepCount (col 39) (col 7)) + (upStepCount (col 6) (col 29) + upStepCount (col 29) (col 3)) + (upStepCount (col 7) (col 27) + upStepCount (col 27) (col 24)) + (upStepCount (col 3) (col 33) + upStepCount (col 33) (col 9)) + (upStepCount (col 24) (col 8) + upStepCount (col 8) (col 34)) + (upStepCount (col 9) (col 17) + upStepCount (col 17) (col 14)) := strip1
    _ = (upStepCount (col 17) (col 14) + upStepCount (col 14) (col 35)) + (upStepCount (col 2) (col 0) + upStepCount (col 0) (col 15)) + (upStepCount (col 35) (col 4) + upStepCount (col 4) (col 39)) + (upStepCount (col 15) (col 6) + upStepCount (col 6) (col 29)) + (upStepCount (col 39) (col 7) + upStepCount (col 7) (col 27)) + (upStepCount (col 29) (col 3) + upStepCount (col 3) (col 33)) + (upStepCount (col 27) (col 24) + upStepCount (col 24) (col 8)) + (upStepCount (col 33) (col 9) + upStepCount (col 9) (col 17)) + (upStepCount (col 8) (col 34) + upStepCount (col 34) (col 2)) := by ac_rfl
    _ = (upStepCount (col 17) (col 19) + upStepCount (col 19) (col 35)) + (upStepCount (col 2) (col 28) + upStepCount (col 28) (col 15)) + (upStepCount (col 35) (col 5) + upStepCount (col 5) (col 39)) + (upStepCount (col 15) (col 10) + upStepCount (col 10) (col 29)) + (upStepCount (col 39) (col 12) + upStepCount (col 12) (col 27)) + (upStepCount (col 29) (col 13) + upStepCount (col 13) (col 33)) + (upStepCount (col 27) (col 38) + upStepCount (col 38) (col 8)) + (upStepCount (col 33) (col 22) + upStepCount (col 22) (col 17)) + (upStepCount (col 8) (col 1) + upStepCount (col 1) (col 2)) := strip2
    _ = (upStepCount (col 1) (col 2) + upStepCount (col 2) (col 28)) + (upStepCount (col 19) (col 35) + upStepCount (col 35) (col 5)) + (upStepCount (col 28) (col 15) + upStepCount (col 15) (col 10)) + (upStepCount (col 5) (col 39) + upStepCount (col 39) (col 12)) + (upStepCount (col 10) (col 29) + upStepCount (col 29) (col 13)) + (upStepCount (col 12) (col 27) + upStepCount (col 27) (col 38)) + (upStepCount (col 13) (col 33) + upStepCount (col 33) (col 22)) + (upStepCount (col 38) (col 8) + upStepCount (col 8) (col 1)) + (upStepCount (col 22) (col 17) + upStepCount (col 17) (col 19)) := by ac_rfl
    _ = (upStepCount (col 1) (col 31) + upStepCount (col 31) (col 28)) + (upStepCount (col 19) (col 31) + upStepCount (col 31) (col 5)) + (upStepCount (col 28) (col 31) + upStepCount (col 31) (col 10)) + (upStepCount (col 5) (col 31) + upStepCount (col 31) (col 12)) + (upStepCount (col 10) (col 31) + upStepCount (col 31) (col 13)) + (upStepCount (col 12) (col 31) + upStepCount (col 31) (col 38)) + (upStepCount (col 13) (col 31) + upStepCount (col 31) (col 22)) + (upStepCount (col 38) (col 31) + upStepCount (col 31) (col 1)) + (upStepCount (col 22) (col 31) + upStepCount (col 31) (col 19)) := strip3
    _ = (upStepCount (col 19) (col 31) + upStepCount (col 31) (col 19)) + (upStepCount (col 28) (col 31) + upStepCount (col 31) (col 28)) + (upStepCount (col 5) (col 31) + upStepCount (col 31) (col 5)) + (upStepCount (col 10) (col 31) + upStepCount (col 31) (col 10)) + (upStepCount (col 12) (col 31) + upStepCount (col 31) (col 12)) + (upStepCount (col 13) (col 31) + upStepCount (col 31) (col 13)) + (upStepCount (col 38) (col 31) + upStepCount (col 31) (col 38)) + (upStepCount (col 22) (col 31) + upStepCount (col 31) (col 22)) + (upStepCount (col 1) (col 31) + upStepCount (col 31) (col 1)) := by ac_rfl
    _ = 9 := cap
