import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27621_aux

def upStepCount (a b : Fin 3) : Nat := if a < b then 1 else 0

theorem squareRise : ∀ {a b c d : Fin 3}, a ≠ b → b ≠ c → a ≠ d → d ≠ c →
    upStepCount a b + upStepCount b c = upStepCount a d + upStepCount d c := by decide +kernel

theorem reverseRise : ∀ {a b : Fin 3}, a ≠ b → upStepCount a b + upStepCount b a = 1 := by decide +kernel

theorem combineRise {a b c d : Nat} (x : a = b) (y : c = d) : a + c = b + d := by
  rw [x, y]

theorem oddRiseCount (m : Nat) (h : m + m = 5) : False := by omega

end PEqualNP.Outside.L_lib_27621_aux

open PEqualNP.Outside.L_lib_27621_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem PEqualNP.Outside.L_lib_27621 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 16), (0, 20), (0, 43), (0, 44), (1, 3), (1, 11), (1, 30), (1, 39), (2, 8), (2, 13), (2, 43), (2, 49), (3, 18), (3, 26), (3, 37), (3, 50), (4, 7), (4, 15), (4, 25), (4, 42), (5, 14), (5, 21), (5, 46), (6, 9), (6, 10), (6, 12), (6, 19), (6, 28), (7, 23), (7, 24), (7, 41), (8, 16), (8, 20), (8, 38), (9, 26), (9, 40), (9, 50), (10, 37), (10, 44), (10, 50), (11, 34), (11, 46), (12, 18), (12, 26), (12, 38), (12, 40), (13, 38), (13, 40), (13, 51), (14, 15), (14, 32), (14, 42), (15, 22), (15, 29), (16, 17), (16, 48), (17, 18), (17, 33), (17, 38), (19, 40), (19, 49), (19, 51), (20, 49), (20, 51), (21, 33), (21, 39), (21, 42), (22, 27), (22, 32), (22, 35), (23, 25), (23, 31), (23, 45), (24, 29), (24, 31), (24, 47), (25, 29), (25, 47), (27, 29), (27, 31), (27, 34), (27, 36), (28, 43), (28, 44), (28, 49), (30, 31), (30, 34), (30, 45), (32, 46), (33, 41), (33, 45), (33, 48), (34, 35), (35, 46), (36, 41), (37, 48), (39, 46), (41, 42), (41, 47), (43, 51), (44, 48), (45, 47)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  rintro ⟨col, h⟩
  have same1 : col 1 = col 33 := by
    apply Classical.byContradiction
    intro contra
    have h1_33 : col 1 ≠ col 33 := contra
    have h7_24 : col 7 ≠ col 24 := h (7, 24) (by decide +kernel)
    have h7_23 : col 7 ≠ col 23 := h (7, 23) (by decide +kernel)
    have h24_31 : col 24 ≠ col 31 := h (24, 31) (by decide +kernel)
    have h23_31 : col 23 ≠ col 31 := h (23, 31) (by decide +kernel)
    have h23_25 : col 23 ≠ col 25 := h (23, 25) (by decide +kernel)
    have h4_7 : col 4 ≠ col 7 := h (4, 7) (by decide +kernel)
    have h4_25 : col 4 ≠ col 25 := h (4, 25) (by decide +kernel)
    have h25_47 : col 25 ≠ col 47 := h (25, 47) (by decide +kernel)
    have h23_45 : col 23 ≠ col 45 := h (23, 45) (by decide +kernel)
    have h45_47 : col 45 ≠ col 47 := h (45, 47) (by decide +kernel)
    have h24_47 : col 24 ≠ col 47 := h (24, 47) (by decide +kernel)
    have h25_29 : col 25 ≠ col 29 := h (25, 29) (by decide +kernel)
    have h24_29 : col 24 ≠ col 29 := h (24, 29) (by decide +kernel)
    have h41_47 : col 41 ≠ col 47 := h (41, 47) (by decide +kernel)
    have h7_41 : col 7 ≠ col 41 := h (7, 41) (by decide +kernel)
    have h41_42 : col 41 ≠ col 42 := h (41, 42) (by decide +kernel)
    have h4_42 : col 4 ≠ col 42 := h (4, 42) (by decide +kernel)
    have h30_31 : col 30 ≠ col 31 := h (30, 31) (by decide +kernel)
    have h30_45 : col 30 ≠ col 45 := h (30, 45) (by decide +kernel)
    have h4_15 : col 4 ≠ col 15 := h (4, 15) (by decide +kernel)
    have h15_29 : col 15 ≠ col 29 := h (15, 29) (by decide +kernel)
    have h33_45 : col 33 ≠ col 45 := h (33, 45) (by decide +kernel)
    have h33_41 : col 33 ≠ col 41 := h (33, 41) (by decide +kernel)
    have h27_29 : col 27 ≠ col 29 := h (27, 29) (by decide +kernel)
    have h27_31 : col 27 ≠ col 31 := h (27, 31) (by decide +kernel)
    have h27_34 : col 27 ≠ col 34 := h (27, 34) (by decide +kernel)
    have h30_34 : col 30 ≠ col 34 := h (30, 34) (by decide +kernel)
    have h14_42 : col 14 ≠ col 42 := h (14, 42) (by decide +kernel)
    have h14_15 : col 14 ≠ col 15 := h (14, 15) (by decide +kernel)
    have h1_30 : col 1 ≠ col 30 := h (1, 30) (by decide +kernel)
    have h15_22 : col 15 ≠ col 22 := h (15, 22) (by decide +kernel)
    have h22_27 : col 22 ≠ col 27 := h (22, 27) (by decide +kernel)
    have h21_33 : col 21 ≠ col 33 := h (21, 33) (by decide +kernel)
    have h21_42 : col 21 ≠ col 42 := h (21, 42) (by decide +kernel)
    have h5_21 : col 5 ≠ col 21 := h (5, 21) (by decide +kernel)
    have h5_14 : col 5 ≠ col 14 := h (5, 14) (by decide +kernel)
    have h11_34 : col 11 ≠ col 34 := h (11, 34) (by decide +kernel)
    have h1_11 : col 1 ≠ col 11 := h (1, 11) (by decide +kernel)
    have h14_32 : col 14 ≠ col 32 := h (14, 32) (by decide +kernel)
    have h22_32 : col 22 ≠ col 32 := h (22, 32) (by decide +kernel)
    have h1_39 : col 1 ≠ col 39 := h (1, 39) (by decide +kernel)
    have h21_39 : col 21 ≠ col 39 := h (21, 39) (by decide +kernel)
    have h22_35 : col 22 ≠ col 35 := h (22, 35) (by decide +kernel)
    have h34_35 : col 34 ≠ col 35 := h (34, 35) (by decide +kernel)
    have h35_46 : col 35 ≠ col 46 := h (35, 46) (by decide +kernel)
    have h11_46 : col 11 ≠ col 46 := h (11, 46) (by decide +kernel)
    have h5_46 : col 5 ≠ col 46 := h (5, 46) (by decide +kernel)
    have h32_46 : col 32 ≠ col 46 := h (32, 46) (by decide +kernel)
    have h39_46 : col 39 ≠ col 46 := h (39, 46) (by decide +kernel)
    have strip0 := combineRise (combineRise (combineRise (combineRise (squareRise h7_24.symm h7_23 h24_31 h23_31.symm) (squareRise h7_23 h23_25 h4_7.symm h4_25)) (squareRise h23_25 h25_47 h23_45 h45_47)) (squareRise h25_47 h24_47.symm h25_29 h24_29.symm)) (squareRise h24_47.symm h7_24.symm h41_47.symm h7_41.symm)
    have strip1 := combineRise (combineRise (combineRise (combineRise (squareRise h7_41.symm h4_7.symm h41_42 h4_42.symm) (squareRise h23_31.symm h23_45 h30_31.symm h30_45)) (squareRise h4_25 h25_29 h4_15 h15_29)) (squareRise h45_47 h41_47.symm h33_45.symm h33_41)) (squareRise h24_29.symm h24_31 h27_29.symm h27_31)
    have strip2 := combineRise (combineRise (combineRise (combineRise (squareRise h27_31 h30_31.symm h27_34 h30_34.symm) (squareRise h4_42.symm h4_15 h14_42.symm h14_15)) (squareRise h30_45 h33_45.symm h1_30.symm h1_33)) (squareRise h15_29 h27_29.symm h15_22 h22_27)) (squareRise h33_41 h41_42 h21_33.symm h21_42)
    have strip3 := combineRise (combineRise (combineRise (combineRise (squareRise h21_42 h14_42.symm h5_21.symm h5_14) (squareRise h30_34.symm h1_30.symm h11_34.symm h1_11.symm)) (squareRise h14_15 h15_22 h14_32 h22_32.symm)) (squareRise h1_33 h21_33.symm h1_39 h21_39.symm)) (squareRise h22_27 h27_34 h22_35 h34_35.symm)
    have strip4 := combineRise (combineRise (combineRise (combineRise (squareRise h34_35.symm h11_34.symm h35_46 h11_46.symm) (squareRise h5_14 h14_32 h5_46 h32_46.symm)) (squareRise h1_11.symm h1_39 h11_46 h39_46.symm)) (squareRise h22_32.symm h22_35 h32_46 h35_46.symm)) (squareRise h21_39.symm h5_21.symm h39_46 h5_46.symm)
    have cap := combineRise (combineRise (combineRise (combineRise (reverseRise h5_46) (reverseRise h11_46)) (reverseRise h32_46)) (reverseRise h39_46)) (reverseRise h35_46)
    let m := upStepCount (col 7) (col 23) + upStepCount (col 23) (col 25) + upStepCount (col 25) (col 47) + upStepCount (col 47) (col 24) + upStepCount (col 24) (col 7)
    apply oddRiseCount m
    unfold m
    calc
      _ = (upStepCount (col 24) (col 7) + upStepCount (col 7) (col 23)) + (upStepCount (col 7) (col 23) + upStepCount (col 23) (col 25)) + (upStepCount (col 23) (col 25) + upStepCount (col 25) (col 47)) + (upStepCount (col 25) (col 47) + upStepCount (col 47) (col 24)) + (upStepCount (col 47) (col 24) + upStepCount (col 24) (col 7)) := by ac_rfl
      _ = (upStepCount (col 24) (col 31) + upStepCount (col 31) (col 23)) + (upStepCount (col 7) (col 4) + upStepCount (col 4) (col 25)) + (upStepCount (col 23) (col 45) + upStepCount (col 45) (col 47)) + (upStepCount (col 25) (col 29) + upStepCount (col 29) (col 24)) + (upStepCount (col 47) (col 41) + upStepCount (col 41) (col 7)) := strip0
      _ = (upStepCount (col 41) (col 7) + upStepCount (col 7) (col 4)) + (upStepCount (col 31) (col 23) + upStepCount (col 23) (col 45)) + (upStepCount (col 4) (col 25) + upStepCount (col 25) (col 29)) + (upStepCount (col 45) (col 47) + upStepCount (col 47) (col 41)) + (upStepCount (col 29) (col 24) + upStepCount (col 24) (col 31)) := by ac_rfl
      _ = (upStepCount (col 41) (col 42) + upStepCount (col 42) (col 4)) + (upStepCount (col 31) (col 30) + upStepCount (col 30) (col 45)) + (upStepCount (col 4) (col 15) + upStepCount (col 15) (col 29)) + (upStepCount (col 45) (col 33) + upStepCount (col 33) (col 41)) + (upStepCount (col 29) (col 27) + upStepCount (col 27) (col 31)) := strip1
      _ = (upStepCount (col 27) (col 31) + upStepCount (col 31) (col 30)) + (upStepCount (col 42) (col 4) + upStepCount (col 4) (col 15)) + (upStepCount (col 30) (col 45) + upStepCount (col 45) (col 33)) + (upStepCount (col 15) (col 29) + upStepCount (col 29) (col 27)) + (upStepCount (col 33) (col 41) + upStepCount (col 41) (col 42)) := by ac_rfl
      _ = (upStepCount (col 27) (col 34) + upStepCount (col 34) (col 30)) + (upStepCount (col 42) (col 14) + upStepCount (col 14) (col 15)) + (upStepCount (col 30) (col 1) + upStepCount (col 1) (col 33)) + (upStepCount (col 15) (col 22) + upStepCount (col 22) (col 27)) + (upStepCount (col 33) (col 21) + upStepCount (col 21) (col 42)) := strip2
      _ = (upStepCount (col 21) (col 42) + upStepCount (col 42) (col 14)) + (upStepCount (col 34) (col 30) + upStepCount (col 30) (col 1)) + (upStepCount (col 14) (col 15) + upStepCount (col 15) (col 22)) + (upStepCount (col 1) (col 33) + upStepCount (col 33) (col 21)) + (upStepCount (col 22) (col 27) + upStepCount (col 27) (col 34)) := by ac_rfl
      _ = (upStepCount (col 21) (col 5) + upStepCount (col 5) (col 14)) + (upStepCount (col 34) (col 11) + upStepCount (col 11) (col 1)) + (upStepCount (col 14) (col 32) + upStepCount (col 32) (col 22)) + (upStepCount (col 1) (col 39) + upStepCount (col 39) (col 21)) + (upStepCount (col 22) (col 35) + upStepCount (col 35) (col 34)) := strip3
      _ = (upStepCount (col 35) (col 34) + upStepCount (col 34) (col 11)) + (upStepCount (col 5) (col 14) + upStepCount (col 14) (col 32)) + (upStepCount (col 11) (col 1) + upStepCount (col 1) (col 39)) + (upStepCount (col 32) (col 22) + upStepCount (col 22) (col 35)) + (upStepCount (col 39) (col 21) + upStepCount (col 21) (col 5)) := by ac_rfl
      _ = (upStepCount (col 35) (col 46) + upStepCount (col 46) (col 11)) + (upStepCount (col 5) (col 46) + upStepCount (col 46) (col 32)) + (upStepCount (col 11) (col 46) + upStepCount (col 46) (col 39)) + (upStepCount (col 32) (col 46) + upStepCount (col 46) (col 35)) + (upStepCount (col 39) (col 46) + upStepCount (col 46) (col 5)) := strip4
      _ = (upStepCount (col 5) (col 46) + upStepCount (col 46) (col 5)) + (upStepCount (col 11) (col 46) + upStepCount (col 46) (col 11)) + (upStepCount (col 32) (col 46) + upStepCount (col 46) (col 32)) + (upStepCount (col 39) (col 46) + upStepCount (col 46) (col 39)) + (upStepCount (col 35) (col 46) + upStepCount (col 46) (col 35)) := by ac_rfl
      _ = 5 := cap
  have same3 : col 3 = col 33 := by
    apply Classical.byContradiction
    intro contra
    have h3_33 : col 3 ≠ col 33 := contra
    have h2_49 : col 2 ≠ col 49 := h (2, 49) (by decide +kernel)
    have h2_43 : col 2 ≠ col 43 := h (2, 43) (by decide +kernel)
    have h28_49 : col 28 ≠ col 49 := h (28, 49) (by decide +kernel)
    have h28_43 : col 28 ≠ col 43 := h (28, 43) (by decide +kernel)
    have h43_51 : col 43 ≠ col 51 := h (43, 51) (by decide +kernel)
    have h2_13 : col 2 ≠ col 13 := h (2, 13) (by decide +kernel)
    have h13_51 : col 13 ≠ col 51 := h (13, 51) (by decide +kernel)
    have h20_51 : col 20 ≠ col 51 := h (20, 51) (by decide +kernel)
    have h0_43 : col 0 ≠ col 43 := h (0, 43) (by decide +kernel)
    have h0_20 : col 0 ≠ col 20 := h (0, 20) (by decide +kernel)
    have h20_49 : col 20 ≠ col 49 := h (20, 49) (by decide +kernel)
    have h19_51 : col 19 ≠ col 51 := h (19, 51) (by decide +kernel)
    have h19_49 : col 19 ≠ col 49 := h (19, 49) (by decide +kernel)
    have h8_20 : col 8 ≠ col 20 := h (8, 20) (by decide +kernel)
    have h2_8 : col 2 ≠ col 8 := h (2, 8) (by decide +kernel)
    have h8_38 : col 8 ≠ col 38 := h (8, 38) (by decide +kernel)
    have h13_38 : col 13 ≠ col 38 := h (13, 38) (by decide +kernel)
    have h28_44 : col 28 ≠ col 44 := h (28, 44) (by decide +kernel)
    have h0_44 : col 0 ≠ col 44 := h (0, 44) (by decide +kernel)
    have h13_40 : col 13 ≠ col 40 := h (13, 40) (by decide +kernel)
    have h19_40 : col 19 ≠ col 40 := h (19, 40) (by decide +kernel)
    have h0_16 : col 0 ≠ col 16 := h (0, 16) (by decide +kernel)
    have h8_16 : col 8 ≠ col 16 := h (8, 16) (by decide +kernel)
    have h6_19 : col 6 ≠ col 19 := h (6, 19) (by decide +kernel)
    have h6_28 : col 6 ≠ col 28 := h (6, 28) (by decide +kernel)
    have h6_10 : col 6 ≠ col 10 := h (6, 10) (by decide +kernel)
    have h10_44 : col 10 ≠ col 44 := h (10, 44) (by decide +kernel)
    have h12_38 : col 12 ≠ col 38 := h (12, 38) (by decide +kernel)
    have h12_40 : col 12 ≠ col 40 := h (12, 40) (by decide +kernel)
    have h44_48 : col 44 ≠ col 48 := h (44, 48) (by decide +kernel)
    have h16_48 : col 16 ≠ col 48 := h (16, 48) (by decide +kernel)
    have h9_40 : col 9 ≠ col 40 := h (9, 40) (by decide +kernel)
    have h6_9 : col 6 ≠ col 9 := h (6, 9) (by decide +kernel)
    have h16_17 : col 16 ≠ col 17 := h (16, 17) (by decide +kernel)
    have h17_38 : col 17 ≠ col 38 := h (17, 38) (by decide +kernel)
    have h17_18 : col 17 ≠ col 18 := h (17, 18) (by decide +kernel)
    have h12_18 : col 12 ≠ col 18 := h (12, 18) (by decide +kernel)
    have h10_37 : col 10 ≠ col 37 := h (10, 37) (by decide +kernel)
    have h37_48 : col 37 ≠ col 48 := h (37, 48) (by decide +kernel)
    have h12_26 : col 12 ≠ col 26 := h (12, 26) (by decide +kernel)
    have h9_26 : col 9 ≠ col 26 := h (9, 26) (by decide +kernel)
    have h33_48 : col 33 ≠ col 48 := h (33, 48) (by decide +kernel)
    have h17_33 : col 17 ≠ col 33 := h (17, 33) (by decide +kernel)
    have h9_50 : col 9 ≠ col 50 := h (9, 50) (by decide +kernel)
    have h10_50 : col 10 ≠ col 50 := h (10, 50) (by decide +kernel)
    have h3_50 : col 3 ≠ col 50 := h (3, 50) (by decide +kernel)
    have h3_37 : col 3 ≠ col 37 := h (3, 37) (by decide +kernel)
    have h3_18 : col 3 ≠ col 18 := h (3, 18) (by decide +kernel)
    have h3_26 : col 3 ≠ col 26 := h (3, 26) (by decide +kernel)
    have strip0 := combineRise (combineRise (combineRise (combineRise (squareRise h2_49.symm h2_43 h28_49.symm h28_43) (squareRise h2_43 h43_51 h2_13 h13_51)) (squareRise h43_51 h20_51.symm h0_43.symm h0_20)) (squareRise h20_51.symm h20_49 h19_51.symm h19_49)) (squareRise h20_49 h2_49.symm h8_20.symm h2_8.symm)
    have strip1 := combineRise (combineRise (combineRise (combineRise (squareRise h2_8.symm h2_13 h8_38 h13_38.symm) (squareRise h28_43 h0_43.symm h28_44 h0_44.symm)) (squareRise h13_51 h19_51.symm h13_40 h19_40.symm)) (squareRise h0_20 h8_20.symm h0_16 h8_16.symm)) (squareRise h19_49 h28_49.symm h6_19.symm h6_28)
    have strip2 := combineRise (combineRise (combineRise (combineRise (squareRise h6_28 h28_44 h6_10 h10_44) (squareRise h13_38.symm h13_40 h12_38.symm h12_40)) (squareRise h0_44.symm h0_16 h44_48 h16_48.symm)) (squareRise h19_40.symm h6_19.symm h9_40.symm h6_9.symm)) (squareRise h8_16.symm h8_38 h16_17 h17_38)
    have strip3 := combineRise (combineRise (combineRise (combineRise (squareRise h17_38 h12_38.symm h17_18 h12_18.symm) (squareRise h10_44 h44_48 h10_37 h37_48)) (squareRise h12_40 h9_40.symm h12_26 h9_26.symm)) (squareRise h16_48.symm h16_17 h33_48.symm h17_33.symm)) (squareRise h6_9.symm h6_10 h9_50 h10_50.symm)
    have strip4 := combineRise (combineRise (combineRise (combineRise (squareRise h10_50.symm h10_37 h3_50.symm h3_37) (squareRise h12_18.symm h12_26 h3_18.symm h3_26)) (squareRise h37_48 h33_48.symm h3_37.symm h3_33)) (squareRise h9_26.symm h9_50 h3_26.symm h3_50)) (squareRise h17_33.symm h17_18 h3_33.symm h3_18)
    have cap := combineRise (combineRise (combineRise (combineRise (reverseRise h3_18.symm) (reverseRise h3_37.symm)) (reverseRise h3_26.symm)) (reverseRise h3_33.symm)) (reverseRise h3_50.symm)
    let m := upStepCount (col 2) (col 43) + upStepCount (col 43) (col 51) + upStepCount (col 51) (col 20) + upStepCount (col 20) (col 49) + upStepCount (col 49) (col 2)
    apply oddRiseCount m
    unfold m
    calc
      _ = (upStepCount (col 49) (col 2) + upStepCount (col 2) (col 43)) + (upStepCount (col 2) (col 43) + upStepCount (col 43) (col 51)) + (upStepCount (col 43) (col 51) + upStepCount (col 51) (col 20)) + (upStepCount (col 51) (col 20) + upStepCount (col 20) (col 49)) + (upStepCount (col 20) (col 49) + upStepCount (col 49) (col 2)) := by ac_rfl
      _ = (upStepCount (col 49) (col 28) + upStepCount (col 28) (col 43)) + (upStepCount (col 2) (col 13) + upStepCount (col 13) (col 51)) + (upStepCount (col 43) (col 0) + upStepCount (col 0) (col 20)) + (upStepCount (col 51) (col 19) + upStepCount (col 19) (col 49)) + (upStepCount (col 20) (col 8) + upStepCount (col 8) (col 2)) := strip0
      _ = (upStepCount (col 8) (col 2) + upStepCount (col 2) (col 13)) + (upStepCount (col 28) (col 43) + upStepCount (col 43) (col 0)) + (upStepCount (col 13) (col 51) + upStepCount (col 51) (col 19)) + (upStepCount (col 0) (col 20) + upStepCount (col 20) (col 8)) + (upStepCount (col 19) (col 49) + upStepCount (col 49) (col 28)) := by ac_rfl
      _ = (upStepCount (col 8) (col 38) + upStepCount (col 38) (col 13)) + (upStepCount (col 28) (col 44) + upStepCount (col 44) (col 0)) + (upStepCount (col 13) (col 40) + upStepCount (col 40) (col 19)) + (upStepCount (col 0) (col 16) + upStepCount (col 16) (col 8)) + (upStepCount (col 19) (col 6) + upStepCount (col 6) (col 28)) := strip1
      _ = (upStepCount (col 6) (col 28) + upStepCount (col 28) (col 44)) + (upStepCount (col 38) (col 13) + upStepCount (col 13) (col 40)) + (upStepCount (col 44) (col 0) + upStepCount (col 0) (col 16)) + (upStepCount (col 40) (col 19) + upStepCount (col 19) (col 6)) + (upStepCount (col 16) (col 8) + upStepCount (col 8) (col 38)) := by ac_rfl
      _ = (upStepCount (col 6) (col 10) + upStepCount (col 10) (col 44)) + (upStepCount (col 38) (col 12) + upStepCount (col 12) (col 40)) + (upStepCount (col 44) (col 48) + upStepCount (col 48) (col 16)) + (upStepCount (col 40) (col 9) + upStepCount (col 9) (col 6)) + (upStepCount (col 16) (col 17) + upStepCount (col 17) (col 38)) := strip2
      _ = (upStepCount (col 17) (col 38) + upStepCount (col 38) (col 12)) + (upStepCount (col 10) (col 44) + upStepCount (col 44) (col 48)) + (upStepCount (col 12) (col 40) + upStepCount (col 40) (col 9)) + (upStepCount (col 48) (col 16) + upStepCount (col 16) (col 17)) + (upStepCount (col 9) (col 6) + upStepCount (col 6) (col 10)) := by ac_rfl
      _ = (upStepCount (col 17) (col 18) + upStepCount (col 18) (col 12)) + (upStepCount (col 10) (col 37) + upStepCount (col 37) (col 48)) + (upStepCount (col 12) (col 26) + upStepCount (col 26) (col 9)) + (upStepCount (col 48) (col 33) + upStepCount (col 33) (col 17)) + (upStepCount (col 9) (col 50) + upStepCount (col 50) (col 10)) := strip3
      _ = (upStepCount (col 50) (col 10) + upStepCount (col 10) (col 37)) + (upStepCount (col 18) (col 12) + upStepCount (col 12) (col 26)) + (upStepCount (col 37) (col 48) + upStepCount (col 48) (col 33)) + (upStepCount (col 26) (col 9) + upStepCount (col 9) (col 50)) + (upStepCount (col 33) (col 17) + upStepCount (col 17) (col 18)) := by ac_rfl
      _ = (upStepCount (col 50) (col 3) + upStepCount (col 3) (col 37)) + (upStepCount (col 18) (col 3) + upStepCount (col 3) (col 26)) + (upStepCount (col 37) (col 3) + upStepCount (col 3) (col 33)) + (upStepCount (col 26) (col 3) + upStepCount (col 3) (col 50)) + (upStepCount (col 33) (col 3) + upStepCount (col 3) (col 18)) := strip4
      _ = (upStepCount (col 18) (col 3) + upStepCount (col 3) (col 18)) + (upStepCount (col 37) (col 3) + upStepCount (col 3) (col 37)) + (upStepCount (col 26) (col 3) + upStepCount (col 3) (col 26)) + (upStepCount (col 33) (col 3) + upStepCount (col 3) (col 33)) + (upStepCount (col 50) (col 3) + upStepCount (col 3) (col 50)) := by ac_rfl
      _ = 5 := cap
  have bridge : col 1 ≠ col 3 := h (1, 3) (by decide +kernel)
  exact bridge (same1.trans same3.symm)
