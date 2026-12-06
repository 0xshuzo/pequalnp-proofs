import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Notation

namespace PEqualNP.Outside.L_lib_27940_aux

private def step (a b : Fin 3) : Int := if (a.val+1)%3 = b.val then 1 else -1
private theorem reverseStep : ∀ a b : Fin 3, a ≠ b → step b a = -step a b := by decide +kernel
private theorem squareStep : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → a ≠ d → d ≠ c →
    step a b + step b c = step a d + step d c := by decide +kernel
private theorem oddStep : ∀ a b : Fin 3, step a b % 2 = 1 := by decide +kernel
private def relabel (a b x : Fin 3) : Fin 3 := if x = a then 0 else if x = b then 1 else 2
private theorem separates : ∀ a b : Fin 3, a ≠ b → ∀ x y : Fin 3, x ≠ y → relabel a b x ≠ relabel a b y := by decide +kernel
private theorem hasColor : ∀ v : Fin 3, v ≠ 0 → v ≠ 1 → v ≠ 2 → False := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block1 (col : Nat → Fin 3)
    (e0_10 : col 0 ≠ col 10)
    (e0_17 : col 0 ≠ col 17)
    (e0_49 : col 0 ≠ col 49)
    (e0_65 : col 0 ≠ col 65)
    (e1_42 : col 1 ≠ col 42)
    (e1_46 : col 1 ≠ col 46)
    (e1_74 : col 1 ≠ col 74)
    (e2_20 : col 2 ≠ col 20)
    (e2_27 : col 2 ≠ col 27)
    (e2_51 : col 2 ≠ col 51)
    (e2_73 : col 2 ≠ col 73)
    (e3_17 : col 3 ≠ col 17)
    (e3_56 : col 3 ≠ col 56)
    (e3_59 : col 3 ≠ col 59)
    (e3_75 : col 3 ≠ col 75)
    (e4_8 : col 4 ≠ col 8)
    (e4_20 : col 4 ≠ col 20)
    (e4_55 : col 4 ≠ col 55)
    (e4_78 : col 4 ≠ col 78)
    (e5_30 : col 5 ≠ col 30)
    (e5_37 : col 5 ≠ col 37)
    (e5_46 : col 5 ≠ col 46)
    (e6_8 : col 6 ≠ col 8)
    (e6_12 : col 6 ≠ col 12)
    (e6_43 : col 6 ≠ col 43)
    (e6_55 : col 6 ≠ col 55)
    (e7_9 : col 7 ≠ col 9)
    (e7_46 : col 7 ≠ col 46)
    (e7_50 : col 7 ≠ col 50)
    (e8_9 : col 8 ≠ col 9)
    (e8_31 : col 8 ≠ col 31)
    (e9_12 : col 9 ≠ col 12)
    (e9_41 : col 9 ≠ col 41)
    (e10_19 : col 10 ≠ col 19)
    (e10_48 : col 10 ≠ col 48)
    (e10_76 : col 10 ≠ col 76)
    (e11_13 : col 11 ≠ col 13)
    (e11_43 : col 11 ≠ col 43)
    (e11_55 : col 11 ≠ col 55)
    (e11_60 : col 11 ≠ col 60)
    (e12_46 : col 12 ≠ col 46)
    (e13_46 : col 13 ≠ col 46)
    (e13_70 : col 13 ≠ col 70)
    (e14_16 : col 14 ≠ col 16)
    (e14_19 : col 14 ≠ col 19)
    (e14_25 : col 14 ≠ col 25)
    (e14_44 : col 14 ≠ col 44)
    (e15_30 : col 15 ≠ col 30)
    (e15_46 : col 15 ≠ col 46)
    (e15_70 : col 15 ≠ col 70)
    (e16_18 : col 16 ≠ col 18)
    (e16_52 : col 16 ≠ col 52)
    (e16_68 : col 16 ≠ col 68)
    (e17_26 : col 17 ≠ col 26)
    (e17_76 : col 17 ≠ col 76)
    (e18_25 : col 18 ≠ col 25)
    (e18_42 : col 18 ≠ col 42)
    (e18_45 : col 18 ≠ col 45)
    (e19_34 : col 19 ≠ col 34)
    (e19_49 : col 19 ≠ col 49)
    (e20_31 : col 20 ≠ col 31)
    (e20_63 : col 20 ≠ col 63)
    (e21_37 : col 21 ≠ col 37)
    (e21_46 : col 21 ≠ col 46)
    (e21_53 : col 21 ≠ col 53)
    (e22_33 : col 22 ≠ col 33)
    (e22_38 : col 22 ≠ col 38)
    (e22_78 : col 22 ≠ col 78)
    (e22_79 : col 22 ≠ col 79)
    (e23_40 : col 23 ≠ col 40)
    (e23_62 : col 23 ≠ col 62)
    (e23_67 : col 23 ≠ col 67)
    (e23_71 : col 23 ≠ col 71)
    (e24_36 : col 24 ≠ col 36)
    (e24_40 : col 24 ≠ col 40)
    (e24_66 : col 24 ≠ col 66)
    (e24_67 : col 24 ≠ col 67)
    (e25_49 : col 25 ≠ col 49)
    (e25_69 : col 25 ≠ col 69)
    (e26_56 : col 26 ≠ col 56)
    (e26_58 : col 26 ≠ col 58)
    (e26_65 : col 26 ≠ col 65)
    (e27_29 : col 27 ≠ col 29)
    (e27_31 : col 27 ≠ col 31)
    (e27_47 : col 27 ≠ col 47)
    (e29_41 : col 29 ≠ col 41)
    (e29_72 : col 29 ≠ col 72)
    (e29_77 : col 29 ≠ col 77)
    (e30_35 : col 30 ≠ col 35)
    (e30_64 : col 30 ≠ col 64)
    (e31_41 : col 31 ≠ col 41)
    (e32_46 : col 32 ≠ col 46)
    (e32_53 : col 32 ≠ col 53)
    (e32_74 : col 32 ≠ col 74)
    (e33_49 : col 33 ≠ col 49)
    (e33_65 : col 33 ≠ col 65)
    (e33_69 : col 33 ≠ col 69)
    (e34_39 : col 34 ≠ col 39)
    (e34_44 : col 34 ≠ col 44)
    (e34_48 : col 34 ≠ col 48)
    (e35_37 : col 35 ≠ col 37)
    (e35_56 : col 35 ≠ col 56)
    (e35_59 : col 35 ≠ col 59)
    (e36_51 : col 36 ≠ col 51)
    (e36_59 : col 36 ≠ col 59)
    (e36_75 : col 36 ≠ col 75)
    (e37_66 : col 37 ≠ col 66)
    (e38_62 : col 38 ≠ col 62)
    (e38_63 : col 38 ≠ col 63)
    (e38_69 : col 38 ≠ col 69)
    (e39_57 : col 39 ≠ col 57)
    (e39_61 : col 39 ≠ col 61)
    (e39_77 : col 39 ≠ col 77)
    (e40_53 : col 40 ≠ col 53)
    (e40_74 : col 40 ≠ col 74)
    (e41_50 : col 41 ≠ col 50)
    (e42_52 : col 42 ≠ col 52)
    (e42_71 : col 42 ≠ col 71)
    (e43_46 : col 43 ≠ col 46)
    (e44_61 : col 44 ≠ col 61)
    (e44_68 : col 44 ≠ col 68)
    (e45_62 : col 45 ≠ col 62)
    (e45_69 : col 45 ≠ col 69)
    (e45_71 : col 45 ≠ col 71)
    (e46_52 : col 46 ≠ col 52)
    (e46_57 : col 46 ≠ col 57)
    (e46_61 : col 46 ≠ col 61)
    (e46_68 : col 46 ≠ col 68)
    (e47_51 : col 47 ≠ col 51)
    (e47_72 : col 47 ≠ col 72)
    (e47_75 : col 47 ≠ col 75)
    (e48_72 : col 48 ≠ col 72)
    (e48_77 : col 48 ≠ col 77)
    (e50_57 : col 50 ≠ col 57)
    (e50_77 : col 50 ≠ col 77)
    (e51_67 : col 51 ≠ col 67)
    (e53_66 : col 53 ≠ col 66)
    (e54_55 : col 54 ≠ col 55)
    (e54_60 : col 54 ≠ col 60)
    (e54_78 : col 54 ≠ col 78)
    (e54_79 : col 54 ≠ col 79)
    (e56_64 : col 56 ≠ col 64)
    (e58_60 : col 58 ≠ col 60)
    (e58_64 : col 58 ≠ col 64)
    (e58_79 : col 58 ≠ col 79)
    (e59_66 : col 59 ≠ col 66)
    (e60_70 : col 60 ≠ col 70)
    (e62_73 : col 62 ≠ col 73)
    (e63_73 : col 63 ≠ col 73)
    (e63_78 : col 63 ≠ col 78)
    (e64_70 : col 64 ≠ col 70)
    (e65_79 : col 65 ≠ col 79)
    (e67_73 : col 67 ≠ col 73)
    (e71_74 : col 71 ≠ col 74)
    (e72_76 : col 72 ≠ col 76)
    (e75_76 : col 75 ≠ col 76)
    : False := by
  have s1_0 : (-step (col 0) (col 65)) + step (col 0) (col 17) = (-step (col 26) (col 65)) + (-step (col 17) (col 26)) := by
    simpa only [reverseStep _ _ e0_65, reverseStep _ _ e26_65, reverseStep _ _ e17_26] using squareStep _ _ _ _ e0_65.symm e0_17 e26_65.symm e17_26.symm
  have s1_2 : step (col 17) (col 76) + (-step (col 75) (col 76)) = (-step (col 3) (col 17)) + step (col 3) (col 75) := by
    simpa only [reverseStep _ _ e75_76, reverseStep _ _ e3_17] using squareStep _ _ _ _ e17_76 e75_76.symm e3_17.symm e3_75
  have s1_4 : (-step (col 47) (col 75)) + step (col 47) (col 51) = (-step (col 36) (col 75)) + step (col 36) (col 51) := by
    simpa only [reverseStep _ _ e47_75, reverseStep _ _ e36_75] using squareStep _ _ _ _ e47_75.symm e47_51 e36_75.symm e36_51
  have s1_6 : (-step (col 2) (col 51)) + step (col 2) (col 73) = step (col 51) (col 67) + step (col 67) (col 73) := by
    simpa only [reverseStep _ _ e2_51] using squareStep _ _ _ _ e2_51.symm e2_73 e51_67 e67_73
  have s1_8 : (-step (col 63) (col 73)) + (-step (col 38) (col 63)) = (-step (col 62) (col 73)) + (-step (col 38) (col 62)) := by
    simpa only [reverseStep _ _ e63_73, reverseStep _ _ e38_63, reverseStep _ _ e62_73, reverseStep _ _ e38_62] using squareStep _ _ _ _ e63_73.symm e38_63.symm e62_73.symm e38_62.symm
  have s1_10 : (-step (col 22) (col 38)) + step (col 22) (col 33) = step (col 38) (col 69) + (-step (col 33) (col 69)) := by
    simpa only [reverseStep _ _ e22_38, reverseStep _ _ e33_69] using squareStep _ _ _ _ e22_38.symm e22_33 e38_69 e33_69.symm
  have s1_12 : step (col 33) (col 65) + (-step (col 0) (col 65)) = step (col 33) (col 49) + (-step (col 0) (col 49)) := by
    simpa only [reverseStep _ _ e0_65, reverseStep _ _ e0_49] using squareStep _ _ _ _ e33_65 e0_65.symm e33_49 e0_49.symm
  have s1_14 : step (col 0) (col 17) + step (col 17) (col 76) = step (col 0) (col 10) + step (col 10) (col 76) := by
    exact squareStep _ _ _ _ e0_17 e17_76 e0_10 e10_76
  have s1_16 : (-step (col 75) (col 76)) + (-step (col 47) (col 75)) = (-step (col 72) (col 76)) + (-step (col 47) (col 72)) := by
    simpa only [reverseStep _ _ e75_76, reverseStep _ _ e47_75, reverseStep _ _ e72_76, reverseStep _ _ e47_72] using squareStep _ _ _ _ e75_76.symm e47_75.symm e72_76.symm e47_72.symm
  have s1_18 : step (col 47) (col 51) + (-step (col 2) (col 51)) = (-step (col 27) (col 47)) + (-step (col 2) (col 27)) := by
    simpa only [reverseStep _ _ e2_51, reverseStep _ _ e27_47, reverseStep _ _ e2_27] using squareStep _ _ _ _ e47_51 e2_51.symm e27_47.symm e2_27.symm
  have s1_20 : step (col 2) (col 73) + (-step (col 63) (col 73)) = step (col 2) (col 20) + step (col 20) (col 63) := by
    simpa only [reverseStep _ _ e63_73] using squareStep _ _ _ _ e2_73 e63_73.symm e2_20 e20_63
  have s1_22 : (-step (col 38) (col 63)) + (-step (col 22) (col 38)) = step (col 63) (col 78) + (-step (col 22) (col 78)) := by
    simpa only [reverseStep _ _ e38_63, reverseStep _ _ e22_38, reverseStep _ _ e22_78] using squareStep _ _ _ _ e38_63.symm e22_38.symm e63_78 e22_78.symm
  have s1_24 : step (col 22) (col 33) + step (col 33) (col 65) = step (col 22) (col 79) + (-step (col 65) (col 79)) := by
    simpa only [reverseStep _ _ e65_79] using squareStep _ _ _ _ e22_33 e33_65 e22_79 e65_79.symm
  have s2_1 : (-step (col 17) (col 26)) + (-step (col 3) (col 17)) = step (col 26) (col 56) + (-step (col 3) (col 56)) := by
    simpa only [reverseStep _ _ e17_26, reverseStep _ _ e3_17, reverseStep _ _ e3_56] using squareStep _ _ _ _ e17_26.symm e3_17.symm e26_56 e3_56.symm
  have s2_3 : step (col 3) (col 75) + (-step (col 36) (col 75)) = step (col 3) (col 59) + (-step (col 36) (col 59)) := by
    simpa only [reverseStep _ _ e36_75, reverseStep _ _ e36_59] using squareStep _ _ _ _ e3_75 e36_75.symm e3_59 e36_59.symm
  have s2_5 : step (col 36) (col 51) + step (col 51) (col 67) = (-step (col 24) (col 36)) + step (col 24) (col 67) := by
    simpa only [reverseStep _ _ e24_36] using squareStep _ _ _ _ e36_51 e51_67 e24_36.symm e24_67
  have s2_7 : step (col 67) (col 73) + (-step (col 62) (col 73)) = (-step (col 23) (col 67)) + step (col 23) (col 62) := by
    simpa only [reverseStep _ _ e62_73, reverseStep _ _ e23_67] using squareStep _ _ _ _ e67_73 e62_73.symm e23_67.symm e23_62
  have s2_9 : (-step (col 38) (col 62)) + step (col 38) (col 69) = (-step (col 45) (col 62)) + step (col 45) (col 69) := by
    simpa only [reverseStep _ _ e38_62, reverseStep _ _ e45_62] using squareStep _ _ _ _ e38_62.symm e38_69 e45_62.symm e45_69
  have s2_11 : (-step (col 33) (col 69)) + step (col 33) (col 49) = (-step (col 25) (col 69)) + step (col 25) (col 49) := by
    simpa only [reverseStep _ _ e33_69, reverseStep _ _ e25_69] using squareStep _ _ _ _ e33_69.symm e33_49 e25_69.symm e25_49
  have s2_13 : (-step (col 0) (col 49)) + step (col 0) (col 10) = (-step (col 19) (col 49)) + (-step (col 10) (col 19)) := by
    simpa only [reverseStep _ _ e0_49, reverseStep _ _ e19_49, reverseStep _ _ e10_19] using squareStep _ _ _ _ e0_49.symm e0_10 e19_49.symm e10_19.symm
  have s2_15 : step (col 10) (col 76) + (-step (col 72) (col 76)) = step (col 10) (col 48) + step (col 48) (col 72) := by
    simpa only [reverseStep _ _ e72_76] using squareStep _ _ _ _ e10_76 e72_76.symm e10_48 e48_72
  have s2_17 : (-step (col 47) (col 72)) + (-step (col 27) (col 47)) = (-step (col 29) (col 72)) + (-step (col 27) (col 29)) := by
    simpa only [reverseStep _ _ e47_72, reverseStep _ _ e27_47, reverseStep _ _ e29_72, reverseStep _ _ e27_29] using squareStep _ _ _ _ e47_72.symm e27_47.symm e29_72.symm e27_29.symm
  have s2_19 : (-step (col 2) (col 27)) + step (col 2) (col 20) = step (col 27) (col 31) + (-step (col 20) (col 31)) := by
    simpa only [reverseStep _ _ e2_27, reverseStep _ _ e20_31] using squareStep _ _ _ _ e2_27.symm e2_20 e27_31 e20_31.symm
  have s2_21 : step (col 20) (col 63) + step (col 63) (col 78) = (-step (col 4) (col 20)) + step (col 4) (col 78) := by
    simpa only [reverseStep _ _ e4_20] using squareStep _ _ _ _ e20_63 e63_78 e4_20.symm e4_78
  have s2_23 : (-step (col 22) (col 78)) + step (col 22) (col 79) = (-step (col 54) (col 78)) + step (col 54) (col 79) := by
    simpa only [reverseStep _ _ e22_78, reverseStep _ _ e54_78] using squareStep _ _ _ _ e22_78.symm e22_79 e54_78.symm e54_79
  have s2_25 : (-step (col 65) (col 79)) + (-step (col 26) (col 65)) = (-step (col 58) (col 79)) + (-step (col 26) (col 58)) := by
    simpa only [reverseStep _ _ e65_79, reverseStep _ _ e26_65, reverseStep _ _ e58_79, reverseStep _ _ e26_58] using squareStep _ _ _ _ e65_79.symm e26_65.symm e58_79.symm e26_58.symm
  have s3_0 : (-step (col 26) (col 58)) + step (col 26) (col 56) = step (col 58) (col 64) + (-step (col 56) (col 64)) := by
    simpa only [reverseStep _ _ e26_58, reverseStep _ _ e56_64] using squareStep _ _ _ _ e26_58.symm e26_56 e58_64 e56_64.symm
  have s3_2 : (-step (col 3) (col 56)) + step (col 3) (col 59) = (-step (col 35) (col 56)) + step (col 35) (col 59) := by
    simpa only [reverseStep _ _ e3_56, reverseStep _ _ e35_56] using squareStep _ _ _ _ e3_56.symm e3_59 e35_56.symm e35_59
  have s3_4 : (-step (col 36) (col 59)) + (-step (col 24) (col 36)) = step (col 59) (col 66) + (-step (col 24) (col 66)) := by
    simpa only [reverseStep _ _ e36_59, reverseStep _ _ e24_36, reverseStep _ _ e24_66] using squareStep _ _ _ _ e36_59.symm e24_36.symm e59_66 e24_66.symm
  have s3_6 : step (col 24) (col 67) + (-step (col 23) (col 67)) = step (col 24) (col 40) + (-step (col 23) (col 40)) := by
    simpa only [reverseStep _ _ e23_67, reverseStep _ _ e23_40] using squareStep _ _ _ _ e24_67 e23_67.symm e24_40 e23_40.symm
  have s3_8 : step (col 23) (col 62) + (-step (col 45) (col 62)) = step (col 23) (col 71) + (-step (col 45) (col 71)) := by
    simpa only [reverseStep _ _ e45_62, reverseStep _ _ e45_71] using squareStep _ _ _ _ e23_62 e45_62.symm e23_71 e45_71.symm
  have s3_10 : step (col 45) (col 69) + (-step (col 25) (col 69)) = (-step (col 18) (col 45)) + step (col 18) (col 25) := by
    simpa only [reverseStep _ _ e25_69, reverseStep _ _ e18_45] using squareStep _ _ _ _ e45_69 e25_69.symm e18_45.symm e18_25
  have s3_12 : step (col 25) (col 49) + (-step (col 19) (col 49)) = (-step (col 14) (col 25)) + step (col 14) (col 19) := by
    simpa only [reverseStep _ _ e19_49, reverseStep _ _ e14_25] using squareStep _ _ _ _ e25_49 e19_49.symm e14_25.symm e14_19
  have s3_14 : (-step (col 10) (col 19)) + step (col 10) (col 48) = step (col 19) (col 34) + step (col 34) (col 48) := by
    simpa only [reverseStep _ _ e10_19] using squareStep _ _ _ _ e10_19.symm e10_48 e19_34 e34_48
  have s3_16 : step (col 48) (col 72) + (-step (col 29) (col 72)) = step (col 48) (col 77) + (-step (col 29) (col 77)) := by
    simpa only [reverseStep _ _ e29_72, reverseStep _ _ e29_77] using squareStep _ _ _ _ e48_72 e29_72.symm e48_77 e29_77.symm
  have s3_18 : (-step (col 27) (col 29)) + step (col 27) (col 31) = step (col 29) (col 41) + (-step (col 31) (col 41)) := by
    simpa only [reverseStep _ _ e27_29, reverseStep _ _ e31_41] using squareStep _ _ _ _ e27_29.symm e27_31 e29_41 e31_41.symm
  have s3_20 : (-step (col 20) (col 31)) + (-step (col 4) (col 20)) = (-step (col 8) (col 31)) + (-step (col 4) (col 8)) := by
    simpa only [reverseStep _ _ e20_31, reverseStep _ _ e4_20, reverseStep _ _ e8_31, reverseStep _ _ e4_8] using squareStep _ _ _ _ e20_31.symm e4_20.symm e8_31.symm e4_8.symm
  have s3_22 : step (col 4) (col 78) + (-step (col 54) (col 78)) = step (col 4) (col 55) + (-step (col 54) (col 55)) := by
    simpa only [reverseStep _ _ e54_78, reverseStep _ _ e54_55] using squareStep _ _ _ _ e4_78 e54_78.symm e4_55 e54_55.symm
  have s3_24 : step (col 54) (col 79) + (-step (col 58) (col 79)) = step (col 54) (col 60) + (-step (col 58) (col 60)) := by
    simpa only [reverseStep _ _ e58_79, reverseStep _ _ e58_60] using squareStep _ _ _ _ e54_79 e58_79.symm e54_60 e58_60.symm
  have s4_1 : (-step (col 56) (col 64)) + (-step (col 35) (col 56)) = (-step (col 30) (col 64)) + step (col 30) (col 35) := by
    simpa only [reverseStep _ _ e56_64, reverseStep _ _ e35_56, reverseStep _ _ e30_64] using squareStep _ _ _ _ e56_64.symm e35_56.symm e30_64.symm e30_35
  have s4_3 : step (col 35) (col 59) + step (col 59) (col 66) = step (col 35) (col 37) + step (col 37) (col 66) := by
    exact squareStep _ _ _ _ e35_59 e59_66 e35_37 e37_66
  have s4_5 : (-step (col 24) (col 66)) + step (col 24) (col 40) = (-step (col 53) (col 66)) + (-step (col 40) (col 53)) := by
    simpa only [reverseStep _ _ e24_66, reverseStep _ _ e53_66, reverseStep _ _ e40_53] using squareStep _ _ _ _ e24_66.symm e24_40 e53_66.symm e40_53.symm
  have s4_7 : (-step (col 23) (col 40)) + step (col 23) (col 71) = step (col 40) (col 74) + (-step (col 71) (col 74)) := by
    simpa only [reverseStep _ _ e23_40, reverseStep _ _ e71_74] using squareStep _ _ _ _ e23_40.symm e23_71 e40_74 e71_74.symm
  have s4_9 : (-step (col 45) (col 71)) + (-step (col 18) (col 45)) = (-step (col 42) (col 71)) + (-step (col 18) (col 42)) := by
    simpa only [reverseStep _ _ e45_71, reverseStep _ _ e18_45, reverseStep _ _ e42_71, reverseStep _ _ e18_42] using squareStep _ _ _ _ e45_71.symm e18_45.symm e42_71.symm e18_42.symm
  have s4_11 : step (col 18) (col 25) + (-step (col 14) (col 25)) = (-step (col 16) (col 18)) + (-step (col 14) (col 16)) := by
    simpa only [reverseStep _ _ e14_25, reverseStep _ _ e16_18, reverseStep _ _ e14_16] using squareStep _ _ _ _ e18_25 e14_25.symm e16_18.symm e14_16.symm
  have s4_13 : step (col 14) (col 19) + step (col 19) (col 34) = step (col 14) (col 44) + (-step (col 34) (col 44)) := by
    simpa only [reverseStep _ _ e34_44] using squareStep _ _ _ _ e14_19 e19_34 e14_44 e34_44.symm
  have s4_15 : step (col 34) (col 48) + step (col 48) (col 77) = step (col 34) (col 39) + step (col 39) (col 77) := by
    exact squareStep _ _ _ _ e34_48 e48_77 e34_39 e39_77
  have s4_17 : (-step (col 29) (col 77)) + step (col 29) (col 41) = (-step (col 50) (col 77)) + (-step (col 41) (col 50)) := by
    simpa only [reverseStep _ _ e29_77, reverseStep _ _ e50_77, reverseStep _ _ e41_50] using squareStep _ _ _ _ e29_77.symm e29_41 e50_77.symm e41_50.symm
  have s4_19 : (-step (col 31) (col 41)) + (-step (col 8) (col 31)) = (-step (col 9) (col 41)) + (-step (col 8) (col 9)) := by
    simpa only [reverseStep _ _ e31_41, reverseStep _ _ e8_31, reverseStep _ _ e9_41, reverseStep _ _ e8_9] using squareStep _ _ _ _ e31_41.symm e8_31.symm e9_41.symm e8_9.symm
  have s4_21 : (-step (col 4) (col 8)) + step (col 4) (col 55) = (-step (col 6) (col 8)) + step (col 6) (col 55) := by
    simpa only [reverseStep _ _ e4_8, reverseStep _ _ e6_8] using squareStep _ _ _ _ e4_8.symm e4_55 e6_8.symm e6_55
  have s4_23 : (-step (col 54) (col 55)) + step (col 54) (col 60) = (-step (col 11) (col 55)) + step (col 11) (col 60) := by
    simpa only [reverseStep _ _ e54_55, reverseStep _ _ e11_55] using squareStep _ _ _ _ e54_55.symm e54_60 e11_55.symm e11_60
  have s4_25 : (-step (col 58) (col 60)) + step (col 58) (col 64) = step (col 60) (col 70) + (-step (col 64) (col 70)) := by
    simpa only [reverseStep _ _ e58_60, reverseStep _ _ e64_70] using squareStep _ _ _ _ e58_60.symm e58_64 e60_70 e64_70.symm
  have s5_0 : (-step (col 64) (col 70)) + (-step (col 30) (col 64)) = (-step (col 15) (col 70)) + step (col 15) (col 30) := by
    simpa only [reverseStep _ _ e64_70, reverseStep _ _ e30_64, reverseStep _ _ e15_70] using squareStep _ _ _ _ e64_70.symm e30_64.symm e15_70.symm e15_30
  have s5_2 : step (col 30) (col 35) + step (col 35) (col 37) = (-step (col 5) (col 30)) + step (col 5) (col 37) := by
    simpa only [reverseStep _ _ e5_30] using squareStep _ _ _ _ e30_35 e35_37 e5_30.symm e5_37
  have s5_4 : step (col 37) (col 66) + (-step (col 53) (col 66)) = (-step (col 21) (col 37)) + step (col 21) (col 53) := by
    simpa only [reverseStep _ _ e53_66, reverseStep _ _ e21_37] using squareStep _ _ _ _ e37_66 e53_66.symm e21_37.symm e21_53
  have s5_6 : (-step (col 40) (col 53)) + step (col 40) (col 74) = (-step (col 32) (col 53)) + step (col 32) (col 74) := by
    simpa only [reverseStep _ _ e40_53, reverseStep _ _ e32_53] using squareStep _ _ _ _ e40_53.symm e40_74 e32_53.symm e32_74
  have s5_8 : (-step (col 71) (col 74)) + (-step (col 42) (col 71)) = (-step (col 1) (col 74)) + step (col 1) (col 42) := by
    simpa only [reverseStep _ _ e71_74, reverseStep _ _ e42_71, reverseStep _ _ e1_74] using squareStep _ _ _ _ e71_74.symm e42_71.symm e1_74.symm e1_42
  have s5_10 : (-step (col 18) (col 42)) + (-step (col 16) (col 18)) = step (col 42) (col 52) + (-step (col 16) (col 52)) := by
    simpa only [reverseStep _ _ e18_42, reverseStep _ _ e16_18, reverseStep _ _ e16_52] using squareStep _ _ _ _ e18_42.symm e16_18.symm e42_52 e16_52.symm
  have s5_12 : (-step (col 14) (col 16)) + step (col 14) (col 44) = step (col 16) (col 68) + (-step (col 44) (col 68)) := by
    simpa only [reverseStep _ _ e14_16, reverseStep _ _ e44_68] using squareStep _ _ _ _ e14_16.symm e14_44 e16_68 e44_68.symm
  have s5_14 : (-step (col 34) (col 44)) + step (col 34) (col 39) = step (col 44) (col 61) + (-step (col 39) (col 61)) := by
    simpa only [reverseStep _ _ e34_44, reverseStep _ _ e39_61] using squareStep _ _ _ _ e34_44.symm e34_39 e44_61 e39_61.symm
  have s5_16 : step (col 39) (col 77) + (-step (col 50) (col 77)) = step (col 39) (col 57) + (-step (col 50) (col 57)) := by
    simpa only [reverseStep _ _ e50_77, reverseStep _ _ e50_57] using squareStep _ _ _ _ e39_77 e50_77.symm e39_57 e50_57.symm
  have s5_18 : (-step (col 41) (col 50)) + (-step (col 9) (col 41)) = (-step (col 7) (col 50)) + step (col 7) (col 9) := by
    simpa only [reverseStep _ _ e41_50, reverseStep _ _ e9_41, reverseStep _ _ e7_50] using squareStep _ _ _ _ e41_50.symm e9_41.symm e7_50.symm e7_9
  have s5_20 : (-step (col 8) (col 9)) + (-step (col 6) (col 8)) = step (col 9) (col 12) + (-step (col 6) (col 12)) := by
    simpa only [reverseStep _ _ e8_9, reverseStep _ _ e6_8, reverseStep _ _ e6_12] using squareStep _ _ _ _ e8_9.symm e6_8.symm e9_12 e6_12.symm
  have s5_22 : step (col 6) (col 55) + (-step (col 11) (col 55)) = step (col 6) (col 43) + (-step (col 11) (col 43)) := by
    simpa only [reverseStep _ _ e11_55, reverseStep _ _ e11_43] using squareStep _ _ _ _ e6_55 e11_55.symm e6_43 e11_43.symm
  have s5_24 : step (col 11) (col 60) + step (col 60) (col 70) = step (col 11) (col 13) + step (col 13) (col 70) := by
    exact squareStep _ _ _ _ e11_60 e60_70 e11_13 e13_70
  have s6_1 : step (col 15) (col 30) + (-step (col 5) (col 30)) = step (col 15) (col 46) + (-step (col 5) (col 46)) := by
    simpa only [reverseStep _ _ e5_30, reverseStep _ _ e5_46] using squareStep _ _ _ _ e15_30 e5_30.symm e15_46 e5_46.symm
  have s6_3 : step (col 5) (col 37) + (-step (col 21) (col 37)) = step (col 5) (col 46) + (-step (col 21) (col 46)) := by
    simpa only [reverseStep _ _ e21_37, reverseStep _ _ e21_46] using squareStep _ _ _ _ e5_37 e21_37.symm e5_46 e21_46.symm
  have s6_5 : step (col 21) (col 53) + (-step (col 32) (col 53)) = step (col 21) (col 46) + (-step (col 32) (col 46)) := by
    simpa only [reverseStep _ _ e32_53, reverseStep _ _ e32_46] using squareStep _ _ _ _ e21_53 e32_53.symm e21_46 e32_46.symm
  have s6_7 : step (col 32) (col 74) + (-step (col 1) (col 74)) = step (col 32) (col 46) + (-step (col 1) (col 46)) := by
    simpa only [reverseStep _ _ e1_74, reverseStep _ _ e1_46] using squareStep _ _ _ _ e32_74 e1_74.symm e32_46 e1_46.symm
  have s6_9 : step (col 1) (col 42) + step (col 42) (col 52) = step (col 1) (col 46) + step (col 46) (col 52) := by
    exact squareStep _ _ _ _ e1_42 e42_52 e1_46 e46_52
  have s6_11 : (-step (col 16) (col 52)) + step (col 16) (col 68) = (-step (col 46) (col 52)) + step (col 46) (col 68) := by
    simpa only [reverseStep _ _ e16_52, reverseStep _ _ e46_52] using squareStep _ _ _ _ e16_52.symm e16_68 e46_52.symm e46_68
  have s6_13 : (-step (col 44) (col 68)) + step (col 44) (col 61) = (-step (col 46) (col 68)) + step (col 46) (col 61) := by
    simpa only [reverseStep _ _ e44_68, reverseStep _ _ e46_68] using squareStep _ _ _ _ e44_68.symm e44_61 e46_68.symm e46_61
  have s6_15 : (-step (col 39) (col 61)) + step (col 39) (col 57) = (-step (col 46) (col 61)) + step (col 46) (col 57) := by
    simpa only [reverseStep _ _ e39_61, reverseStep _ _ e46_61] using squareStep _ _ _ _ e39_61.symm e39_57 e46_61.symm e46_57
  have s6_17 : (-step (col 50) (col 57)) + (-step (col 7) (col 50)) = (-step (col 46) (col 57)) + (-step (col 7) (col 46)) := by
    simpa only [reverseStep _ _ e50_57, reverseStep _ _ e7_50, reverseStep _ _ e46_57, reverseStep _ _ e7_46] using squareStep _ _ _ _ e50_57.symm e7_50.symm e46_57.symm e7_46.symm
  have s6_19 : step (col 7) (col 9) + step (col 9) (col 12) = step (col 7) (col 46) + (-step (col 12) (col 46)) := by
    simpa only [reverseStep _ _ e12_46] using squareStep _ _ _ _ e7_9 e9_12 e7_46 e12_46.symm
  have s6_21 : (-step (col 6) (col 12)) + step (col 6) (col 43) = step (col 12) (col 46) + (-step (col 43) (col 46)) := by
    simpa only [reverseStep _ _ e6_12, reverseStep _ _ e43_46] using squareStep _ _ _ _ e6_12.symm e6_43 e12_46 e43_46.symm
  have s6_23 : (-step (col 11) (col 43)) + step (col 11) (col 13) = step (col 43) (col 46) + (-step (col 13) (col 46)) := by
    simpa only [reverseStep _ _ e11_43, reverseStep _ _ e13_46] using squareStep _ _ _ _ e11_43.symm e11_13 e43_46 e13_46.symm
  have s6_25 : step (col 13) (col 70) + (-step (col 15) (col 70)) = step (col 13) (col 46) + (-step (col 15) (col 46)) := by
    simpa only [reverseStep _ _ e15_70, reverseStep _ _ e15_46] using squareStep _ _ _ _ e13_70 e15_70.symm e13_46 e15_46.symm
  have cancel : 2 * (step (col 0) (col 17) + step (col 17) (col 76) + (-step (col 75) (col 76)) + (-step (col 47) (col 75)) + step (col 47) (col 51) + (-step (col 2) (col 51)) + step (col 2) (col 73) + (-step (col 63) (col 73)) + (-step (col 38) (col 63)) + (-step (col 22) (col 38)) + step (col 22) (col 33) + step (col 33) (col 65) + (-step (col 0) (col 65))) = 0 := by
    linear_combination s1_0 + s1_2 + s1_4 + s1_6 + s1_8 + s1_10 + s1_12 + s1_14 + s1_16 + s1_18 + s1_20 + s1_22 + s1_24 + s2_1 + s2_3 + s2_5 + s2_7 + s2_9 + s2_11 + s2_13 + s2_15 + s2_17 + s2_19 + s2_21 + s2_23 + s2_25 + s3_0 + s3_2 + s3_4 + s3_6 + s3_8 + s3_10 + s3_12 + s3_14 + s3_16 + s3_18 + s3_20 + s3_22 + s3_24 + s4_1 + s4_3 + s4_5 + s4_7 + s4_9 + s4_11 + s4_13 + s4_15 + s4_17 + s4_19 + s4_21 + s4_23 + s4_25 + s5_0 + s5_2 + s5_4 + s5_6 + s5_8 + s5_10 + s5_12 + s5_14 + s5_16 + s5_18 + s5_20 + s5_22 + s5_24 + s6_1 + s6_3 + s6_5 + s6_7 + s6_9 + s6_11 + s6_13 + s6_15 + s6_17 + s6_19 + s6_21 + s6_23 + s6_25
  have odd0 := oddStep (col 0) (col 17)
  have odd1 := oddStep (col 17) (col 76)
  have odd2 := oddStep (col 75) (col 76)
  have odd3 := oddStep (col 47) (col 75)
  have odd4 := oddStep (col 47) (col 51)
  have odd5 := oddStep (col 2) (col 51)
  have odd6 := oddStep (col 2) (col 73)
  have odd7 := oddStep (col 63) (col 73)
  have odd8 := oddStep (col 38) (col 63)
  have odd9 := oddStep (col 22) (col 38)
  have odd10 := oddStep (col 22) (col 33)
  have odd11 := oddStep (col 33) (col 65)
  have odd12 := oddStep (col 0) (col 65)
  omega

end PEqualNP.Outside.L_lib_27940_aux

open PEqualNP.Outside.L_lib_27940_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_27940 : (
∀ (E : List (ℕ × ℕ)),
  E = [(0, 10), (0, 17), (0, 49), (0, 65), (1, 42), (1, 46), (1, 74), (2, 20), (2, 27), (2, 51), (2, 73), (3, 17), (3, 56), (3, 59), (3, 75), (4, 8), (4, 20), (4, 55), (4, 78), (5, 30), (5, 37), (5, 46), (6, 8), (6, 12), (6, 43), (6, 55), (7, 9), (7, 46), (7, 50), (8, 9), (8, 31), (9, 12), (9, 41), (10, 19), (10, 48), (10, 76), (11, 13), (11, 43), (11, 55), (11, 60), (12, 46), (13, 46), (13, 70), (14, 16), (14, 19), (14, 25), (14, 44), (15, 30), (15, 46), (15, 70), (16, 18), (16, 52), (16, 68), (17, 26), (17, 76), (18, 25), (18, 42), (18, 45), (19, 34), (19, 49), (20, 28), (20, 31), (20, 63), (21, 37), (21, 46), (21, 53), (22, 33), (22, 38), (22, 78), (22, 79), (23, 40), (23, 62), (23, 67), (23, 71), (24, 36), (24, 40), (24, 66), (24, 67), (25, 49), (25, 69), (26, 56), (26, 58), (26, 65), (27, 28), (27, 29), (27, 31), (27, 47), (28, 41), (29, 41), (29, 72), (29, 77), (30, 35), (30, 64), (31, 41), (32, 46), (32, 53), (32, 74), (33, 49), (33, 65), (33, 69), (34, 39), (34, 44), (34, 48), (35, 37), (35, 56), (35, 59), (36, 51), (36, 59), (36, 75), (37, 66), (38, 62), (38, 63), (38, 69), (39, 57), (39, 61), (39, 77), (40, 53), (40, 74), (41, 50), (42, 52), (42, 71), (43, 46), (44, 61), (44, 68), (45, 62), (45, 69), (45, 71), (46, 52), (46, 57), (46, 61), (46, 68), (47, 51), (47, 72), (47, 75), (48, 72), (48, 77), (50, 57), (50, 77), (51, 67), (53, 66), (54, 55), (54, 60), (54, 78), (54, 79), (56, 64), (58, 60), (58, 64), (58, 79), (59, 66), (60, 70), (62, 73), (63, 73), (63, 78), (64, 70), (65, 79), (67, 73), (71, 74), (72, 76), (75, 76)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
) := by
  rintro E rfl ⟨col, proper⟩
  apply block1 col
  · exact proper (0, 10) (by decide +kernel)
  · exact proper (0, 17) (by decide +kernel)
  · exact proper (0, 49) (by decide +kernel)
  · exact proper (0, 65) (by decide +kernel)
  · exact proper (1, 42) (by decide +kernel)
  · exact proper (1, 46) (by decide +kernel)
  · exact proper (1, 74) (by decide +kernel)
  · exact proper (2, 20) (by decide +kernel)
  · exact proper (2, 27) (by decide +kernel)
  · exact proper (2, 51) (by decide +kernel)
  · exact proper (2, 73) (by decide +kernel)
  · exact proper (3, 17) (by decide +kernel)
  · exact proper (3, 56) (by decide +kernel)
  · exact proper (3, 59) (by decide +kernel)
  · exact proper (3, 75) (by decide +kernel)
  · exact proper (4, 8) (by decide +kernel)
  · exact proper (4, 20) (by decide +kernel)
  · exact proper (4, 55) (by decide +kernel)
  · exact proper (4, 78) (by decide +kernel)
  · exact proper (5, 30) (by decide +kernel)
  · exact proper (5, 37) (by decide +kernel)
  · exact proper (5, 46) (by decide +kernel)
  · exact proper (6, 8) (by decide +kernel)
  · exact proper (6, 12) (by decide +kernel)
  · exact proper (6, 43) (by decide +kernel)
  · exact proper (6, 55) (by decide +kernel)
  · exact proper (7, 9) (by decide +kernel)
  · exact proper (7, 46) (by decide +kernel)
  · exact proper (7, 50) (by decide +kernel)
  · exact proper (8, 9) (by decide +kernel)
  · exact proper (8, 31) (by decide +kernel)
  · exact proper (9, 12) (by decide +kernel)
  · exact proper (9, 41) (by decide +kernel)
  · exact proper (10, 19) (by decide +kernel)
  · exact proper (10, 48) (by decide +kernel)
  · exact proper (10, 76) (by decide +kernel)
  · exact proper (11, 13) (by decide +kernel)
  · exact proper (11, 43) (by decide +kernel)
  · exact proper (11, 55) (by decide +kernel)
  · exact proper (11, 60) (by decide +kernel)
  · exact proper (12, 46) (by decide +kernel)
  · exact proper (13, 46) (by decide +kernel)
  · exact proper (13, 70) (by decide +kernel)
  · exact proper (14, 16) (by decide +kernel)
  · exact proper (14, 19) (by decide +kernel)
  · exact proper (14, 25) (by decide +kernel)
  · exact proper (14, 44) (by decide +kernel)
  · exact proper (15, 30) (by decide +kernel)
  · exact proper (15, 46) (by decide +kernel)
  · exact proper (15, 70) (by decide +kernel)
  · exact proper (16, 18) (by decide +kernel)
  · exact proper (16, 52) (by decide +kernel)
  · exact proper (16, 68) (by decide +kernel)
  · exact proper (17, 26) (by decide +kernel)
  · exact proper (17, 76) (by decide +kernel)
  · exact proper (18, 25) (by decide +kernel)
  · exact proper (18, 42) (by decide +kernel)
  · exact proper (18, 45) (by decide +kernel)
  · exact proper (19, 34) (by decide +kernel)
  · exact proper (19, 49) (by decide +kernel)
  · exact proper (20, 31) (by decide +kernel)
  · exact proper (20, 63) (by decide +kernel)
  · exact proper (21, 37) (by decide +kernel)
  · exact proper (21, 46) (by decide +kernel)
  · exact proper (21, 53) (by decide +kernel)
  · exact proper (22, 33) (by decide +kernel)
  · exact proper (22, 38) (by decide +kernel)
  · exact proper (22, 78) (by decide +kernel)
  · exact proper (22, 79) (by decide +kernel)
  · exact proper (23, 40) (by decide +kernel)
  · exact proper (23, 62) (by decide +kernel)
  · exact proper (23, 67) (by decide +kernel)
  · exact proper (23, 71) (by decide +kernel)
  · exact proper (24, 36) (by decide +kernel)
  · exact proper (24, 40) (by decide +kernel)
  · exact proper (24, 66) (by decide +kernel)
  · exact proper (24, 67) (by decide +kernel)
  · exact proper (25, 49) (by decide +kernel)
  · exact proper (25, 69) (by decide +kernel)
  · exact proper (26, 56) (by decide +kernel)
  · exact proper (26, 58) (by decide +kernel)
  · exact proper (26, 65) (by decide +kernel)
  · exact proper (27, 29) (by decide +kernel)
  · exact proper (27, 31) (by decide +kernel)
  · exact proper (27, 47) (by decide +kernel)
  · exact proper (29, 41) (by decide +kernel)
  · exact proper (29, 72) (by decide +kernel)
  · exact proper (29, 77) (by decide +kernel)
  · exact proper (30, 35) (by decide +kernel)
  · exact proper (30, 64) (by decide +kernel)
  · exact proper (31, 41) (by decide +kernel)
  · exact proper (32, 46) (by decide +kernel)
  · exact proper (32, 53) (by decide +kernel)
  · exact proper (32, 74) (by decide +kernel)
  · exact proper (33, 49) (by decide +kernel)
  · exact proper (33, 65) (by decide +kernel)
  · exact proper (33, 69) (by decide +kernel)
  · exact proper (34, 39) (by decide +kernel)
  · exact proper (34, 44) (by decide +kernel)
  · exact proper (34, 48) (by decide +kernel)
  · exact proper (35, 37) (by decide +kernel)
  · exact proper (35, 56) (by decide +kernel)
  · exact proper (35, 59) (by decide +kernel)
  · exact proper (36, 51) (by decide +kernel)
  · exact proper (36, 59) (by decide +kernel)
  · exact proper (36, 75) (by decide +kernel)
  · exact proper (37, 66) (by decide +kernel)
  · exact proper (38, 62) (by decide +kernel)
  · exact proper (38, 63) (by decide +kernel)
  · exact proper (38, 69) (by decide +kernel)
  · exact proper (39, 57) (by decide +kernel)
  · exact proper (39, 61) (by decide +kernel)
  · exact proper (39, 77) (by decide +kernel)
  · exact proper (40, 53) (by decide +kernel)
  · exact proper (40, 74) (by decide +kernel)
  · exact proper (41, 50) (by decide +kernel)
  · exact proper (42, 52) (by decide +kernel)
  · exact proper (42, 71) (by decide +kernel)
  · exact proper (43, 46) (by decide +kernel)
  · exact proper (44, 61) (by decide +kernel)
  · exact proper (44, 68) (by decide +kernel)
  · exact proper (45, 62) (by decide +kernel)
  · exact proper (45, 69) (by decide +kernel)
  · exact proper (45, 71) (by decide +kernel)
  · exact proper (46, 52) (by decide +kernel)
  · exact proper (46, 57) (by decide +kernel)
  · exact proper (46, 61) (by decide +kernel)
  · exact proper (46, 68) (by decide +kernel)
  · exact proper (47, 51) (by decide +kernel)
  · exact proper (47, 72) (by decide +kernel)
  · exact proper (47, 75) (by decide +kernel)
  · exact proper (48, 72) (by decide +kernel)
  · exact proper (48, 77) (by decide +kernel)
  · exact proper (50, 57) (by decide +kernel)
  · exact proper (50, 77) (by decide +kernel)
  · exact proper (51, 67) (by decide +kernel)
  · exact proper (53, 66) (by decide +kernel)
  · exact proper (54, 55) (by decide +kernel)
  · exact proper (54, 60) (by decide +kernel)
  · exact proper (54, 78) (by decide +kernel)
  · exact proper (54, 79) (by decide +kernel)
  · exact proper (56, 64) (by decide +kernel)
  · exact proper (58, 60) (by decide +kernel)
  · exact proper (58, 64) (by decide +kernel)
  · exact proper (58, 79) (by decide +kernel)
  · exact proper (59, 66) (by decide +kernel)
  · exact proper (60, 70) (by decide +kernel)
  · exact proper (62, 73) (by decide +kernel)
  · exact proper (63, 73) (by decide +kernel)
  · exact proper (63, 78) (by decide +kernel)
  · exact proper (64, 70) (by decide +kernel)
  · exact proper (65, 79) (by decide +kernel)
  · exact proper (67, 73) (by decide +kernel)
  · exact proper (71, 74) (by decide +kernel)
  · exact proper (72, 76) (by decide +kernel)
  · exact proper (75, 76) (by decide +kernel)
