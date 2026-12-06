import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Notation

namespace PEqualNP.Outside.L_lib_27977_aux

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
    (e0_6 : col 0 ≠ col 6)
    (e0_20 : col 0 ≠ col 20)
    (e0_42 : col 0 ≠ col 42)
    (e0_74 : col 0 ≠ col 74)
    (e1_21 : col 1 ≠ col 21)
    (e1_29 : col 1 ≠ col 29)
    (e1_61 : col 1 ≠ col 61)
    (e1_78 : col 1 ≠ col 78)
    (e3_40 : col 3 ≠ col 40)
    (e3_69 : col 3 ≠ col 69)
    (e3_80 : col 3 ≠ col 80)
    (e4_13 : col 4 ≠ col 13)
    (e4_18 : col 4 ≠ col 18)
    (e4_23 : col 4 ≠ col 23)
    (e4_51 : col 4 ≠ col 51)
    (e5_9 : col 5 ≠ col 9)
    (e5_24 : col 5 ≠ col 24)
    (e5_55 : col 5 ≠ col 55)
    (e5_79 : col 5 ≠ col 79)
    (e6_38 : col 6 ≠ col 38)
    (e6_67 : col 6 ≠ col 67)
    (e6_68 : col 6 ≠ col 68)
    (e7_17 : col 7 ≠ col 17)
    (e7_35 : col 7 ≠ col 35)
    (e7_65 : col 7 ≠ col 65)
    (e7_69 : col 7 ≠ col 69)
    (e8_13 : col 8 ≠ col 13)
    (e8_23 : col 8 ≠ col 23)
    (e8_80 : col 8 ≠ col 80)
    (e9_16 : col 9 ≠ col 16)
    (e9_80 : col 9 ≠ col 80)
    (e10_12 : col 10 ≠ col 12)
    (e10_67 : col 10 ≠ col 67)
    (e10_68 : col 10 ≠ col 68)
    (e10_85 : col 10 ≠ col 85)
    (e11_26 : col 11 ≠ col 26)
    (e11_27 : col 11 ≠ col 27)
    (e11_59 : col 11 ≠ col 59)
    (e11_70 : col 11 ≠ col 70)
    (e12_15 : col 12 ≠ col 15)
    (e12_41 : col 12 ≠ col 41)
    (e12_49 : col 12 ≠ col 49)
    (e13_36 : col 13 ≠ col 36)
    (e13_57 : col 13 ≠ col 57)
    (e14_28 : col 14 ≠ col 28)
    (e14_37 : col 14 ≠ col 37)
    (e14_48 : col 14 ≠ col 48)
    (e14_82 : col 14 ≠ col 82)
    (e15_22 : col 15 ≠ col 22)
    (e15_30 : col 15 ≠ col 30)
    (e15_39 : col 15 ≠ col 39)
    (e16_19 : col 16 ≠ col 19)
    (e16_32 : col 16 ≠ col 32)
    (e16_55 : col 16 ≠ col 55)
    (e17_25 : col 17 ≠ col 25)
    (e17_37 : col 17 ≠ col 37)
    (e17_82 : col 17 ≠ col 82)
    (e18_34 : col 18 ≠ col 34)
    (e18_63 : col 18 ≠ col 63)
    (e18_75 : col 18 ≠ col 75)
    (e19_71 : col 19 ≠ col 71)
    (e19_80 : col 19 ≠ col 80)
    (e20_58 : col 20 ≠ col 58)
    (e20_67 : col 20 ≠ col 67)
    (e20_83 : col 20 ≠ col 83)
    (e21_47 : col 21 ≠ col 47)
    (e21_80 : col 21 ≠ col 80)
    (e22_41 : col 22 ≠ col 41)
    (e22_45 : col 22 ≠ col 45)
    (e22_76 : col 22 ≠ col 76)
    (e23_31 : col 23 ≠ col 31)
    (e23_34 : col 23 ≠ col 34)
    (e24_77 : col 24 ≠ col 77)
    (e24_80 : col 24 ≠ col 80)
    (e25_52 : col 25 ≠ col 52)
    (e25_63 : col 25 ≠ col 63)
    (e25_65 : col 25 ≠ col 65)
    (e26_48 : col 26 ≠ col 48)
    (e26_51 : col 26 ≠ col 51)
    (e26_64 : col 26 ≠ col 64)
    (e27_28 : col 27 ≠ col 28)
    (e27_32 : col 27 ≠ col 32)
    (e27_48 : col 27 ≠ col 48)
    (e28_40 : col 28 ≠ col 40)
    (e28_71 : col 28 ≠ col 71)
    (e29_35 : col 29 ≠ col 35)
    (e29_38 : col 29 ≠ col 38)
    (e29_65 : col 29 ≠ col 65)
    (e30_49 : col 30 ≠ col 49)
    (e30_70 : col 30 ≠ col 70)
    (e30_81 : col 30 ≠ col 81)
    (e31_60 : col 31 ≠ col 60)
    (e31_80 : col 31 ≠ col 80)
    (e32_59 : col 32 ≠ col 59)
    (e32_71 : col 32 ≠ col 71)
    (e33_40 : col 33 ≠ col 40)
    (e33_71 : col 33 ≠ col 71)
    (e33_80 : col 33 ≠ col 80)
    (e34_44 : col 34 ≠ col 44)
    (e34_60 : col 34 ≠ col 60)
    (e35_61 : col 35 ≠ col 61)
    (e35_62 : col 35 ≠ col 62)
    (e36_56 : col 36 ≠ col 56)
    (e36_80 : col 36 ≠ col 80)
    (e37_63 : col 37 ≠ col 63)
    (e37_75 : col 37 ≠ col 75)
    (e38_74 : col 38 ≠ col 74)
    (e38_78 : col 38 ≠ col 78)
    (e39_45 : col 39 ≠ col 45)
    (e39_73 : col 39 ≠ col 73)
    (e39_81 : col 39 ≠ col 81)
    (e40_82 : col 40 ≠ col 82)
    (e41_47 : col 41 ≠ col 47)
    (e41_68 : col 41 ≠ col 68)
    (e42_50 : col 42 ≠ col 50)
    (e42_52 : col 42 ≠ col 52)
    (e42_58 : col 42 ≠ col 58)
    (e43_53 : col 43 ≠ col 53)
    (e43_72 : col 43 ≠ col 72)
    (e43_80 : col 43 ≠ col 80)
    (e44_50 : col 44 ≠ col 50)
    (e44_52 : col 44 ≠ col 52)
    (e44_63 : col 44 ≠ col 63)
    (e45_80 : col 45 ≠ col 80)
    (e46_53 : col 46 ≠ col 53)
    (e46_60 : col 46 ≠ col 60)
    (e46_80 : col 46 ≠ col 80)
    (e47_76 : col 47 ≠ col 76)
    (e47_78 : col 47 ≠ col 78)
    (e48_75 : col 48 ≠ col 75)
    (e49_85 : col 49 ≠ col 85)
    (e49_86 : col 49 ≠ col 86)
    (e50_53 : col 50 ≠ col 53)
    (e50_60 : col 50 ≠ col 60)
    (e51_57 : col 51 ≠ col 57)
    (e51_75 : col 51 ≠ col 75)
    (e52_74 : col 52 ≠ col 74)
    (e53_58 : col 53 ≠ col 58)
    (e54_55 : col 54 ≠ col 55)
    (e54_79 : col 54 ≠ col 79)
    (e54_85 : col 54 ≠ col 85)
    (e54_86 : col 54 ≠ col 86)
    (e55_59 : col 55 ≠ col 59)
    (e56_57 : col 56 ≠ col 57)
    (e56_73 : col 56 ≠ col 73)
    (e56_81 : col 56 ≠ col 81)
    (e57_64 : col 57 ≠ col 64)
    (e58_72 : col 58 ≠ col 72)
    (e59_86 : col 59 ≠ col 86)
    (e61_80 : col 61 ≠ col 80)
    (e62_69 : col 62 ≠ col 69)
    (e62_80 : col 62 ≠ col 80)
    (e64_70 : col 64 ≠ col 70)
    (e64_81 : col 64 ≠ col 81)
    (e65_74 : col 65 ≠ col 74)
    (e66_67 : col 66 ≠ col 67)
    (e66_79 : col 66 ≠ col 79)
    (e66_83 : col 66 ≠ col 83)
    (e66_85 : col 66 ≠ col 85)
    (e68_78 : col 68 ≠ col 78)
    (e69_82 : col 69 ≠ col 82)
    (e70_86 : col 70 ≠ col 86)
    (e72_83 : col 72 ≠ col 83)
    (e72_84 : col 72 ≠ col 84)
    (e73_80 : col 73 ≠ col 80)
    (e76_80 : col 76 ≠ col 80)
    (e77_79 : col 77 ≠ col 79)
    (e77_83 : col 77 ≠ col 83)
    (e77_84 : col 77 ≠ col 84)
    (e80_84 : col 80 ≠ col 84)
    : False := by
  have s1_0 : (-step (col 0) (col 74)) + step (col 0) (col 6) = (-step (col 38) (col 74)) + (-step (col 6) (col 38)) := by
    simpa only [reverseStep _ _ e0_74, reverseStep _ _ e38_74, reverseStep _ _ e6_38] using squareStep _ _ _ _ e0_74.symm e0_6 e38_74.symm e6_38.symm
  have s1_2 : step (col 6) (col 67) + (-step (col 10) (col 67)) = step (col 6) (col 68) + (-step (col 10) (col 68)) := by
    simpa only [reverseStep _ _ e10_67, reverseStep _ _ e10_68] using squareStep _ _ _ _ e6_67 e10_67.symm e6_68 e10_68.symm
  have s1_4 : step (col 10) (col 85) + (-step (col 49) (col 85)) = step (col 10) (col 12) + step (col 12) (col 49) := by
    simpa only [reverseStep _ _ e49_85] using squareStep _ _ _ _ e10_85 e49_85.symm e10_12 e12_49
  have s1_6 : step (col 49) (col 86) + (-step (col 70) (col 86)) = (-step (col 30) (col 49)) + step (col 30) (col 70) := by
    simpa only [reverseStep _ _ e70_86, reverseStep _ _ e30_49] using squareStep _ _ _ _ e49_86 e70_86.symm e30_49.symm e30_70
  have s1_8 : (-step (col 11) (col 70)) + step (col 11) (col 26) = (-step (col 64) (col 70)) + (-step (col 26) (col 64)) := by
    simpa only [reverseStep _ _ e11_70, reverseStep _ _ e64_70, reverseStep _ _ e26_64] using squareStep _ _ _ _ e11_70.symm e11_26 e64_70.symm e26_64.symm
  have s1_10 : step (col 26) (col 48) + step (col 48) (col 75) = step (col 26) (col 51) + step (col 51) (col 75) := by
    exact squareStep _ _ _ _ e26_48 e48_75 e26_51 e51_75
  have s1_12 : (-step (col 37) (col 75)) + step (col 37) (col 63) = (-step (col 18) (col 75)) + step (col 18) (col 63) := by
    simpa only [reverseStep _ _ e37_75, reverseStep _ _ e18_75] using squareStep _ _ _ _ e37_75.symm e37_63 e18_75.symm e18_63
  have s1_14 : (-step (col 25) (col 63)) + step (col 25) (col 52) = (-step (col 44) (col 63)) + step (col 44) (col 52) := by
    simpa only [reverseStep _ _ e25_63, reverseStep _ _ e44_63] using squareStep _ _ _ _ e25_63.symm e25_52 e44_63.symm e44_52
  have s1_16 : step (col 52) (col 74) + (-step (col 0) (col 74)) = (-step (col 42) (col 52)) + (-step (col 0) (col 42)) := by
    simpa only [reverseStep _ _ e0_74, reverseStep _ _ e42_52, reverseStep _ _ e0_42] using squareStep _ _ _ _ e52_74 e0_74.symm e42_52.symm e0_42.symm
  have s1_18 : step (col 0) (col 6) + step (col 6) (col 67) = step (col 0) (col 20) + step (col 20) (col 67) := by
    exact squareStep _ _ _ _ e0_6 e6_67 e0_20 e20_67
  have s1_20 : (-step (col 10) (col 67)) + step (col 10) (col 85) = (-step (col 66) (col 67)) + step (col 66) (col 85) := by
    simpa only [reverseStep _ _ e10_67, reverseStep _ _ e66_67] using squareStep _ _ _ _ e10_67.symm e10_85 e66_67.symm e66_85
  have s1_22 : (-step (col 49) (col 85)) + step (col 49) (col 86) = (-step (col 54) (col 85)) + step (col 54) (col 86) := by
    simpa only [reverseStep _ _ e49_85, reverseStep _ _ e54_85] using squareStep _ _ _ _ e49_85.symm e49_86 e54_85.symm e54_86
  have s1_24 : (-step (col 70) (col 86)) + (-step (col 11) (col 70)) = (-step (col 59) (col 86)) + (-step (col 11) (col 59)) := by
    simpa only [reverseStep _ _ e70_86, reverseStep _ _ e11_70, reverseStep _ _ e59_86, reverseStep _ _ e11_59] using squareStep _ _ _ _ e70_86.symm e11_70.symm e59_86.symm e11_59.symm
  have s1_26 : step (col 11) (col 26) + step (col 26) (col 48) = step (col 11) (col 27) + step (col 27) (col 48) := by
    exact squareStep _ _ _ _ e11_26 e26_48 e11_27 e27_48
  have s1_28 : step (col 48) (col 75) + (-step (col 37) (col 75)) = (-step (col 14) (col 48)) + step (col 14) (col 37) := by
    simpa only [reverseStep _ _ e37_75, reverseStep _ _ e14_48] using squareStep _ _ _ _ e48_75 e37_75.symm e14_48.symm e14_37
  have s1_30 : step (col 37) (col 63) + (-step (col 25) (col 63)) = (-step (col 17) (col 37)) + step (col 17) (col 25) := by
    simpa only [reverseStep _ _ e25_63, reverseStep _ _ e17_37] using squareStep _ _ _ _ e37_63 e25_63.symm e17_37.symm e17_25
  have s1_32 : step (col 25) (col 52) + step (col 52) (col 74) = step (col 25) (col 65) + step (col 65) (col 74) := by
    exact squareStep _ _ _ _ e25_52 e52_74 e25_65 e65_74
  have s2_1 : (-step (col 6) (col 38)) + step (col 6) (col 68) = step (col 38) (col 78) + (-step (col 68) (col 78)) := by
    simpa only [reverseStep _ _ e6_38, reverseStep _ _ e68_78] using squareStep _ _ _ _ e6_38.symm e6_68 e38_78 e68_78.symm
  have s2_3 : (-step (col 10) (col 68)) + step (col 10) (col 12) = (-step (col 41) (col 68)) + (-step (col 12) (col 41)) := by
    simpa only [reverseStep _ _ e10_68, reverseStep _ _ e41_68, reverseStep _ _ e12_41] using squareStep _ _ _ _ e10_68.symm e10_12 e41_68.symm e12_41.symm
  have s2_5 : step (col 12) (col 49) + (-step (col 30) (col 49)) = step (col 12) (col 15) + step (col 15) (col 30) := by
    simpa only [reverseStep _ _ e30_49] using squareStep _ _ _ _ e12_49 e30_49.symm e12_15 e15_30
  have s2_7 : step (col 30) (col 70) + (-step (col 64) (col 70)) = step (col 30) (col 81) + (-step (col 64) (col 81)) := by
    simpa only [reverseStep _ _ e64_70, reverseStep _ _ e64_81] using squareStep _ _ _ _ e30_70 e64_70.symm e30_81 e64_81.symm
  have s2_9 : (-step (col 26) (col 64)) + step (col 26) (col 51) = (-step (col 57) (col 64)) + (-step (col 51) (col 57)) := by
    simpa only [reverseStep _ _ e26_64, reverseStep _ _ e57_64, reverseStep _ _ e51_57] using squareStep _ _ _ _ e26_64.symm e26_51 e57_64.symm e51_57.symm
  have s2_11 : step (col 51) (col 75) + (-step (col 18) (col 75)) = (-step (col 4) (col 51)) + step (col 4) (col 18) := by
    simpa only [reverseStep _ _ e18_75, reverseStep _ _ e4_51] using squareStep _ _ _ _ e51_75 e18_75.symm e4_51.symm e4_18
  have s2_13 : step (col 18) (col 63) + (-step (col 44) (col 63)) = step (col 18) (col 34) + step (col 34) (col 44) := by
    simpa only [reverseStep _ _ e44_63] using squareStep _ _ _ _ e18_63 e44_63.symm e18_34 e34_44
  have s2_15 : step (col 44) (col 52) + (-step (col 42) (col 52)) = step (col 44) (col 50) + (-step (col 42) (col 50)) := by
    simpa only [reverseStep _ _ e42_52, reverseStep _ _ e42_50] using squareStep _ _ _ _ e44_52 e42_52.symm e44_50 e42_50.symm
  have s2_17 : (-step (col 0) (col 42)) + step (col 0) (col 20) = step (col 42) (col 58) + (-step (col 20) (col 58)) := by
    simpa only [reverseStep _ _ e0_42, reverseStep _ _ e20_58] using squareStep _ _ _ _ e0_42.symm e0_20 e42_58 e20_58.symm
  have s2_19 : step (col 20) (col 67) + (-step (col 66) (col 67)) = step (col 20) (col 83) + (-step (col 66) (col 83)) := by
    simpa only [reverseStep _ _ e66_67, reverseStep _ _ e66_83] using squareStep _ _ _ _ e20_67 e66_67.symm e20_83 e66_83.symm
  have s2_21 : step (col 66) (col 85) + (-step (col 54) (col 85)) = step (col 66) (col 79) + (-step (col 54) (col 79)) := by
    simpa only [reverseStep _ _ e54_85, reverseStep _ _ e54_79] using squareStep _ _ _ _ e66_85 e54_85.symm e66_79 e54_79.symm
  have s2_23 : step (col 54) (col 86) + (-step (col 59) (col 86)) = step (col 54) (col 55) + step (col 55) (col 59) := by
    simpa only [reverseStep _ _ e59_86] using squareStep _ _ _ _ e54_86 e59_86.symm e54_55 e55_59
  have s2_25 : (-step (col 11) (col 59)) + step (col 11) (col 27) = (-step (col 32) (col 59)) + (-step (col 27) (col 32)) := by
    simpa only [reverseStep _ _ e11_59, reverseStep _ _ e32_59, reverseStep _ _ e27_32] using squareStep _ _ _ _ e11_59.symm e11_27 e32_59.symm e27_32.symm
  have s2_27 : step (col 27) (col 48) + (-step (col 14) (col 48)) = step (col 27) (col 28) + (-step (col 14) (col 28)) := by
    simpa only [reverseStep _ _ e14_48, reverseStep _ _ e14_28] using squareStep _ _ _ _ e27_48 e14_48.symm e27_28 e14_28.symm
  have s2_29 : step (col 14) (col 37) + (-step (col 17) (col 37)) = step (col 14) (col 82) + (-step (col 17) (col 82)) := by
    simpa only [reverseStep _ _ e17_37, reverseStep _ _ e17_82] using squareStep _ _ _ _ e14_37 e17_37.symm e14_82 e17_82.symm
  have s2_31 : step (col 17) (col 25) + step (col 25) (col 65) = (-step (col 7) (col 17)) + step (col 7) (col 65) := by
    simpa only [reverseStep _ _ e7_17] using squareStep _ _ _ _ e17_25 e25_65 e7_17.symm e7_65
  have s2_33 : step (col 65) (col 74) + (-step (col 38) (col 74)) = (-step (col 29) (col 65)) + step (col 29) (col 38) := by
    simpa only [reverseStep _ _ e38_74, reverseStep _ _ e29_65] using squareStep _ _ _ _ e65_74 e38_74.symm e29_65.symm e29_38
  have s3_0 : step (col 29) (col 38) + step (col 38) (col 78) = (-step (col 1) (col 29)) + step (col 1) (col 78) := by
    simpa only [reverseStep _ _ e1_29] using squareStep _ _ _ _ e29_38 e38_78 e1_29.symm e1_78
  have s3_2 : (-step (col 68) (col 78)) + (-step (col 41) (col 68)) = (-step (col 47) (col 78)) + (-step (col 41) (col 47)) := by
    simpa only [reverseStep _ _ e68_78, reverseStep _ _ e41_68, reverseStep _ _ e47_78, reverseStep _ _ e41_47] using squareStep _ _ _ _ e68_78.symm e41_68.symm e47_78.symm e41_47.symm
  have s3_4 : (-step (col 12) (col 41)) + step (col 12) (col 15) = (-step (col 22) (col 41)) + (-step (col 15) (col 22)) := by
    simpa only [reverseStep _ _ e12_41, reverseStep _ _ e22_41, reverseStep _ _ e15_22] using squareStep _ _ _ _ e12_41.symm e12_15 e22_41.symm e15_22.symm
  have s3_6 : step (col 15) (col 30) + step (col 30) (col 81) = step (col 15) (col 39) + step (col 39) (col 81) := by
    exact squareStep _ _ _ _ e15_30 e30_81 e15_39 e39_81
  have s3_8 : (-step (col 64) (col 81)) + (-step (col 57) (col 64)) = (-step (col 56) (col 81)) + step (col 56) (col 57) := by
    simpa only [reverseStep _ _ e64_81, reverseStep _ _ e57_64, reverseStep _ _ e56_81] using squareStep _ _ _ _ e64_81.symm e57_64.symm e56_81.symm e56_57
  have s3_10 : (-step (col 51) (col 57)) + (-step (col 4) (col 51)) = (-step (col 13) (col 57)) + (-step (col 4) (col 13)) := by
    simpa only [reverseStep _ _ e51_57, reverseStep _ _ e4_51, reverseStep _ _ e13_57, reverseStep _ _ e4_13] using squareStep _ _ _ _ e51_57.symm e4_51.symm e13_57.symm e4_13.symm
  have s3_12 : step (col 4) (col 18) + step (col 18) (col 34) = step (col 4) (col 23) + step (col 23) (col 34) := by
    exact squareStep _ _ _ _ e4_18 e18_34 e4_23 e23_34
  have s3_14 : step (col 34) (col 44) + step (col 44) (col 50) = step (col 34) (col 60) + (-step (col 50) (col 60)) := by
    simpa only [reverseStep _ _ e50_60] using squareStep _ _ _ _ e34_44 e44_50 e34_60 e50_60.symm
  have s3_16 : (-step (col 42) (col 50)) + step (col 42) (col 58) = step (col 50) (col 53) + step (col 53) (col 58) := by
    simpa only [reverseStep _ _ e42_50] using squareStep _ _ _ _ e42_50.symm e42_58 e50_53 e53_58
  have s3_18 : (-step (col 20) (col 58)) + step (col 20) (col 83) = step (col 58) (col 72) + step (col 72) (col 83) := by
    simpa only [reverseStep _ _ e20_58] using squareStep _ _ _ _ e20_58.symm e20_83 e58_72 e72_83
  have s3_20 : (-step (col 66) (col 83)) + step (col 66) (col 79) = (-step (col 77) (col 83)) + step (col 77) (col 79) := by
    simpa only [reverseStep _ _ e66_83, reverseStep _ _ e77_83] using squareStep _ _ _ _ e66_83.symm e66_79 e77_83.symm e77_79
  have s3_22 : (-step (col 54) (col 79)) + step (col 54) (col 55) = (-step (col 5) (col 79)) + step (col 5) (col 55) := by
    simpa only [reverseStep _ _ e54_79, reverseStep _ _ e5_79] using squareStep _ _ _ _ e54_79.symm e54_55 e5_79.symm e5_55
  have s3_24 : step (col 55) (col 59) + (-step (col 32) (col 59)) = (-step (col 16) (col 55)) + step (col 16) (col 32) := by
    simpa only [reverseStep _ _ e32_59, reverseStep _ _ e16_55] using squareStep _ _ _ _ e55_59 e32_59.symm e16_55.symm e16_32
  have s3_26 : (-step (col 27) (col 32)) + step (col 27) (col 28) = step (col 32) (col 71) + (-step (col 28) (col 71)) := by
    simpa only [reverseStep _ _ e27_32, reverseStep _ _ e28_71] using squareStep _ _ _ _ e27_32.symm e27_28 e32_71 e28_71.symm
  have s3_28 : (-step (col 14) (col 28)) + step (col 14) (col 82) = step (col 28) (col 40) + step (col 40) (col 82) := by
    simpa only [reverseStep _ _ e14_28] using squareStep _ _ _ _ e14_28.symm e14_82 e28_40 e40_82
  have s3_30 : (-step (col 17) (col 82)) + (-step (col 7) (col 17)) = (-step (col 69) (col 82)) + (-step (col 7) (col 69)) := by
    simpa only [reverseStep _ _ e17_82, reverseStep _ _ e7_17, reverseStep _ _ e69_82, reverseStep _ _ e7_69] using squareStep _ _ _ _ e17_82.symm e7_17.symm e69_82.symm e7_69.symm
  have s3_32 : step (col 7) (col 65) + (-step (col 29) (col 65)) = step (col 7) (col 35) + (-step (col 29) (col 35)) := by
    simpa only [reverseStep _ _ e29_65, reverseStep _ _ e29_35] using squareStep _ _ _ _ e7_65 e29_65.symm e7_35 e29_35.symm
  have s4_1 : step (col 1) (col 78) + (-step (col 47) (col 78)) = step (col 1) (col 21) + step (col 21) (col 47) := by
    simpa only [reverseStep _ _ e47_78] using squareStep _ _ _ _ e1_78 e47_78.symm e1_21 e21_47
  have s4_3 : (-step (col 41) (col 47)) + (-step (col 22) (col 41)) = step (col 47) (col 76) + (-step (col 22) (col 76)) := by
    simpa only [reverseStep _ _ e41_47, reverseStep _ _ e22_41, reverseStep _ _ e22_76] using squareStep _ _ _ _ e41_47.symm e22_41.symm e47_76 e22_76.symm
  have s4_5 : (-step (col 15) (col 22)) + step (col 15) (col 39) = step (col 22) (col 45) + (-step (col 39) (col 45)) := by
    simpa only [reverseStep _ _ e15_22, reverseStep _ _ e39_45] using squareStep _ _ _ _ e15_22.symm e15_39 e22_45 e39_45.symm
  have s4_7 : step (col 39) (col 81) + (-step (col 56) (col 81)) = step (col 39) (col 73) + (-step (col 56) (col 73)) := by
    simpa only [reverseStep _ _ e56_81, reverseStep _ _ e56_73] using squareStep _ _ _ _ e39_81 e56_81.symm e39_73 e56_73.symm
  have s4_9 : step (col 56) (col 57) + (-step (col 13) (col 57)) = (-step (col 36) (col 56)) + (-step (col 13) (col 36)) := by
    simpa only [reverseStep _ _ e13_57, reverseStep _ _ e36_56, reverseStep _ _ e13_36] using squareStep _ _ _ _ e56_57 e13_57.symm e36_56.symm e13_36.symm
  have s4_11 : (-step (col 4) (col 13)) + step (col 4) (col 23) = (-step (col 8) (col 13)) + step (col 8) (col 23) := by
    simpa only [reverseStep _ _ e4_13, reverseStep _ _ e8_13] using squareStep _ _ _ _ e4_13.symm e4_23 e8_13.symm e8_23
  have s4_13 : step (col 23) (col 34) + step (col 34) (col 60) = step (col 23) (col 31) + step (col 31) (col 60) := by
    exact squareStep _ _ _ _ e23_34 e34_60 e23_31 e31_60
  have s4_15 : (-step (col 50) (col 60)) + step (col 50) (col 53) = (-step (col 46) (col 60)) + step (col 46) (col 53) := by
    simpa only [reverseStep _ _ e50_60, reverseStep _ _ e46_60] using squareStep _ _ _ _ e50_60.symm e50_53 e46_60.symm e46_53
  have s4_17 : step (col 53) (col 58) + step (col 58) (col 72) = (-step (col 43) (col 53)) + step (col 43) (col 72) := by
    simpa only [reverseStep _ _ e43_53] using squareStep _ _ _ _ e53_58 e58_72 e43_53.symm e43_72
  have s4_19 : step (col 72) (col 83) + (-step (col 77) (col 83)) = step (col 72) (col 84) + (-step (col 77) (col 84)) := by
    simpa only [reverseStep _ _ e77_83, reverseStep _ _ e77_84] using squareStep _ _ _ _ e72_83 e77_83.symm e72_84 e77_84.symm
  have s4_21 : step (col 77) (col 79) + (-step (col 5) (col 79)) = (-step (col 24) (col 77)) + (-step (col 5) (col 24)) := by
    simpa only [reverseStep _ _ e5_79, reverseStep _ _ e24_77, reverseStep _ _ e5_24] using squareStep _ _ _ _ e77_79 e5_79.symm e24_77.symm e5_24.symm
  have s4_23 : step (col 5) (col 55) + (-step (col 16) (col 55)) = step (col 5) (col 9) + step (col 9) (col 16) := by
    simpa only [reverseStep _ _ e16_55] using squareStep _ _ _ _ e5_55 e16_55.symm e5_9 e9_16
  have s4_25 : step (col 16) (col 32) + step (col 32) (col 71) = step (col 16) (col 19) + step (col 19) (col 71) := by
    exact squareStep _ _ _ _ e16_32 e32_71 e16_19 e19_71
  have s4_27 : (-step (col 28) (col 71)) + step (col 28) (col 40) = (-step (col 33) (col 71)) + step (col 33) (col 40) := by
    simpa only [reverseStep _ _ e28_71, reverseStep _ _ e33_71] using squareStep _ _ _ _ e28_71.symm e28_40 e33_71.symm e33_40
  have s4_29 : step (col 40) (col 82) + (-step (col 69) (col 82)) = (-step (col 3) (col 40)) + step (col 3) (col 69) := by
    simpa only [reverseStep _ _ e69_82, reverseStep _ _ e3_40] using squareStep _ _ _ _ e40_82 e69_82.symm e3_40.symm e3_69
  have s4_31 : (-step (col 7) (col 69)) + step (col 7) (col 35) = (-step (col 62) (col 69)) + (-step (col 35) (col 62)) := by
    simpa only [reverseStep _ _ e7_69, reverseStep _ _ e62_69, reverseStep _ _ e35_62] using squareStep _ _ _ _ e7_69.symm e7_35 e62_69.symm e35_62.symm
  have s4_33 : (-step (col 29) (col 35)) + (-step (col 1) (col 29)) = step (col 35) (col 61) + (-step (col 1) (col 61)) := by
    simpa only [reverseStep _ _ e29_35, reverseStep _ _ e1_29, reverseStep _ _ e1_61] using squareStep _ _ _ _ e29_35.symm e1_29.symm e35_61 e1_61.symm
  have s5_0 : (-step (col 1) (col 61)) + step (col 1) (col 21) = step (col 61) (col 80) + (-step (col 21) (col 80)) := by
    simpa only [reverseStep _ _ e1_61, reverseStep _ _ e21_80] using squareStep _ _ _ _ e1_61.symm e1_21 e61_80 e21_80.symm
  have s5_2 : step (col 21) (col 47) + step (col 47) (col 76) = step (col 21) (col 80) + (-step (col 76) (col 80)) := by
    simpa only [reverseStep _ _ e76_80] using squareStep _ _ _ _ e21_47 e47_76 e21_80 e76_80.symm
  have s5_4 : (-step (col 22) (col 76)) + step (col 22) (col 45) = step (col 76) (col 80) + (-step (col 45) (col 80)) := by
    simpa only [reverseStep _ _ e22_76, reverseStep _ _ e45_80] using squareStep _ _ _ _ e22_76.symm e22_45 e76_80 e45_80.symm
  have s5_6 : (-step (col 39) (col 45)) + step (col 39) (col 73) = step (col 45) (col 80) + (-step (col 73) (col 80)) := by
    simpa only [reverseStep _ _ e39_45, reverseStep _ _ e73_80] using squareStep _ _ _ _ e39_45.symm e39_73 e45_80 e73_80.symm
  have s5_8 : (-step (col 56) (col 73)) + (-step (col 36) (col 56)) = step (col 73) (col 80) + (-step (col 36) (col 80)) := by
    simpa only [reverseStep _ _ e56_73, reverseStep _ _ e36_56, reverseStep _ _ e36_80] using squareStep _ _ _ _ e56_73.symm e36_56.symm e73_80 e36_80.symm
  have s5_10 : (-step (col 13) (col 36)) + (-step (col 8) (col 13)) = step (col 36) (col 80) + (-step (col 8) (col 80)) := by
    simpa only [reverseStep _ _ e13_36, reverseStep _ _ e8_13, reverseStep _ _ e8_80] using squareStep _ _ _ _ e13_36.symm e8_13.symm e36_80 e8_80.symm
  have s5_12 : step (col 8) (col 23) + step (col 23) (col 31) = step (col 8) (col 80) + (-step (col 31) (col 80)) := by
    simpa only [reverseStep _ _ e31_80] using squareStep _ _ _ _ e8_23 e23_31 e8_80 e31_80.symm
  have s5_14 : step (col 31) (col 60) + (-step (col 46) (col 60)) = step (col 31) (col 80) + (-step (col 46) (col 80)) := by
    simpa only [reverseStep _ _ e46_60, reverseStep _ _ e46_80] using squareStep _ _ _ _ e31_60 e46_60.symm e31_80 e46_80.symm
  have s5_16 : step (col 46) (col 53) + (-step (col 43) (col 53)) = step (col 46) (col 80) + (-step (col 43) (col 80)) := by
    simpa only [reverseStep _ _ e43_53, reverseStep _ _ e43_80] using squareStep _ _ _ _ e46_53 e43_53.symm e46_80 e43_80.symm
  have s5_18 : step (col 43) (col 72) + step (col 72) (col 84) = step (col 43) (col 80) + step (col 80) (col 84) := by
    exact squareStep _ _ _ _ e43_72 e72_84 e43_80 e80_84
  have s5_20 : (-step (col 77) (col 84)) + (-step (col 24) (col 77)) = (-step (col 80) (col 84)) + (-step (col 24) (col 80)) := by
    simpa only [reverseStep _ _ e77_84, reverseStep _ _ e24_77, reverseStep _ _ e80_84, reverseStep _ _ e24_80] using squareStep _ _ _ _ e77_84.symm e24_77.symm e80_84.symm e24_80.symm
  have s5_22 : (-step (col 5) (col 24)) + step (col 5) (col 9) = step (col 24) (col 80) + (-step (col 9) (col 80)) := by
    simpa only [reverseStep _ _ e5_24, reverseStep _ _ e9_80] using squareStep _ _ _ _ e5_24.symm e5_9 e24_80 e9_80.symm
  have s5_24 : step (col 9) (col 16) + step (col 16) (col 19) = step (col 9) (col 80) + (-step (col 19) (col 80)) := by
    simpa only [reverseStep _ _ e19_80] using squareStep _ _ _ _ e9_16 e16_19 e9_80 e19_80.symm
  have s5_26 : step (col 19) (col 71) + (-step (col 33) (col 71)) = step (col 19) (col 80) + (-step (col 33) (col 80)) := by
    simpa only [reverseStep _ _ e33_71, reverseStep _ _ e33_80] using squareStep _ _ _ _ e19_71 e33_71.symm e19_80 e33_80.symm
  have s5_28 : step (col 33) (col 40) + (-step (col 3) (col 40)) = step (col 33) (col 80) + (-step (col 3) (col 80)) := by
    simpa only [reverseStep _ _ e3_40, reverseStep _ _ e3_80] using squareStep _ _ _ _ e33_40 e3_40.symm e33_80 e3_80.symm
  have s5_30 : step (col 3) (col 69) + (-step (col 62) (col 69)) = step (col 3) (col 80) + (-step (col 62) (col 80)) := by
    simpa only [reverseStep _ _ e62_69, reverseStep _ _ e62_80] using squareStep _ _ _ _ e3_69 e62_69.symm e3_80 e62_80.symm
  have s5_32 : (-step (col 35) (col 62)) + step (col 35) (col 61) = step (col 62) (col 80) + (-step (col 61) (col 80)) := by
    simpa only [reverseStep _ _ e35_62, reverseStep _ _ e61_80] using squareStep _ _ _ _ e35_62.symm e35_61 e62_80 e61_80.symm
  have cancel : 2 * (step (col 0) (col 6) + step (col 6) (col 67) + (-step (col 10) (col 67)) + step (col 10) (col 85) + (-step (col 49) (col 85)) + step (col 49) (col 86) + (-step (col 70) (col 86)) + (-step (col 11) (col 70)) + step (col 11) (col 26) + step (col 26) (col 48) + step (col 48) (col 75) + (-step (col 37) (col 75)) + step (col 37) (col 63) + (-step (col 25) (col 63)) + step (col 25) (col 52) + step (col 52) (col 74) + (-step (col 0) (col 74))) = 0 := by
    linear_combination s1_0 + s1_2 + s1_4 + s1_6 + s1_8 + s1_10 + s1_12 + s1_14 + s1_16 + s1_18 + s1_20 + s1_22 + s1_24 + s1_26 + s1_28 + s1_30 + s1_32 + s2_1 + s2_3 + s2_5 + s2_7 + s2_9 + s2_11 + s2_13 + s2_15 + s2_17 + s2_19 + s2_21 + s2_23 + s2_25 + s2_27 + s2_29 + s2_31 + s2_33 + s3_0 + s3_2 + s3_4 + s3_6 + s3_8 + s3_10 + s3_12 + s3_14 + s3_16 + s3_18 + s3_20 + s3_22 + s3_24 + s3_26 + s3_28 + s3_30 + s3_32 + s4_1 + s4_3 + s4_5 + s4_7 + s4_9 + s4_11 + s4_13 + s4_15 + s4_17 + s4_19 + s4_21 + s4_23 + s4_25 + s4_27 + s4_29 + s4_31 + s4_33 + s5_0 + s5_2 + s5_4 + s5_6 + s5_8 + s5_10 + s5_12 + s5_14 + s5_16 + s5_18 + s5_20 + s5_22 + s5_24 + s5_26 + s5_28 + s5_30 + s5_32
  have odd0 := oddStep (col 0) (col 6)
  have odd1 := oddStep (col 6) (col 67)
  have odd2 := oddStep (col 10) (col 67)
  have odd3 := oddStep (col 10) (col 85)
  have odd4 := oddStep (col 49) (col 85)
  have odd5 := oddStep (col 49) (col 86)
  have odd6 := oddStep (col 70) (col 86)
  have odd7 := oddStep (col 11) (col 70)
  have odd8 := oddStep (col 11) (col 26)
  have odd9 := oddStep (col 26) (col 48)
  have odd10 := oddStep (col 48) (col 75)
  have odd11 := oddStep (col 37) (col 75)
  have odd12 := oddStep (col 37) (col 63)
  have odd13 := oddStep (col 25) (col 63)
  have odd14 := oddStep (col 25) (col 52)
  have odd15 := oddStep (col 52) (col 74)
  have odd16 := oddStep (col 0) (col 74)
  omega

end PEqualNP.Outside.L_lib_27977_aux

open PEqualNP.Outside.L_lib_27977_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_27977 : (
∀ (E : List (ℕ × ℕ)),
  E = [(0, 6), (0, 20), (0, 42), (0, 74), (1, 21), (1, 29), (1, 61), (1, 78), (2, 10), (2, 66), (2, 74), (3, 40), (3, 69), (3, 80), (4, 13), (4, 18), (4, 23), (4, 51), (5, 9), (5, 24), (5, 55), (5, 79), (6, 38), (6, 67), (6, 68), (7, 17), (7, 35), (7, 65), (7, 69), (8, 13), (8, 23), (8, 80), (9, 16), (9, 80), (10, 12), (10, 67), (10, 68), (10, 85), (11, 26), (11, 27), (11, 59), (11, 70), (12, 15), (12, 41), (12, 49), (13, 36), (13, 57), (14, 28), (14, 37), (14, 48), (14, 82), (15, 22), (15, 30), (15, 39), (16, 19), (16, 32), (16, 55), (17, 25), (17, 37), (17, 82), (18, 34), (18, 63), (18, 75), (19, 71), (19, 80), (20, 58), (20, 67), (20, 83), (21, 47), (21, 80), (22, 41), (22, 45), (22, 76), (23, 31), (23, 34), (24, 77), (24, 80), (25, 52), (25, 63), (25, 65), (26, 48), (26, 51), (26, 64), (27, 28), (27, 32), (27, 48), (28, 40), (28, 71), (29, 35), (29, 38), (29, 65), (30, 49), (30, 70), (30, 81), (31, 60), (31, 80), (32, 59), (32, 71), (33, 40), (33, 71), (33, 80), (34, 44), (34, 60), (35, 61), (35, 62), (36, 56), (36, 80), (37, 63), (37, 75), (38, 74), (38, 78), (39, 45), (39, 73), (39, 81), (40, 82), (41, 47), (41, 68), (42, 50), (42, 52), (42, 58), (43, 53), (43, 72), (43, 80), (44, 50), (44, 52), (44, 63), (45, 80), (46, 53), (46, 60), (46, 80), (47, 76), (47, 78), (48, 75), (49, 85), (49, 86), (50, 53), (50, 60), (51, 57), (51, 75), (52, 74), (53, 58), (54, 55), (54, 79), (54, 85), (54, 86), (55, 59), (56, 57), (56, 73), (56, 81), (57, 64), (58, 72), (59, 86), (61, 80), (62, 69), (62, 80), (64, 70), (64, 81), (65, 74), (66, 67), (66, 79), (66, 83), (66, 85), (68, 78), (69, 82), (70, 86), (72, 83), (72, 84), (73, 80), (76, 80), (77, 79), (77, 83), (77, 84), (80, 84)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
) := by
  rintro E rfl ⟨col, proper⟩
  apply block1 col
  · exact proper (0, 6) (by decide +kernel)
  · exact proper (0, 20) (by decide +kernel)
  · exact proper (0, 42) (by decide +kernel)
  · exact proper (0, 74) (by decide +kernel)
  · exact proper (1, 21) (by decide +kernel)
  · exact proper (1, 29) (by decide +kernel)
  · exact proper (1, 61) (by decide +kernel)
  · exact proper (1, 78) (by decide +kernel)
  · exact proper (3, 40) (by decide +kernel)
  · exact proper (3, 69) (by decide +kernel)
  · exact proper (3, 80) (by decide +kernel)
  · exact proper (4, 13) (by decide +kernel)
  · exact proper (4, 18) (by decide +kernel)
  · exact proper (4, 23) (by decide +kernel)
  · exact proper (4, 51) (by decide +kernel)
  · exact proper (5, 9) (by decide +kernel)
  · exact proper (5, 24) (by decide +kernel)
  · exact proper (5, 55) (by decide +kernel)
  · exact proper (5, 79) (by decide +kernel)
  · exact proper (6, 38) (by decide +kernel)
  · exact proper (6, 67) (by decide +kernel)
  · exact proper (6, 68) (by decide +kernel)
  · exact proper (7, 17) (by decide +kernel)
  · exact proper (7, 35) (by decide +kernel)
  · exact proper (7, 65) (by decide +kernel)
  · exact proper (7, 69) (by decide +kernel)
  · exact proper (8, 13) (by decide +kernel)
  · exact proper (8, 23) (by decide +kernel)
  · exact proper (8, 80) (by decide +kernel)
  · exact proper (9, 16) (by decide +kernel)
  · exact proper (9, 80) (by decide +kernel)
  · exact proper (10, 12) (by decide +kernel)
  · exact proper (10, 67) (by decide +kernel)
  · exact proper (10, 68) (by decide +kernel)
  · exact proper (10, 85) (by decide +kernel)
  · exact proper (11, 26) (by decide +kernel)
  · exact proper (11, 27) (by decide +kernel)
  · exact proper (11, 59) (by decide +kernel)
  · exact proper (11, 70) (by decide +kernel)
  · exact proper (12, 15) (by decide +kernel)
  · exact proper (12, 41) (by decide +kernel)
  · exact proper (12, 49) (by decide +kernel)
  · exact proper (13, 36) (by decide +kernel)
  · exact proper (13, 57) (by decide +kernel)
  · exact proper (14, 28) (by decide +kernel)
  · exact proper (14, 37) (by decide +kernel)
  · exact proper (14, 48) (by decide +kernel)
  · exact proper (14, 82) (by decide +kernel)
  · exact proper (15, 22) (by decide +kernel)
  · exact proper (15, 30) (by decide +kernel)
  · exact proper (15, 39) (by decide +kernel)
  · exact proper (16, 19) (by decide +kernel)
  · exact proper (16, 32) (by decide +kernel)
  · exact proper (16, 55) (by decide +kernel)
  · exact proper (17, 25) (by decide +kernel)
  · exact proper (17, 37) (by decide +kernel)
  · exact proper (17, 82) (by decide +kernel)
  · exact proper (18, 34) (by decide +kernel)
  · exact proper (18, 63) (by decide +kernel)
  · exact proper (18, 75) (by decide +kernel)
  · exact proper (19, 71) (by decide +kernel)
  · exact proper (19, 80) (by decide +kernel)
  · exact proper (20, 58) (by decide +kernel)
  · exact proper (20, 67) (by decide +kernel)
  · exact proper (20, 83) (by decide +kernel)
  · exact proper (21, 47) (by decide +kernel)
  · exact proper (21, 80) (by decide +kernel)
  · exact proper (22, 41) (by decide +kernel)
  · exact proper (22, 45) (by decide +kernel)
  · exact proper (22, 76) (by decide +kernel)
  · exact proper (23, 31) (by decide +kernel)
  · exact proper (23, 34) (by decide +kernel)
  · exact proper (24, 77) (by decide +kernel)
  · exact proper (24, 80) (by decide +kernel)
  · exact proper (25, 52) (by decide +kernel)
  · exact proper (25, 63) (by decide +kernel)
  · exact proper (25, 65) (by decide +kernel)
  · exact proper (26, 48) (by decide +kernel)
  · exact proper (26, 51) (by decide +kernel)
  · exact proper (26, 64) (by decide +kernel)
  · exact proper (27, 28) (by decide +kernel)
  · exact proper (27, 32) (by decide +kernel)
  · exact proper (27, 48) (by decide +kernel)
  · exact proper (28, 40) (by decide +kernel)
  · exact proper (28, 71) (by decide +kernel)
  · exact proper (29, 35) (by decide +kernel)
  · exact proper (29, 38) (by decide +kernel)
  · exact proper (29, 65) (by decide +kernel)
  · exact proper (30, 49) (by decide +kernel)
  · exact proper (30, 70) (by decide +kernel)
  · exact proper (30, 81) (by decide +kernel)
  · exact proper (31, 60) (by decide +kernel)
  · exact proper (31, 80) (by decide +kernel)
  · exact proper (32, 59) (by decide +kernel)
  · exact proper (32, 71) (by decide +kernel)
  · exact proper (33, 40) (by decide +kernel)
  · exact proper (33, 71) (by decide +kernel)
  · exact proper (33, 80) (by decide +kernel)
  · exact proper (34, 44) (by decide +kernel)
  · exact proper (34, 60) (by decide +kernel)
  · exact proper (35, 61) (by decide +kernel)
  · exact proper (35, 62) (by decide +kernel)
  · exact proper (36, 56) (by decide +kernel)
  · exact proper (36, 80) (by decide +kernel)
  · exact proper (37, 63) (by decide +kernel)
  · exact proper (37, 75) (by decide +kernel)
  · exact proper (38, 74) (by decide +kernel)
  · exact proper (38, 78) (by decide +kernel)
  · exact proper (39, 45) (by decide +kernel)
  · exact proper (39, 73) (by decide +kernel)
  · exact proper (39, 81) (by decide +kernel)
  · exact proper (40, 82) (by decide +kernel)
  · exact proper (41, 47) (by decide +kernel)
  · exact proper (41, 68) (by decide +kernel)
  · exact proper (42, 50) (by decide +kernel)
  · exact proper (42, 52) (by decide +kernel)
  · exact proper (42, 58) (by decide +kernel)
  · exact proper (43, 53) (by decide +kernel)
  · exact proper (43, 72) (by decide +kernel)
  · exact proper (43, 80) (by decide +kernel)
  · exact proper (44, 50) (by decide +kernel)
  · exact proper (44, 52) (by decide +kernel)
  · exact proper (44, 63) (by decide +kernel)
  · exact proper (45, 80) (by decide +kernel)
  · exact proper (46, 53) (by decide +kernel)
  · exact proper (46, 60) (by decide +kernel)
  · exact proper (46, 80) (by decide +kernel)
  · exact proper (47, 76) (by decide +kernel)
  · exact proper (47, 78) (by decide +kernel)
  · exact proper (48, 75) (by decide +kernel)
  · exact proper (49, 85) (by decide +kernel)
  · exact proper (49, 86) (by decide +kernel)
  · exact proper (50, 53) (by decide +kernel)
  · exact proper (50, 60) (by decide +kernel)
  · exact proper (51, 57) (by decide +kernel)
  · exact proper (51, 75) (by decide +kernel)
  · exact proper (52, 74) (by decide +kernel)
  · exact proper (53, 58) (by decide +kernel)
  · exact proper (54, 55) (by decide +kernel)
  · exact proper (54, 79) (by decide +kernel)
  · exact proper (54, 85) (by decide +kernel)
  · exact proper (54, 86) (by decide +kernel)
  · exact proper (55, 59) (by decide +kernel)
  · exact proper (56, 57) (by decide +kernel)
  · exact proper (56, 73) (by decide +kernel)
  · exact proper (56, 81) (by decide +kernel)
  · exact proper (57, 64) (by decide +kernel)
  · exact proper (58, 72) (by decide +kernel)
  · exact proper (59, 86) (by decide +kernel)
  · exact proper (61, 80) (by decide +kernel)
  · exact proper (62, 69) (by decide +kernel)
  · exact proper (62, 80) (by decide +kernel)
  · exact proper (64, 70) (by decide +kernel)
  · exact proper (64, 81) (by decide +kernel)
  · exact proper (65, 74) (by decide +kernel)
  · exact proper (66, 67) (by decide +kernel)
  · exact proper (66, 79) (by decide +kernel)
  · exact proper (66, 83) (by decide +kernel)
  · exact proper (66, 85) (by decide +kernel)
  · exact proper (68, 78) (by decide +kernel)
  · exact proper (69, 82) (by decide +kernel)
  · exact proper (70, 86) (by decide +kernel)
  · exact proper (72, 83) (by decide +kernel)
  · exact proper (72, 84) (by decide +kernel)
  · exact proper (73, 80) (by decide +kernel)
  · exact proper (76, 80) (by decide +kernel)
  · exact proper (77, 79) (by decide +kernel)
  · exact proper (77, 83) (by decide +kernel)
  · exact proper (77, 84) (by decide +kernel)
  · exact proper (80, 84) (by decide +kernel)
