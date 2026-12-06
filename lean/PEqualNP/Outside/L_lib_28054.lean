import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Notation

namespace PEqualNP.Outside.L_lib_28054_aux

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
    (e0_80 : col 0 ≠ col 80)
    (e0_94 : col 0 ≠ col 94)
    (e1_19 : col 1 ≠ col 19)
    (e1_44 : col 1 ≠ col 44)
    (e1_48 : col 1 ≠ col 48)
    (e1_88 : col 1 ≠ col 88)
    (e2_64 : col 2 ≠ col 64)
    (e2_66 : col 2 ≠ col 66)
    (e2_74 : col 2 ≠ col 74)
    (e2_85 : col 2 ≠ col 85)
    (e3_47 : col 3 ≠ col 47)
    (e3_50 : col 3 ≠ col 50)
    (e3_63 : col 3 ≠ col 63)
    (e3_75 : col 3 ≠ col 75)
    (e4_51 : col 4 ≠ col 51)
    (e4_61 : col 4 ≠ col 61)
    (e4_64 : col 4 ≠ col 64)
    (e4_78 : col 4 ≠ col 78)
    (e5_12 : col 5 ≠ col 12)
    (e5_13 : col 5 ≠ col 13)
    (e5_56 : col 5 ≠ col 56)
    (e5_65 : col 5 ≠ col 65)
    (e6_11 : col 6 ≠ col 11)
    (e6_20 : col 6 ≠ col 20)
    (e6_53 : col 6 ≠ col 53)
    (e6_73 : col 6 ≠ col 73)
    (e7_8 : col 7 ≠ col 8)
    (e7_80 : col 7 ≠ col 80)
    (e7_92 : col 7 ≠ col 92)
    (e7_97 : col 7 ≠ col 97)
    (e8_24 : col 8 ≠ col 24)
    (e8_25 : col 8 ≠ col 25)
    (e8_55 : col 8 ≠ col 55)
    (e9_17 : col 9 ≠ col 17)
    (e9_23 : col 9 ≠ col 23)
    (e9_28 : col 9 ≠ col 28)
    (e9_30 : col 9 ≠ col 30)
    (e10_22 : col 10 ≠ col 22)
    (e10_54 : col 10 ≠ col 54)
    (e10_75 : col 10 ≠ col 75)
    (e10_93 : col 10 ≠ col 93)
    (e11_39 : col 11 ≠ col 39)
    (e11_52 : col 11 ≠ col 52)
    (e11_92 : col 11 ≠ col 92)
    (e12_47 : col 12 ≠ col 47)
    (e12_90 : col 12 ≠ col 90)
    (e12_96 : col 12 ≠ col 96)
    (e13_35 : col 13 ≠ col 35)
    (e13_96 : col 13 ≠ col 96)
    (e14_19 : col 14 ≠ col 19)
    (e14_44 : col 14 ≠ col 44)
    (e14_49 : col 14 ≠ col 49)
    (e14_60 : col 14 ≠ col 60)
    (e15_27 : col 15 ≠ col 27)
    (e15_38 : col 15 ≠ col 38)
    (e15_45 : col 15 ≠ col 45)
    (e15_82 : col 15 ≠ col 82)
    (e16_24 : col 16 ≠ col 24)
    (e16_68 : col 16 ≠ col 68)
    (e16_79 : col 16 ≠ col 79)
    (e16_87 : col 16 ≠ col 87)
    (e17_54 : col 17 ≠ col 54)
    (e17_77 : col 17 ≠ col 77)
    (e17_93 : col 17 ≠ col 93)
    (e18_22 : col 18 ≠ col 22)
    (e18_47 : col 18 ≠ col 47)
    (e18_75 : col 18 ≠ col 75)
    (e18_96 : col 18 ≠ col 96)
    (e19_80 : col 19 ≠ col 80)
    (e19_97 : col 19 ≠ col 97)
    (e20_52 : col 20 ≠ col 52)
    (e20_59 : col 20 ≠ col 59)
    (e20_86 : col 20 ≠ col 86)
    (e21_35 : col 21 ≠ col 35)
    (e21_49 : col 21 ≠ col 49)
    (e21_58 : col 21 ≠ col 58)
    (e22_69 : col 22 ≠ col 69)
    (e22_84 : col 22 ≠ col 84)
    (e23_35 : col 23 ≠ col 35)
    (e23_88 : col 23 ≠ col 88)
    (e24_41 : col 24 ≠ col 41)
    (e24_76 : col 24 ≠ col 76)
    (e25_39 : col 25 ≠ col 39)
    (e25_76 : col 25 ≠ col 76)
    (e25_92 : col 25 ≠ col 92)
    (e26_29 : col 26 ≠ col 29)
    (e26_38 : col 26 ≠ col 38)
    (e26_45 : col 26 ≠ col 45)
    (e26_70 : col 26 ≠ col 70)
    (e26_76 : col 26 ≠ col 76)
    (e27_62 : col 27 ≠ col 62)
    (e27_68 : col 27 ≠ col 68)
    (e27_91 : col 27 ≠ col 91)
    (e28_48 : col 28 ≠ col 48)
    (e28_77 : col 28 ≠ col 77)
    (e28_88 : col 28 ≠ col 88)
    (e29_32 : col 29 ≠ col 32)
    (e29_66 : col 29 ≠ col 66)
    (e29_85 : col 29 ≠ col 85)
    (e30_35 : col 30 ≠ col 35)
    (e30_54 : col 30 ≠ col 54)
    (e31_35 : col 31 ≠ col 35)
    (e31_44 : col 31 ≠ col 44)
    (e31_88 : col 31 ≠ col 88)
    (e32_35 : col 32 ≠ col 35)
    (e32_45 : col 32 ≠ col 45)
    (e33_62 : col 33 ≠ col 62)
    (e33_77 : col 33 ≠ col 77)
    (e33_91 : col 33 ≠ col 91)
    (e33_93 : col 33 ≠ col 93)
    (e34_49 : col 34 ≠ col 49)
    (e34_58 : col 34 ≠ col 58)
    (e34_60 : col 34 ≠ col 60)
    (e34_89 : col 34 ≠ col 89)
    (e35_36 : col 35 ≠ col 36)
    (e35_42 : col 35 ≠ col 42)
    (e35_46 : col 35 ≠ col 46)
    (e35_56 : col 35 ≠ col 56)
    (e35_67 : col 35 ≠ col 67)
    (e35_69 : col 35 ≠ col 69)
    (e35_74 : col 35 ≠ col 74)
    (e35_79 : col 35 ≠ col 79)
    (e35_81 : col 35 ≠ col 81)
    (e35_84 : col 35 ≠ col 84)
    (e35_85 : col 35 ≠ col 85)
    (e35_87 : col 35 ≠ col 87)
    (e35_95 : col 35 ≠ col 95)
    (e36_39 : col 36 ≠ col 39)
    (e36_52 : col 36 ≠ col 52)
    (e37_53 : col 37 ≠ col 53)
    (e37_60 : col 37 ≠ col 60)
    (e37_73 : col 37 ≠ col 73)
    (e37_89 : col 37 ≠ col 89)
    (e38_63 : col 38 ≠ col 63)
    (e38_91 : col 38 ≠ col 91)
    (e39_46 : col 39 ≠ col 46)
    (e40_61 : col 40 ≠ col 61)
    (e40_64 : col 40 ≠ col 64)
    (e40_74 : col 40 ≠ col 74)
    (e40_81 : col 40 ≠ col 81)
    (e41_55 : col 41 ≠ col 55)
    (e41_62 : col 41 ≠ col 62)
    (e41_68 : col 41 ≠ col 68)
    (e42_45 : col 42 ≠ col 45)
    (e42_82 : col 42 ≠ col 82)
    (e43_54 : col 43 ≠ col 54)
    (e43_77 : col 43 ≠ col 77)
    (e43_89 : col 43 ≠ col 89)
    (e44_67 : col 44 ≠ col 67)
    (e46_76 : col 46 ≠ col 76)
    (e47_83 : col 47 ≠ col 83)
    (e48_72 : col 48 ≠ col 72)
    (e48_97 : col 48 ≠ col 97)
    (e49_67 : col 49 ≠ col 67)
    (e50_57 : col 50 ≠ col 57)
    (e50_70 : col 50 ≠ col 70)
    (e50_83 : col 50 ≠ col 83)
    (e51_57 : col 51 ≠ col 57)
    (e51_71 : col 51 ≠ col 71)
    (e51_83 : col 51 ≠ col 83)
    (e52_95 : col 52 ≠ col 95)
    (e53_59 : col 53 ≠ col 59)
    (e53_78 : col 53 ≠ col 78)
    (e53_80 : col 53 ≠ col 80)
    (e54_69 : col 54 ≠ col 69)
    (e55_72 : col 55 ≠ col 72)
    (e55_97 : col 55 ≠ col 97)
    (e56_86 : col 56 ≠ col 86)
    (e57_64 : col 57 ≠ col 64)
    (e57_66 : col 57 ≠ col 66)
    (e58_61 : col 58 ≠ col 61)
    (e58_81 : col 58 ≠ col 81)
    (e59_65 : col 59 ≠ col 65)
    (e59_71 : col 59 ≠ col 71)
    (e60_80 : col 60 ≠ col 80)
    (e61_89 : col 61 ≠ col 89)
    (e62_72 : col 62 ≠ col 72)
    (e63_70 : col 63 ≠ col 70)
    (e63_94 : col 63 ≠ col 94)
    (e65_86 : col 65 ≠ col 86)
    (e65_90 : col 65 ≠ col 90)
    (e66_70 : col 66 ≠ col 70)
    (e68_82 : col 68 ≠ col 82)
    (e71_78 : col 71 ≠ col 78)
    (e71_90 : col 71 ≠ col 90)
    (e72_77 : col 72 ≠ col 77)
    (e73_80 : col 73 ≠ col 80)
    (e73_92 : col 73 ≠ col 92)
    (e75_94 : col 75 ≠ col 94)
    (e76_87 : col 76 ≠ col 87)
    (e78_89 : col 78 ≠ col 89)
    (e79_82 : col 79 ≠ col 82)
    (e83_90 : col 83 ≠ col 90)
    (e84_96 : col 84 ≠ col 96)
    (e86_95 : col 86 ≠ col 95)
    (e91_94 : col 91 ≠ col 94)
    (e93_94 : col 93 ≠ col 94)
    : False := by
  have s1_0 : (-step (col 3) (col 63)) + step (col 3) (col 50) = step (col 63) (col 70) + (-step (col 50) (col 70)) := by
    simpa only [reverseStep _ _ e3_63, reverseStep _ _ e50_70] using squareStep _ _ _ _ e3_63.symm e3_50 e63_70 e50_70.symm
  have s1_2 : step (col 50) (col 83) + (-step (col 51) (col 83)) = step (col 50) (col 57) + (-step (col 51) (col 57)) := by
    simpa only [reverseStep _ _ e51_83, reverseStep _ _ e51_57] using squareStep _ _ _ _ e50_83 e51_83.symm e50_57 e51_57.symm
  have s1_4 : step (col 51) (col 71) + step (col 71) (col 78) = (-step (col 4) (col 51)) + step (col 4) (col 78) := by
    simpa only [reverseStep _ _ e4_51] using squareStep _ _ _ _ e51_71 e71_78 e4_51.symm e4_78
  have s1_6 : (-step (col 53) (col 78)) + (-step (col 37) (col 53)) = step (col 78) (col 89) + (-step (col 37) (col 89)) := by
    simpa only [reverseStep _ _ e53_78, reverseStep _ _ e37_53, reverseStep _ _ e37_89] using squareStep _ _ _ _ e53_78.symm e37_53.symm e78_89 e37_89.symm
  have s1_8 : step (col 37) (col 73) + step (col 73) (col 80) = step (col 37) (col 60) + step (col 60) (col 80) := by
    exact squareStep _ _ _ _ e37_73 e73_80 e37_60 e60_80
  have s1_10 : (-step (col 7) (col 80)) + step (col 7) (col 97) = (-step (col 19) (col 80)) + step (col 19) (col 97) := by
    simpa only [reverseStep _ _ e7_80, reverseStep _ _ e19_80] using squareStep _ _ _ _ e7_80.symm e7_97 e19_80.symm e19_97
  have s1_12 : (-step (col 55) (col 97)) + step (col 55) (col 72) = (-step (col 48) (col 97)) + step (col 48) (col 72) := by
    simpa only [reverseStep _ _ e55_97, reverseStep _ _ e48_97] using squareStep _ _ _ _ e55_97.symm e55_72 e48_97.symm e48_72
  have s1_14 : (-step (col 62) (col 72)) + (-step (col 33) (col 62)) = step (col 72) (col 77) + (-step (col 33) (col 77)) := by
    simpa only [reverseStep _ _ e62_72, reverseStep _ _ e33_62, reverseStep _ _ e33_77] using squareStep _ _ _ _ e62_72.symm e33_62.symm e72_77 e33_77.symm
  have s1_16 : step (col 33) (col 91) + step (col 91) (col 94) = step (col 33) (col 93) + step (col 93) (col 94) := by
    exact squareStep _ _ _ _ e33_91 e91_94 e33_93 e93_94
  have s1_18 : (-step (col 63) (col 94)) + (-step (col 3) (col 63)) = (-step (col 75) (col 94)) + (-step (col 3) (col 75)) := by
    simpa only [reverseStep _ _ e63_94, reverseStep _ _ e3_63, reverseStep _ _ e75_94, reverseStep _ _ e3_75] using squareStep _ _ _ _ e63_94.symm e3_63.symm e75_94.symm e3_75.symm
  have s1_20 : step (col 3) (col 50) + step (col 50) (col 83) = step (col 3) (col 47) + step (col 47) (col 83) := by
    exact squareStep _ _ _ _ e3_50 e50_83 e3_47 e47_83
  have s1_22 : (-step (col 51) (col 83)) + step (col 51) (col 71) = step (col 83) (col 90) + (-step (col 71) (col 90)) := by
    simpa only [reverseStep _ _ e51_83, reverseStep _ _ e71_90] using squareStep _ _ _ _ e51_83.symm e51_71 e83_90 e71_90.symm
  have s1_24 : step (col 71) (col 78) + (-step (col 53) (col 78)) = (-step (col 59) (col 71)) + (-step (col 53) (col 59)) := by
    simpa only [reverseStep _ _ e53_78, reverseStep _ _ e59_71, reverseStep _ _ e53_59] using squareStep _ _ _ _ e71_78 e53_78.symm e59_71.symm e53_59.symm
  have s1_26 : (-step (col 37) (col 53)) + step (col 37) (col 73) = (-step (col 6) (col 53)) + step (col 6) (col 73) := by
    simpa only [reverseStep _ _ e37_53, reverseStep _ _ e6_53] using squareStep _ _ _ _ e37_53.symm e37_73 e6_53.symm e6_73
  have s1_28 : step (col 73) (col 80) + (-step (col 7) (col 80)) = step (col 73) (col 92) + (-step (col 7) (col 92)) := by
    simpa only [reverseStep _ _ e7_80, reverseStep _ _ e7_92] using squareStep _ _ _ _ e73_80 e7_80.symm e73_92 e7_92.symm
  have s1_30 : step (col 7) (col 97) + (-step (col 55) (col 97)) = step (col 7) (col 8) + step (col 8) (col 55) := by
    simpa only [reverseStep _ _ e55_97] using squareStep _ _ _ _ e7_97 e55_97.symm e7_8 e8_55
  have s1_32 : step (col 55) (col 72) + (-step (col 62) (col 72)) = (-step (col 41) (col 55)) + step (col 41) (col 62) := by
    simpa only [reverseStep _ _ e62_72, reverseStep _ _ e41_55] using squareStep _ _ _ _ e55_72 e62_72.symm e41_55.symm e41_62
  have s1_34 : (-step (col 33) (col 62)) + step (col 33) (col 91) = (-step (col 27) (col 62)) + step (col 27) (col 91) := by
    simpa only [reverseStep _ _ e33_62, reverseStep _ _ e27_62] using squareStep _ _ _ _ e33_62.symm e33_91 e27_62.symm e27_91
  have s1_36 : step (col 91) (col 94) + (-step (col 63) (col 94)) = (-step (col 38) (col 91)) + step (col 38) (col 63) := by
    simpa only [reverseStep _ _ e63_94, reverseStep _ _ e38_91] using squareStep _ _ _ _ e91_94 e63_94.symm e38_91.symm e38_63
  have s2_1 : (-step (col 50) (col 70)) + step (col 50) (col 57) = (-step (col 66) (col 70)) + (-step (col 57) (col 66)) := by
    simpa only [reverseStep _ _ e50_70, reverseStep _ _ e66_70, reverseStep _ _ e57_66] using squareStep _ _ _ _ e50_70.symm e50_57 e66_70.symm e57_66.symm
  have s2_3 : (-step (col 51) (col 57)) + (-step (col 4) (col 51)) = step (col 57) (col 64) + (-step (col 4) (col 64)) := by
    simpa only [reverseStep _ _ e51_57, reverseStep _ _ e4_51, reverseStep _ _ e4_64] using squareStep _ _ _ _ e51_57.symm e4_51.symm e57_64 e4_64.symm
  have s2_5 : step (col 4) (col 78) + step (col 78) (col 89) = step (col 4) (col 61) + step (col 61) (col 89) := by
    exact squareStep _ _ _ _ e4_78 e78_89 e4_61 e61_89
  have s2_7 : (-step (col 37) (col 89)) + step (col 37) (col 60) = (-step (col 34) (col 89)) + step (col 34) (col 60) := by
    simpa only [reverseStep _ _ e37_89, reverseStep _ _ e34_89] using squareStep _ _ _ _ e37_89.symm e37_60 e34_89.symm e34_60
  have s2_9 : step (col 60) (col 80) + (-step (col 19) (col 80)) = (-step (col 14) (col 60)) + step (col 14) (col 19) := by
    simpa only [reverseStep _ _ e19_80, reverseStep _ _ e14_60] using squareStep _ _ _ _ e60_80 e19_80.symm e14_60.symm e14_19
  have s2_11 : step (col 19) (col 97) + (-step (col 48) (col 97)) = (-step (col 1) (col 19)) + step (col 1) (col 48) := by
    simpa only [reverseStep _ _ e48_97, reverseStep _ _ e1_19] using squareStep _ _ _ _ e19_97 e48_97.symm e1_19.symm e1_48
  have s2_13 : step (col 48) (col 72) + step (col 72) (col 77) = (-step (col 28) (col 48)) + step (col 28) (col 77) := by
    simpa only [reverseStep _ _ e28_48] using squareStep _ _ _ _ e48_72 e72_77 e28_48.symm e28_77
  have s2_15 : (-step (col 33) (col 77)) + step (col 33) (col 93) = (-step (col 17) (col 77)) + step (col 17) (col 93) := by
    simpa only [reverseStep _ _ e33_77, reverseStep _ _ e17_77] using squareStep _ _ _ _ e33_77.symm e33_93 e17_77.symm e17_93
  have s2_17 : step (col 93) (col 94) + (-step (col 75) (col 94)) = (-step (col 10) (col 93)) + step (col 10) (col 75) := by
    simpa only [reverseStep _ _ e75_94, reverseStep _ _ e10_93] using squareStep _ _ _ _ e93_94 e75_94.symm e10_93.symm e10_75
  have s2_19 : (-step (col 3) (col 75)) + step (col 3) (col 47) = (-step (col 18) (col 75)) + step (col 18) (col 47) := by
    simpa only [reverseStep _ _ e3_75, reverseStep _ _ e18_75] using squareStep _ _ _ _ e3_75.symm e3_47 e18_75.symm e18_47
  have s2_21 : step (col 47) (col 83) + step (col 83) (col 90) = (-step (col 12) (col 47)) + step (col 12) (col 90) := by
    simpa only [reverseStep _ _ e12_47] using squareStep _ _ _ _ e47_83 e83_90 e12_47.symm e12_90
  have s2_23 : (-step (col 71) (col 90)) + (-step (col 59) (col 71)) = (-step (col 65) (col 90)) + (-step (col 59) (col 65)) := by
    simpa only [reverseStep _ _ e71_90, reverseStep _ _ e59_71, reverseStep _ _ e65_90, reverseStep _ _ e59_65] using squareStep _ _ _ _ e71_90.symm e59_71.symm e65_90.symm e59_65.symm
  have s2_25 : (-step (col 53) (col 59)) + (-step (col 6) (col 53)) = (-step (col 20) (col 59)) + (-step (col 6) (col 20)) := by
    simpa only [reverseStep _ _ e53_59, reverseStep _ _ e6_53, reverseStep _ _ e20_59, reverseStep _ _ e6_20] using squareStep _ _ _ _ e53_59.symm e6_53.symm e20_59.symm e6_20.symm
  have s2_27 : step (col 6) (col 73) + step (col 73) (col 92) = step (col 6) (col 11) + step (col 11) (col 92) := by
    exact squareStep _ _ _ _ e6_73 e73_92 e6_11 e11_92
  have s2_29 : (-step (col 7) (col 92)) + step (col 7) (col 8) = (-step (col 25) (col 92)) + (-step (col 8) (col 25)) := by
    simpa only [reverseStep _ _ e7_92, reverseStep _ _ e25_92, reverseStep _ _ e8_25] using squareStep _ _ _ _ e7_92.symm e7_8 e25_92.symm e8_25.symm
  have s2_31 : step (col 8) (col 55) + (-step (col 41) (col 55)) = step (col 8) (col 24) + step (col 24) (col 41) := by
    simpa only [reverseStep _ _ e41_55] using squareStep _ _ _ _ e8_55 e41_55.symm e8_24 e24_41
  have s2_33 : step (col 41) (col 62) + (-step (col 27) (col 62)) = step (col 41) (col 68) + (-step (col 27) (col 68)) := by
    simpa only [reverseStep _ _ e27_62, reverseStep _ _ e27_68] using squareStep _ _ _ _ e41_62 e27_62.symm e41_68 e27_68.symm
  have s2_35 : step (col 27) (col 91) + (-step (col 38) (col 91)) = (-step (col 15) (col 27)) + step (col 15) (col 38) := by
    simpa only [reverseStep _ _ e38_91, reverseStep _ _ e15_27] using squareStep _ _ _ _ e27_91 e38_91.symm e15_27.symm e15_38
  have s2_37 : step (col 38) (col 63) + step (col 63) (col 70) = (-step (col 26) (col 38)) + step (col 26) (col 70) := by
    simpa only [reverseStep _ _ e26_38] using squareStep _ _ _ _ e38_63 e63_70 e26_38.symm e26_70
  have s3_0 : step (col 26) (col 70) + (-step (col 66) (col 70)) = step (col 26) (col 29) + step (col 29) (col 66) := by
    simpa only [reverseStep _ _ e66_70] using squareStep _ _ _ _ e26_70 e66_70.symm e26_29 e29_66
  have s3_2 : (-step (col 57) (col 66)) + step (col 57) (col 64) = (-step (col 2) (col 66)) + step (col 2) (col 64) := by
    simpa only [reverseStep _ _ e57_66, reverseStep _ _ e2_66] using squareStep _ _ _ _ e57_66.symm e57_64 e2_66.symm e2_64
  have s3_4 : (-step (col 4) (col 64)) + step (col 4) (col 61) = (-step (col 40) (col 64)) + step (col 40) (col 61) := by
    simpa only [reverseStep _ _ e4_64, reverseStep _ _ e40_64] using squareStep _ _ _ _ e4_64.symm e4_61 e40_64.symm e40_61
  have s3_6 : step (col 61) (col 89) + (-step (col 34) (col 89)) = (-step (col 58) (col 61)) + (-step (col 34) (col 58)) := by
    simpa only [reverseStep _ _ e34_89, reverseStep _ _ e58_61, reverseStep _ _ e34_58] using squareStep _ _ _ _ e61_89 e34_89.symm e58_61.symm e34_58.symm
  have s3_8 : step (col 34) (col 60) + (-step (col 14) (col 60)) = step (col 34) (col 49) + (-step (col 14) (col 49)) := by
    simpa only [reverseStep _ _ e14_60, reverseStep _ _ e14_49] using squareStep _ _ _ _ e34_60 e14_60.symm e34_49 e14_49.symm
  have s3_10 : step (col 14) (col 19) + (-step (col 1) (col 19)) = step (col 14) (col 44) + (-step (col 1) (col 44)) := by
    simpa only [reverseStep _ _ e1_19, reverseStep _ _ e1_44] using squareStep _ _ _ _ e14_19 e1_19.symm e14_44 e1_44.symm
  have s3_12 : step (col 1) (col 48) + (-step (col 28) (col 48)) = step (col 1) (col 88) + (-step (col 28) (col 88)) := by
    simpa only [reverseStep _ _ e28_48, reverseStep _ _ e28_88] using squareStep _ _ _ _ e1_48 e28_48.symm e1_88 e28_88.symm
  have s3_14 : step (col 28) (col 77) + (-step (col 17) (col 77)) = (-step (col 9) (col 28)) + step (col 9) (col 17) := by
    simpa only [reverseStep _ _ e17_77, reverseStep _ _ e9_28] using squareStep _ _ _ _ e28_77 e17_77.symm e9_28.symm e9_17
  have s3_16 : step (col 17) (col 93) + (-step (col 10) (col 93)) = step (col 17) (col 54) + (-step (col 10) (col 54)) := by
    simpa only [reverseStep _ _ e10_93, reverseStep _ _ e10_54] using squareStep _ _ _ _ e17_93 e10_93.symm e17_54 e10_54.symm
  have s3_18 : step (col 10) (col 75) + (-step (col 18) (col 75)) = step (col 10) (col 22) + (-step (col 18) (col 22)) := by
    simpa only [reverseStep _ _ e18_75, reverseStep _ _ e18_22] using squareStep _ _ _ _ e10_75 e18_75.symm e10_22 e18_22.symm
  have s3_20 : step (col 18) (col 47) + (-step (col 12) (col 47)) = step (col 18) (col 96) + (-step (col 12) (col 96)) := by
    simpa only [reverseStep _ _ e12_47, reverseStep _ _ e12_96] using squareStep _ _ _ _ e18_47 e12_47.symm e18_96 e12_96.symm
  have s3_22 : step (col 12) (col 90) + (-step (col 65) (col 90)) = (-step (col 5) (col 12)) + step (col 5) (col 65) := by
    simpa only [reverseStep _ _ e65_90, reverseStep _ _ e5_12] using squareStep _ _ _ _ e12_90 e65_90.symm e5_12.symm e5_65
  have s3_24 : (-step (col 59) (col 65)) + (-step (col 20) (col 59)) = step (col 65) (col 86) + (-step (col 20) (col 86)) := by
    simpa only [reverseStep _ _ e59_65, reverseStep _ _ e20_59, reverseStep _ _ e20_86] using squareStep _ _ _ _ e59_65.symm e20_59.symm e65_86 e20_86.symm
  have s3_26 : (-step (col 6) (col 20)) + step (col 6) (col 11) = step (col 20) (col 52) + (-step (col 11) (col 52)) := by
    simpa only [reverseStep _ _ e6_20, reverseStep _ _ e11_52] using squareStep _ _ _ _ e6_20.symm e6_11 e20_52 e11_52.symm
  have s3_28 : step (col 11) (col 92) + (-step (col 25) (col 92)) = step (col 11) (col 39) + (-step (col 25) (col 39)) := by
    simpa only [reverseStep _ _ e25_92, reverseStep _ _ e25_39] using squareStep _ _ _ _ e11_92 e25_92.symm e11_39 e25_39.symm
  have s3_30 : (-step (col 8) (col 25)) + step (col 8) (col 24) = step (col 25) (col 76) + (-step (col 24) (col 76)) := by
    simpa only [reverseStep _ _ e8_25, reverseStep _ _ e24_76] using squareStep _ _ _ _ e8_25.symm e8_24 e25_76 e24_76.symm
  have s3_32 : step (col 24) (col 41) + step (col 41) (col 68) = (-step (col 16) (col 24)) + step (col 16) (col 68) := by
    simpa only [reverseStep _ _ e16_24] using squareStep _ _ _ _ e24_41 e41_68 e16_24.symm e16_68
  have s3_34 : (-step (col 27) (col 68)) + (-step (col 15) (col 27)) = step (col 68) (col 82) + (-step (col 15) (col 82)) := by
    simpa only [reverseStep _ _ e27_68, reverseStep _ _ e15_27, reverseStep _ _ e15_82] using squareStep _ _ _ _ e27_68.symm e15_27.symm e68_82 e15_82.symm
  have s3_36 : step (col 15) (col 38) + (-step (col 26) (col 38)) = step (col 15) (col 45) + (-step (col 26) (col 45)) := by
    simpa only [reverseStep _ _ e26_38, reverseStep _ _ e26_45] using squareStep _ _ _ _ e15_38 e26_38.symm e15_45 e26_45.symm
  have s4_1 : step (col 29) (col 66) + (-step (col 2) (col 66)) = step (col 29) (col 85) + (-step (col 2) (col 85)) := by
    simpa only [reverseStep _ _ e2_66, reverseStep _ _ e2_85] using squareStep _ _ _ _ e29_66 e2_66.symm e29_85 e2_85.symm
  have s4_3 : step (col 2) (col 64) + (-step (col 40) (col 64)) = step (col 2) (col 74) + (-step (col 40) (col 74)) := by
    simpa only [reverseStep _ _ e40_64, reverseStep _ _ e40_74] using squareStep _ _ _ _ e2_64 e40_64.symm e2_74 e40_74.symm
  have s4_5 : step (col 40) (col 61) + (-step (col 58) (col 61)) = step (col 40) (col 81) + (-step (col 58) (col 81)) := by
    simpa only [reverseStep _ _ e58_61, reverseStep _ _ e58_81] using squareStep _ _ _ _ e40_61 e58_61.symm e40_81 e58_81.symm
  have s4_7 : (-step (col 34) (col 58)) + step (col 34) (col 49) = (-step (col 21) (col 58)) + step (col 21) (col 49) := by
    simpa only [reverseStep _ _ e34_58, reverseStep _ _ e21_58] using squareStep _ _ _ _ e34_58.symm e34_49 e21_58.symm e21_49
  have s4_9 : (-step (col 14) (col 49)) + step (col 14) (col 44) = step (col 49) (col 67) + (-step (col 44) (col 67)) := by
    simpa only [reverseStep _ _ e14_49, reverseStep _ _ e44_67] using squareStep _ _ _ _ e14_49.symm e14_44 e49_67 e44_67.symm
  have s4_11 : (-step (col 1) (col 44)) + step (col 1) (col 88) = (-step (col 31) (col 44)) + step (col 31) (col 88) := by
    simpa only [reverseStep _ _ e1_44, reverseStep _ _ e31_44] using squareStep _ _ _ _ e1_44.symm e1_88 e31_44.symm e31_88
  have s4_13 : (-step (col 28) (col 88)) + (-step (col 9) (col 28)) = (-step (col 23) (col 88)) + (-step (col 9) (col 23)) := by
    simpa only [reverseStep _ _ e28_88, reverseStep _ _ e9_28, reverseStep _ _ e23_88, reverseStep _ _ e9_23] using squareStep _ _ _ _ e28_88.symm e9_28.symm e23_88.symm e9_23.symm
  have s4_15 : step (col 9) (col 17) + step (col 17) (col 54) = step (col 9) (col 30) + step (col 30) (col 54) := by
    exact squareStep _ _ _ _ e9_17 e17_54 e9_30 e30_54
  have s4_17 : (-step (col 10) (col 54)) + step (col 10) (col 22) = step (col 54) (col 69) + (-step (col 22) (col 69)) := by
    simpa only [reverseStep _ _ e10_54, reverseStep _ _ e22_69] using squareStep _ _ _ _ e10_54.symm e10_22 e54_69 e22_69.symm
  have s4_19 : (-step (col 18) (col 22)) + step (col 18) (col 96) = step (col 22) (col 84) + step (col 84) (col 96) := by
    simpa only [reverseStep _ _ e18_22] using squareStep _ _ _ _ e18_22.symm e18_96 e22_84 e84_96
  have s4_21 : (-step (col 12) (col 96)) + (-step (col 5) (col 12)) = (-step (col 13) (col 96)) + (-step (col 5) (col 13)) := by
    simpa only [reverseStep _ _ e12_96, reverseStep _ _ e5_12, reverseStep _ _ e13_96, reverseStep _ _ e5_13] using squareStep _ _ _ _ e12_96.symm e5_12.symm e13_96.symm e5_13.symm
  have s4_23 : step (col 5) (col 65) + step (col 65) (col 86) = step (col 5) (col 56) + step (col 56) (col 86) := by
    exact squareStep _ _ _ _ e5_65 e65_86 e5_56 e56_86
  have s4_25 : (-step (col 20) (col 86)) + step (col 20) (col 52) = step (col 86) (col 95) + (-step (col 52) (col 95)) := by
    simpa only [reverseStep _ _ e20_86, reverseStep _ _ e52_95] using squareStep _ _ _ _ e20_86.symm e20_52 e86_95 e52_95.symm
  have s4_27 : (-step (col 11) (col 52)) + step (col 11) (col 39) = (-step (col 36) (col 52)) + step (col 36) (col 39) := by
    simpa only [reverseStep _ _ e11_52, reverseStep _ _ e36_52] using squareStep _ _ _ _ e11_52.symm e11_39 e36_52.symm e36_39
  have s4_29 : (-step (col 25) (col 39)) + step (col 25) (col 76) = step (col 39) (col 46) + step (col 46) (col 76) := by
    simpa only [reverseStep _ _ e25_39] using squareStep _ _ _ _ e25_39.symm e25_76 e39_46 e46_76
  have s4_31 : (-step (col 24) (col 76)) + (-step (col 16) (col 24)) = step (col 76) (col 87) + (-step (col 16) (col 87)) := by
    simpa only [reverseStep _ _ e24_76, reverseStep _ _ e16_24, reverseStep _ _ e16_87] using squareStep _ _ _ _ e24_76.symm e16_24.symm e76_87 e16_87.symm
  have s4_33 : step (col 16) (col 68) + step (col 68) (col 82) = step (col 16) (col 79) + step (col 79) (col 82) := by
    exact squareStep _ _ _ _ e16_68 e68_82 e16_79 e79_82
  have s4_35 : (-step (col 15) (col 82)) + step (col 15) (col 45) = (-step (col 42) (col 82)) + step (col 42) (col 45) := by
    simpa only [reverseStep _ _ e15_82, reverseStep _ _ e42_82] using squareStep _ _ _ _ e15_82.symm e15_45 e42_82.symm e42_45
  have s4_37 : (-step (col 26) (col 45)) + step (col 26) (col 29) = (-step (col 32) (col 45)) + (-step (col 29) (col 32)) := by
    simpa only [reverseStep _ _ e26_45, reverseStep _ _ e32_45, reverseStep _ _ e29_32] using squareStep _ _ _ _ e26_45.symm e26_29 e32_45.symm e29_32.symm
  have s5_0 : (-step (col 29) (col 32)) + step (col 29) (col 85) = step (col 32) (col 35) + step (col 35) (col 85) := by
    simpa only [reverseStep _ _ e29_32] using squareStep _ _ _ _ e29_32.symm e29_85 e32_35 e35_85
  have s5_2 : (-step (col 2) (col 85)) + step (col 2) (col 74) = (-step (col 35) (col 85)) + step (col 35) (col 74) := by
    simpa only [reverseStep _ _ e2_85, reverseStep _ _ e35_85] using squareStep _ _ _ _ e2_85.symm e2_74 e35_85.symm e35_74
  have s5_4 : (-step (col 40) (col 74)) + step (col 40) (col 81) = (-step (col 35) (col 74)) + step (col 35) (col 81) := by
    simpa only [reverseStep _ _ e40_74, reverseStep _ _ e35_74] using squareStep _ _ _ _ e40_74.symm e40_81 e35_74.symm e35_81
  have s5_6 : (-step (col 58) (col 81)) + (-step (col 21) (col 58)) = (-step (col 35) (col 81)) + (-step (col 21) (col 35)) := by
    simpa only [reverseStep _ _ e58_81, reverseStep _ _ e21_58, reverseStep _ _ e35_81, reverseStep _ _ e21_35] using squareStep _ _ _ _ e58_81.symm e21_58.symm e35_81.symm e21_35.symm
  have s5_8 : step (col 21) (col 49) + step (col 49) (col 67) = step (col 21) (col 35) + step (col 35) (col 67) := by
    exact squareStep _ _ _ _ e21_49 e49_67 e21_35 e35_67
  have s5_10 : (-step (col 44) (col 67)) + (-step (col 31) (col 44)) = (-step (col 35) (col 67)) + (-step (col 31) (col 35)) := by
    simpa only [reverseStep _ _ e44_67, reverseStep _ _ e31_44, reverseStep _ _ e35_67, reverseStep _ _ e31_35] using squareStep _ _ _ _ e44_67.symm e31_44.symm e35_67.symm e31_35.symm
  have s5_12 : step (col 31) (col 88) + (-step (col 23) (col 88)) = step (col 31) (col 35) + (-step (col 23) (col 35)) := by
    simpa only [reverseStep _ _ e23_88, reverseStep _ _ e23_35] using squareStep _ _ _ _ e31_88 e23_88.symm e31_35 e23_35.symm
  have s5_14 : (-step (col 9) (col 23)) + step (col 9) (col 30) = step (col 23) (col 35) + (-step (col 30) (col 35)) := by
    simpa only [reverseStep _ _ e9_23, reverseStep _ _ e30_35] using squareStep _ _ _ _ e9_23.symm e9_30 e23_35 e30_35.symm
  have s5_16 : step (col 30) (col 54) + step (col 54) (col 69) = step (col 30) (col 35) + step (col 35) (col 69) := by
    exact squareStep _ _ _ _ e30_54 e54_69 e30_35 e35_69
  have s5_18 : (-step (col 22) (col 69)) + step (col 22) (col 84) = (-step (col 35) (col 69)) + step (col 35) (col 84) := by
    simpa only [reverseStep _ _ e22_69, reverseStep _ _ e35_69] using squareStep _ _ _ _ e22_69.symm e22_84 e35_69.symm e35_84
  have s5_20 : step (col 84) (col 96) + (-step (col 13) (col 96)) = (-step (col 35) (col 84)) + (-step (col 13) (col 35)) := by
    simpa only [reverseStep _ _ e13_96, reverseStep _ _ e35_84, reverseStep _ _ e13_35] using squareStep _ _ _ _ e84_96 e13_96.symm e35_84.symm e13_35.symm
  have s5_22 : (-step (col 5) (col 13)) + step (col 5) (col 56) = step (col 13) (col 35) + step (col 35) (col 56) := by
    simpa only [reverseStep _ _ e5_13] using squareStep _ _ _ _ e5_13.symm e5_56 e13_35 e35_56
  have s5_24 : step (col 56) (col 86) + step (col 86) (col 95) = (-step (col 35) (col 56)) + step (col 35) (col 95) := by
    simpa only [reverseStep _ _ e35_56] using squareStep _ _ _ _ e56_86 e86_95 e35_56.symm e35_95
  have s5_26 : (-step (col 52) (col 95)) + (-step (col 36) (col 52)) = (-step (col 35) (col 95)) + step (col 35) (col 36) := by
    simpa only [reverseStep _ _ e52_95, reverseStep _ _ e36_52, reverseStep _ _ e35_95] using squareStep _ _ _ _ e52_95.symm e36_52.symm e35_95.symm e35_36
  have s5_28 : step (col 36) (col 39) + step (col 39) (col 46) = (-step (col 35) (col 36)) + step (col 35) (col 46) := by
    simpa only [reverseStep _ _ e35_36] using squareStep _ _ _ _ e36_39 e39_46 e35_36.symm e35_46
  have s5_30 : step (col 46) (col 76) + step (col 76) (col 87) = (-step (col 35) (col 46)) + step (col 35) (col 87) := by
    simpa only [reverseStep _ _ e35_46] using squareStep _ _ _ _ e46_76 e76_87 e35_46.symm e35_87
  have s5_32 : (-step (col 16) (col 87)) + step (col 16) (col 79) = (-step (col 35) (col 87)) + step (col 35) (col 79) := by
    simpa only [reverseStep _ _ e16_87, reverseStep _ _ e35_87] using squareStep _ _ _ _ e16_87.symm e16_79 e35_87.symm e35_79
  have s5_34 : step (col 79) (col 82) + (-step (col 42) (col 82)) = (-step (col 35) (col 79)) + step (col 35) (col 42) := by
    simpa only [reverseStep _ _ e42_82, reverseStep _ _ e35_79] using squareStep _ _ _ _ e79_82 e42_82.symm e35_79.symm e35_42
  have s5_36 : step (col 42) (col 45) + (-step (col 32) (col 45)) = (-step (col 35) (col 42)) + (-step (col 32) (col 35)) := by
    simpa only [reverseStep _ _ e32_45, reverseStep _ _ e35_42, reverseStep _ _ e32_35] using squareStep _ _ _ _ e42_45 e32_45.symm e35_42.symm e32_35.symm
  have cancel : 2 * (step (col 3) (col 50) + step (col 50) (col 83) + (-step (col 51) (col 83)) + step (col 51) (col 71) + step (col 71) (col 78) + (-step (col 53) (col 78)) + (-step (col 37) (col 53)) + step (col 37) (col 73) + step (col 73) (col 80) + (-step (col 7) (col 80)) + step (col 7) (col 97) + (-step (col 55) (col 97)) + step (col 55) (col 72) + (-step (col 62) (col 72)) + (-step (col 33) (col 62)) + step (col 33) (col 91) + step (col 91) (col 94) + (-step (col 63) (col 94)) + (-step (col 3) (col 63))) = 0 := by
    linear_combination s1_0 + s1_2 + s1_4 + s1_6 + s1_8 + s1_10 + s1_12 + s1_14 + s1_16 + s1_18 + s1_20 + s1_22 + s1_24 + s1_26 + s1_28 + s1_30 + s1_32 + s1_34 + s1_36 + s2_1 + s2_3 + s2_5 + s2_7 + s2_9 + s2_11 + s2_13 + s2_15 + s2_17 + s2_19 + s2_21 + s2_23 + s2_25 + s2_27 + s2_29 + s2_31 + s2_33 + s2_35 + s2_37 + s3_0 + s3_2 + s3_4 + s3_6 + s3_8 + s3_10 + s3_12 + s3_14 + s3_16 + s3_18 + s3_20 + s3_22 + s3_24 + s3_26 + s3_28 + s3_30 + s3_32 + s3_34 + s3_36 + s4_1 + s4_3 + s4_5 + s4_7 + s4_9 + s4_11 + s4_13 + s4_15 + s4_17 + s4_19 + s4_21 + s4_23 + s4_25 + s4_27 + s4_29 + s4_31 + s4_33 + s4_35 + s4_37 + s5_0 + s5_2 + s5_4 + s5_6 + s5_8 + s5_10 + s5_12 + s5_14 + s5_16 + s5_18 + s5_20 + s5_22 + s5_24 + s5_26 + s5_28 + s5_30 + s5_32 + s5_34 + s5_36
  have odd0 := oddStep (col 3) (col 50)
  have odd1 := oddStep (col 50) (col 83)
  have odd2 := oddStep (col 51) (col 83)
  have odd3 := oddStep (col 51) (col 71)
  have odd4 := oddStep (col 71) (col 78)
  have odd5 := oddStep (col 53) (col 78)
  have odd6 := oddStep (col 37) (col 53)
  have odd7 := oddStep (col 37) (col 73)
  have odd8 := oddStep (col 73) (col 80)
  have odd9 := oddStep (col 7) (col 80)
  have odd10 := oddStep (col 7) (col 97)
  have odd11 := oddStep (col 55) (col 97)
  have odd12 := oddStep (col 55) (col 72)
  have odd13 := oddStep (col 62) (col 72)
  have odd14 := oddStep (col 33) (col 62)
  have odd15 := oddStep (col 33) (col 91)
  have odd16 := oddStep (col 91) (col 94)
  have odd17 := oddStep (col 63) (col 94)
  have odd18 := oddStep (col 3) (col 63)
  omega

end PEqualNP.Outside.L_lib_28054_aux

open PEqualNP.Outside.L_lib_28054_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_28054 : (
∀ (E : List (ℕ × ℕ)),
  E = [(0, 10), (0, 80), (0, 94), (1, 19), (1, 44), (1, 48), (1, 88), (2, 64), (2, 66), (2, 74), (2, 85), (3, 47), (3, 50), (3, 63), (3, 75), (4, 51), (4, 61), (4, 64), (4, 78), (5, 12), (5, 13), (5, 56), (5, 65), (6, 11), (6, 20), (6, 53), (6, 73), (7, 8), (7, 80), (7, 92), (7, 97), (8, 24), (8, 25), (8, 55), (9, 17), (9, 23), (9, 28), (9, 30), (10, 22), (10, 54), (10, 75), (10, 93), (11, 39), (11, 52), (11, 92), (12, 47), (12, 90), (12, 96), (13, 35), (13, 96), (14, 19), (14, 44), (14, 49), (14, 60), (15, 27), (15, 38), (15, 45), (15, 82), (16, 24), (16, 68), (16, 79), (16, 87), (17, 54), (17, 77), (17, 93), (18, 22), (18, 47), (18, 75), (18, 96), (19, 80), (19, 97), (20, 52), (20, 59), (20, 86), (21, 35), (21, 49), (21, 58), (22, 69), (22, 84), (23, 35), (23, 88), (24, 41), (24, 76), (25, 39), (25, 76), (25, 92), (26, 29), (26, 38), (26, 45), (26, 70), (26, 76), (27, 62), (27, 68), (27, 91), (28, 48), (28, 77), (28, 88), (29, 32), (29, 66), (29, 85), (30, 35), (30, 54), (31, 35), (31, 44), (31, 88), (32, 35), (32, 45), (33, 62), (33, 77), (33, 91), (33, 93), (34, 49), (34, 58), (34, 60), (34, 89), (35, 36), (35, 42), (35, 46), (35, 56), (35, 67), (35, 69), (35, 74), (35, 79), (35, 81), (35, 84), (35, 85), (35, 87), (35, 95), (36, 39), (36, 52), (37, 53), (37, 60), (37, 73), (37, 89), (38, 63), (38, 91), (39, 46), (40, 61), (40, 64), (40, 74), (40, 81), (41, 55), (41, 62), (41, 68), (42, 45), (42, 82), (43, 54), (43, 77), (43, 89), (44, 67), (46, 76), (47, 83), (48, 72), (48, 97), (49, 67), (50, 57), (50, 70), (50, 83), (51, 57), (51, 71), (51, 83), (52, 95), (53, 59), (53, 78), (53, 80), (54, 69), (55, 72), (55, 97), (56, 86), (57, 64), (57, 66), (58, 61), (58, 81), (59, 65), (59, 71), (60, 80), (61, 89), (62, 72), (63, 70), (63, 94), (65, 86), (65, 90), (66, 70), (68, 82), (71, 78), (71, 90), (72, 77), (73, 80), (73, 92), (75, 94), (76, 87), (78, 89), (79, 82), (83, 90), (84, 96), (86, 95), (91, 94), (93, 94)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
) := by
  rintro E rfl ⟨col, proper⟩
  apply block1 col
  · exact proper (0, 10) (by decide +kernel)
  · exact proper (0, 80) (by decide +kernel)
  · exact proper (0, 94) (by decide +kernel)
  · exact proper (1, 19) (by decide +kernel)
  · exact proper (1, 44) (by decide +kernel)
  · exact proper (1, 48) (by decide +kernel)
  · exact proper (1, 88) (by decide +kernel)
  · exact proper (2, 64) (by decide +kernel)
  · exact proper (2, 66) (by decide +kernel)
  · exact proper (2, 74) (by decide +kernel)
  · exact proper (2, 85) (by decide +kernel)
  · exact proper (3, 47) (by decide +kernel)
  · exact proper (3, 50) (by decide +kernel)
  · exact proper (3, 63) (by decide +kernel)
  · exact proper (3, 75) (by decide +kernel)
  · exact proper (4, 51) (by decide +kernel)
  · exact proper (4, 61) (by decide +kernel)
  · exact proper (4, 64) (by decide +kernel)
  · exact proper (4, 78) (by decide +kernel)
  · exact proper (5, 12) (by decide +kernel)
  · exact proper (5, 13) (by decide +kernel)
  · exact proper (5, 56) (by decide +kernel)
  · exact proper (5, 65) (by decide +kernel)
  · exact proper (6, 11) (by decide +kernel)
  · exact proper (6, 20) (by decide +kernel)
  · exact proper (6, 53) (by decide +kernel)
  · exact proper (6, 73) (by decide +kernel)
  · exact proper (7, 8) (by decide +kernel)
  · exact proper (7, 80) (by decide +kernel)
  · exact proper (7, 92) (by decide +kernel)
  · exact proper (7, 97) (by decide +kernel)
  · exact proper (8, 24) (by decide +kernel)
  · exact proper (8, 25) (by decide +kernel)
  · exact proper (8, 55) (by decide +kernel)
  · exact proper (9, 17) (by decide +kernel)
  · exact proper (9, 23) (by decide +kernel)
  · exact proper (9, 28) (by decide +kernel)
  · exact proper (9, 30) (by decide +kernel)
  · exact proper (10, 22) (by decide +kernel)
  · exact proper (10, 54) (by decide +kernel)
  · exact proper (10, 75) (by decide +kernel)
  · exact proper (10, 93) (by decide +kernel)
  · exact proper (11, 39) (by decide +kernel)
  · exact proper (11, 52) (by decide +kernel)
  · exact proper (11, 92) (by decide +kernel)
  · exact proper (12, 47) (by decide +kernel)
  · exact proper (12, 90) (by decide +kernel)
  · exact proper (12, 96) (by decide +kernel)
  · exact proper (13, 35) (by decide +kernel)
  · exact proper (13, 96) (by decide +kernel)
  · exact proper (14, 19) (by decide +kernel)
  · exact proper (14, 44) (by decide +kernel)
  · exact proper (14, 49) (by decide +kernel)
  · exact proper (14, 60) (by decide +kernel)
  · exact proper (15, 27) (by decide +kernel)
  · exact proper (15, 38) (by decide +kernel)
  · exact proper (15, 45) (by decide +kernel)
  · exact proper (15, 82) (by decide +kernel)
  · exact proper (16, 24) (by decide +kernel)
  · exact proper (16, 68) (by decide +kernel)
  · exact proper (16, 79) (by decide +kernel)
  · exact proper (16, 87) (by decide +kernel)
  · exact proper (17, 54) (by decide +kernel)
  · exact proper (17, 77) (by decide +kernel)
  · exact proper (17, 93) (by decide +kernel)
  · exact proper (18, 22) (by decide +kernel)
  · exact proper (18, 47) (by decide +kernel)
  · exact proper (18, 75) (by decide +kernel)
  · exact proper (18, 96) (by decide +kernel)
  · exact proper (19, 80) (by decide +kernel)
  · exact proper (19, 97) (by decide +kernel)
  · exact proper (20, 52) (by decide +kernel)
  · exact proper (20, 59) (by decide +kernel)
  · exact proper (20, 86) (by decide +kernel)
  · exact proper (21, 35) (by decide +kernel)
  · exact proper (21, 49) (by decide +kernel)
  · exact proper (21, 58) (by decide +kernel)
  · exact proper (22, 69) (by decide +kernel)
  · exact proper (22, 84) (by decide +kernel)
  · exact proper (23, 35) (by decide +kernel)
  · exact proper (23, 88) (by decide +kernel)
  · exact proper (24, 41) (by decide +kernel)
  · exact proper (24, 76) (by decide +kernel)
  · exact proper (25, 39) (by decide +kernel)
  · exact proper (25, 76) (by decide +kernel)
  · exact proper (25, 92) (by decide +kernel)
  · exact proper (26, 29) (by decide +kernel)
  · exact proper (26, 38) (by decide +kernel)
  · exact proper (26, 45) (by decide +kernel)
  · exact proper (26, 70) (by decide +kernel)
  · exact proper (26, 76) (by decide +kernel)
  · exact proper (27, 62) (by decide +kernel)
  · exact proper (27, 68) (by decide +kernel)
  · exact proper (27, 91) (by decide +kernel)
  · exact proper (28, 48) (by decide +kernel)
  · exact proper (28, 77) (by decide +kernel)
  · exact proper (28, 88) (by decide +kernel)
  · exact proper (29, 32) (by decide +kernel)
  · exact proper (29, 66) (by decide +kernel)
  · exact proper (29, 85) (by decide +kernel)
  · exact proper (30, 35) (by decide +kernel)
  · exact proper (30, 54) (by decide +kernel)
  · exact proper (31, 35) (by decide +kernel)
  · exact proper (31, 44) (by decide +kernel)
  · exact proper (31, 88) (by decide +kernel)
  · exact proper (32, 35) (by decide +kernel)
  · exact proper (32, 45) (by decide +kernel)
  · exact proper (33, 62) (by decide +kernel)
  · exact proper (33, 77) (by decide +kernel)
  · exact proper (33, 91) (by decide +kernel)
  · exact proper (33, 93) (by decide +kernel)
  · exact proper (34, 49) (by decide +kernel)
  · exact proper (34, 58) (by decide +kernel)
  · exact proper (34, 60) (by decide +kernel)
  · exact proper (34, 89) (by decide +kernel)
  · exact proper (35, 36) (by decide +kernel)
  · exact proper (35, 42) (by decide +kernel)
  · exact proper (35, 46) (by decide +kernel)
  · exact proper (35, 56) (by decide +kernel)
  · exact proper (35, 67) (by decide +kernel)
  · exact proper (35, 69) (by decide +kernel)
  · exact proper (35, 74) (by decide +kernel)
  · exact proper (35, 79) (by decide +kernel)
  · exact proper (35, 81) (by decide +kernel)
  · exact proper (35, 84) (by decide +kernel)
  · exact proper (35, 85) (by decide +kernel)
  · exact proper (35, 87) (by decide +kernel)
  · exact proper (35, 95) (by decide +kernel)
  · exact proper (36, 39) (by decide +kernel)
  · exact proper (36, 52) (by decide +kernel)
  · exact proper (37, 53) (by decide +kernel)
  · exact proper (37, 60) (by decide +kernel)
  · exact proper (37, 73) (by decide +kernel)
  · exact proper (37, 89) (by decide +kernel)
  · exact proper (38, 63) (by decide +kernel)
  · exact proper (38, 91) (by decide +kernel)
  · exact proper (39, 46) (by decide +kernel)
  · exact proper (40, 61) (by decide +kernel)
  · exact proper (40, 64) (by decide +kernel)
  · exact proper (40, 74) (by decide +kernel)
  · exact proper (40, 81) (by decide +kernel)
  · exact proper (41, 55) (by decide +kernel)
  · exact proper (41, 62) (by decide +kernel)
  · exact proper (41, 68) (by decide +kernel)
  · exact proper (42, 45) (by decide +kernel)
  · exact proper (42, 82) (by decide +kernel)
  · exact proper (43, 54) (by decide +kernel)
  · exact proper (43, 77) (by decide +kernel)
  · exact proper (43, 89) (by decide +kernel)
  · exact proper (44, 67) (by decide +kernel)
  · exact proper (46, 76) (by decide +kernel)
  · exact proper (47, 83) (by decide +kernel)
  · exact proper (48, 72) (by decide +kernel)
  · exact proper (48, 97) (by decide +kernel)
  · exact proper (49, 67) (by decide +kernel)
  · exact proper (50, 57) (by decide +kernel)
  · exact proper (50, 70) (by decide +kernel)
  · exact proper (50, 83) (by decide +kernel)
  · exact proper (51, 57) (by decide +kernel)
  · exact proper (51, 71) (by decide +kernel)
  · exact proper (51, 83) (by decide +kernel)
  · exact proper (52, 95) (by decide +kernel)
  · exact proper (53, 59) (by decide +kernel)
  · exact proper (53, 78) (by decide +kernel)
  · exact proper (53, 80) (by decide +kernel)
  · exact proper (54, 69) (by decide +kernel)
  · exact proper (55, 72) (by decide +kernel)
  · exact proper (55, 97) (by decide +kernel)
  · exact proper (56, 86) (by decide +kernel)
  · exact proper (57, 64) (by decide +kernel)
  · exact proper (57, 66) (by decide +kernel)
  · exact proper (58, 61) (by decide +kernel)
  · exact proper (58, 81) (by decide +kernel)
  · exact proper (59, 65) (by decide +kernel)
  · exact proper (59, 71) (by decide +kernel)
  · exact proper (60, 80) (by decide +kernel)
  · exact proper (61, 89) (by decide +kernel)
  · exact proper (62, 72) (by decide +kernel)
  · exact proper (63, 70) (by decide +kernel)
  · exact proper (63, 94) (by decide +kernel)
  · exact proper (65, 86) (by decide +kernel)
  · exact proper (65, 90) (by decide +kernel)
  · exact proper (66, 70) (by decide +kernel)
  · exact proper (68, 82) (by decide +kernel)
  · exact proper (71, 78) (by decide +kernel)
  · exact proper (71, 90) (by decide +kernel)
  · exact proper (72, 77) (by decide +kernel)
  · exact proper (73, 80) (by decide +kernel)
  · exact proper (73, 92) (by decide +kernel)
  · exact proper (75, 94) (by decide +kernel)
  · exact proper (76, 87) (by decide +kernel)
  · exact proper (78, 89) (by decide +kernel)
  · exact proper (79, 82) (by decide +kernel)
  · exact proper (83, 90) (by decide +kernel)
  · exact proper (84, 96) (by decide +kernel)
  · exact proper (86, 95) (by decide +kernel)
  · exact proper (91, 94) (by decide +kernel)
  · exact proper (93, 94) (by decide +kernel)
