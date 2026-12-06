import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Notation

namespace PEqualNP.Outside.L_lib_28005_aux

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
private theorem block100 (col : Nat → Fin 3)
    (e0_5 : col 0 ≠ col 5)
    (e0_24 : col 0 ≠ col 24)
    (e0_62 : col 0 ≠ col 62)
    (e0_88 : col 0 ≠ col 88)
    (e1_8 : col 1 ≠ col 8)
    (e1_60 : col 1 ≠ col 60)
    (e1_68 : col 1 ≠ col 68)
    (e2_9 : col 2 ≠ col 9)
    (e2_37 : col 2 ≠ col 37)
    (e2_77 : col 2 ≠ col 77)
    (e2_80 : col 2 ≠ col 80)
    (e4_7 : col 4 ≠ col 7)
    (e4_11 : col 4 ≠ col 11)
    (e4_39 : col 4 ≠ col 39)
    (e4_66 : col 4 ≠ col 66)
    (e5_22 : col 5 ≠ col 22)
    (e5_38 : col 5 ≠ col 38)
    (e5_52 : col 5 ≠ col 52)
    (e7_8 : col 7 ≠ col 8)
    (e7_17 : col 7 ≠ col 17)
    (e8_13 : col 8 ≠ col 13)
    (e8_20 : col 8 ≠ col 20)
    (e8_27 : col 8 ≠ col 27)
    (e8_49 : col 8 ≠ col 49)
    (e8_66 : col 8 ≠ col 66)
    (e8_71 : col 8 ≠ col 71)
    (e8_74 : col 8 ≠ col 74)
    (e8_77 : col 8 ≠ col 77)
    (e8_80 : col 8 ≠ col 80)
    (e9_34 : col 9 ≠ col 34)
    (e9_42 : col 9 ≠ col 42)
    (e9_70 : col 9 ≠ col 70)
    (e10_15 : col 10 ≠ col 15)
    (e10_30 : col 10 ≠ col 30)
    (e10_46 : col 10 ≠ col 46)
    (e10_86 : col 10 ≠ col 86)
    (e11_17 : col 11 ≠ col 17)
    (e11_29 : col 11 ≠ col 29)
    (e11_88 : col 11 ≠ col 88)
    (e12_15 : col 12 ≠ col 15)
    (e12_22 : col 12 ≠ col 22)
    (e12_59 : col 12 ≠ col 59)
    (e12_79 : col 12 ≠ col 79)
    (e13_17 : col 13 ≠ col 17)
    (e13_23 : col 13 ≠ col 23)
    (e14_47 : col 14 ≠ col 47)
    (e14_50 : col 14 ≠ col 50)
    (e14_72 : col 14 ≠ col 72)
    (e14_89 : col 14 ≠ col 89)
    (e15_45 : col 15 ≠ col 45)
    (e15_76 : col 15 ≠ col 76)
    (e17_21 : col 17 ≠ col 21)
    (e20_60 : col 20 ≠ col 60)
    (e20_70 : col 20 ≠ col 70)
    (e21_23 : col 21 ≠ col 23)
    (e21_29 : col 21 ≠ col 29)
    (e21_48 : col 21 ≠ col 48)
    (e22_32 : col 22 ≠ col 32)
    (e22_76 : col 22 ≠ col 76)
    (e23_25 : col 23 ≠ col 25)
    (e23_74 : col 23 ≠ col 74)
    (e24_36 : col 24 ≠ col 36)
    (e24_38 : col 24 ≠ col 38)
    (e24_39 : col 24 ≠ col 39)
    (e25_44 : col 25 ≠ col 44)
    (e25_48 : col 25 ≠ col 48)
    (e25_79 : col 25 ≠ col 79)
    (e27_44 : col 27 ≠ col 44)
    (e27_67 : col 27 ≠ col 67)
    (e28_43 : col 28 ≠ col 43)
    (e28_60 : col 28 ≠ col 60)
    (e28_68 : col 28 ≠ col 68)
    (e28_73 : col 28 ≠ col 73)
    (e29_47 : col 29 ≠ col 47)
    (e29_50 : col 29 ≠ col 50)
    (e30_34 : col 30 ≠ col 34)
    (e30_72 : col 30 ≠ col 72)
    (e30_73 : col 30 ≠ col 73)
    (e32_52 : col 32 ≠ col 52)
    (e32_59 : col 32 ≠ col 59)
    (e32_63 : col 32 ≠ col 63)
    (e34_69 : col 34 ≠ col 69)
    (e34_83 : col 34 ≠ col 83)
    (e35_36 : col 35 ≠ col 36)
    (e35_39 : col 35 ≠ col 39)
    (e35_49 : col 35 ≠ col 49)
    (e35_66 : col 35 ≠ col 66)
    (e36_43 : col 36 ≠ col 43)
    (e36_68 : col 36 ≠ col 68)
    (e37_42 : col 37 ≠ col 42)
    (e37_63 : col 37 ≠ col 63)
    (e37_82 : col 37 ≠ col 82)
    (e38_43 : col 38 ≠ col 43)
    (e38_76 : col 38 ≠ col 76)
    (e39_88 : col 39 ≠ col 88)
    (e42_69 : col 42 ≠ col 69)
    (e42_90 : col 42 ≠ col 90)
    (e43_86 : col 43 ≠ col 86)
    (e44_74 : col 44 ≠ col 74)
    (e44_75 : col 44 ≠ col 75)
    (e45_46 : col 45 ≠ col 46)
    (e45_48 : col 45 ≠ col 48)
    (e45_79 : col 45 ≠ col 79)
    (e46_47 : col 46 ≠ col 47)
    (e46_72 : col 46 ≠ col 72)
    (e47_48 : col 47 ≠ col 48)
    (e49_68 : col 49 ≠ col 68)
    (e50_62 : col 50 ≠ col 62)
    (e50_88 : col 50 ≠ col 88)
    (e52_62 : col 52 ≠ col 62)
    (e52_90 : col 52 ≠ col 90)
    (e53_59 : col 53 ≠ col 59)
    (e53_63 : col 53 ≠ col 63)
    (e53_67 : col 53 ≠ col 67)
    (e53_82 : col 53 ≠ col 82)
    (e59_75 : col 59 ≠ col 75)
    (e60_83 : col 60 ≠ col 83)
    (e62_89 : col 62 ≠ col 89)
    (e63_90 : col 63 ≠ col 90)
    (e67_71 : col 67 ≠ col 71)
    (e67_75 : col 67 ≠ col 75)
    (e69_72 : col 69 ≠ col 72)
    (e69_89 : col 69 ≠ col 89)
    (e70_80 : col 70 ≠ col 80)
    (e70_83 : col 70 ≠ col 83)
    (e71_82 : col 71 ≠ col 82)
    (e73_83 : col 73 ≠ col 83)
    (e73_86 : col 73 ≠ col 86)
    (e75_79 : col 75 ≠ col 79)
    (e76_86 : col 76 ≠ col 86)
    (e77_82 : col 77 ≠ col 82)
    (e89_90 : col 89 ≠ col 90)
    : False := by
  have s1_0 : (-step (col 5) (col 52)) + step (col 5) (col 22) = (-step (col 32) (col 52)) + (-step (col 22) (col 32)) := by
    simpa only [reverseStep _ _ e5_52, reverseStep _ _ e32_52, reverseStep _ _ e22_32] using squareStep _ _ _ _ e5_52.symm e5_22 e32_52.symm e22_32.symm
  have s1_2 : step (col 22) (col 76) + (-step (col 15) (col 76)) = (-step (col 12) (col 22)) + step (col 12) (col 15) := by
    simpa only [reverseStep _ _ e15_76, reverseStep _ _ e12_22] using squareStep _ _ _ _ e22_76 e15_76.symm e12_22.symm e12_15
  have s1_4 : (-step (col 10) (col 15)) + step (col 10) (col 46) = step (col 15) (col 45) + step (col 45) (col 46) := by
    simpa only [reverseStep _ _ e10_15] using squareStep _ _ _ _ e10_15.symm e10_46 e15_45 e45_46
  have s1_6 : step (col 46) (col 72) + (-step (col 14) (col 72)) = step (col 46) (col 47) + (-step (col 14) (col 47)) := by
    simpa only [reverseStep _ _ e14_72, reverseStep _ _ e14_47] using squareStep _ _ _ _ e46_72 e14_72.symm e46_47 e14_47.symm
  have s1_8 : step (col 14) (col 89) + (-step (col 62) (col 89)) = step (col 14) (col 50) + step (col 50) (col 62) := by
    simpa only [reverseStep _ _ e62_89] using squareStep _ _ _ _ e14_89 e62_89.symm e14_50 e50_62
  have s1_10 : (-step (col 52) (col 62)) + (-step (col 5) (col 52)) = (-step (col 0) (col 62)) + step (col 0) (col 5) := by
    simpa only [reverseStep _ _ e52_62, reverseStep _ _ e5_52, reverseStep _ _ e0_62] using squareStep _ _ _ _ e52_62.symm e5_52.symm e0_62.symm e0_5
  have s1_12 : step (col 5) (col 22) + step (col 22) (col 76) = step (col 5) (col 38) + step (col 38) (col 76) := by
    exact squareStep _ _ _ _ e5_22 e22_76 e5_38 e38_76
  have s1_14 : (-step (col 15) (col 76)) + (-step (col 10) (col 15)) = step (col 76) (col 86) + (-step (col 10) (col 86)) := by
    simpa only [reverseStep _ _ e15_76, reverseStep _ _ e10_15, reverseStep _ _ e10_86] using squareStep _ _ _ _ e15_76.symm e10_15.symm e76_86 e10_86.symm
  have s1_16 : step (col 10) (col 46) + step (col 46) (col 72) = step (col 10) (col 30) + step (col 30) (col 72) := by
    exact squareStep _ _ _ _ e10_46 e46_72 e10_30 e30_72
  have s1_18 : (-step (col 14) (col 72)) + step (col 14) (col 89) = (-step (col 69) (col 72)) + step (col 69) (col 89) := by
    simpa only [reverseStep _ _ e14_72, reverseStep _ _ e69_72] using squareStep _ _ _ _ e14_72.symm e14_89 e69_72.symm e69_89
  have s1_20 : (-step (col 62) (col 89)) + (-step (col 52) (col 62)) = step (col 89) (col 90) + (-step (col 52) (col 90)) := by
    simpa only [reverseStep _ _ e62_89, reverseStep _ _ e52_62, reverseStep _ _ e52_90] using squareStep _ _ _ _ e62_89.symm e52_62.symm e89_90 e52_90.symm
  have s2_1 : (-step (col 22) (col 32)) + (-step (col 12) (col 22)) = step (col 32) (col 59) + (-step (col 12) (col 59)) := by
    simpa only [reverseStep _ _ e22_32, reverseStep _ _ e12_22, reverseStep _ _ e12_59] using squareStep _ _ _ _ e22_32.symm e12_22.symm e32_59 e12_59.symm
  have s2_3 : step (col 12) (col 15) + step (col 15) (col 45) = step (col 12) (col 79) + (-step (col 45) (col 79)) := by
    simpa only [reverseStep _ _ e45_79] using squareStep _ _ _ _ e12_15 e15_45 e12_79 e45_79.symm
  have s2_5 : step (col 45) (col 46) + step (col 46) (col 47) = step (col 45) (col 48) + (-step (col 47) (col 48)) := by
    simpa only [reverseStep _ _ e47_48] using squareStep _ _ _ _ e45_46 e46_47 e45_48 e47_48.symm
  have s2_7 : (-step (col 14) (col 47)) + step (col 14) (col 50) = (-step (col 29) (col 47)) + step (col 29) (col 50) := by
    simpa only [reverseStep _ _ e14_47, reverseStep _ _ e29_47] using squareStep _ _ _ _ e14_47.symm e14_50 e29_47.symm e29_50
  have s2_9 : step (col 50) (col 62) + (-step (col 0) (col 62)) = step (col 50) (col 88) + (-step (col 0) (col 88)) := by
    simpa only [reverseStep _ _ e0_62, reverseStep _ _ e0_88] using squareStep _ _ _ _ e50_62 e0_62.symm e50_88 e0_88.symm
  have s2_11 : step (col 0) (col 5) + step (col 5) (col 38) = step (col 0) (col 24) + step (col 24) (col 38) := by
    exact squareStep _ _ _ _ e0_5 e5_38 e0_24 e24_38
  have s2_13 : step (col 38) (col 76) + step (col 76) (col 86) = step (col 38) (col 43) + step (col 43) (col 86) := by
    exact squareStep _ _ _ _ e38_76 e76_86 e38_43 e43_86
  have s2_15 : (-step (col 10) (col 86)) + step (col 10) (col 30) = (-step (col 73) (col 86)) + (-step (col 30) (col 73)) := by
    simpa only [reverseStep _ _ e10_86, reverseStep _ _ e73_86, reverseStep _ _ e30_73] using squareStep _ _ _ _ e10_86.symm e10_30 e73_86.symm e30_73.symm
  have s2_17 : step (col 30) (col 72) + (-step (col 69) (col 72)) = step (col 30) (col 34) + step (col 34) (col 69) := by
    simpa only [reverseStep _ _ e69_72] using squareStep _ _ _ _ e30_72 e69_72.symm e30_34 e34_69
  have s2_19 : step (col 69) (col 89) + step (col 89) (col 90) = (-step (col 42) (col 69)) + step (col 42) (col 90) := by
    simpa only [reverseStep _ _ e42_69] using squareStep _ _ _ _ e69_89 e89_90 e42_69.symm e42_90
  have s2_21 : (-step (col 52) (col 90)) + (-step (col 32) (col 52)) = (-step (col 63) (col 90)) + (-step (col 32) (col 63)) := by
    simpa only [reverseStep _ _ e52_90, reverseStep _ _ e32_52, reverseStep _ _ e63_90, reverseStep _ _ e32_63] using squareStep _ _ _ _ e52_90.symm e32_52.symm e63_90.symm e32_63.symm
  have s3_0 : (-step (col 32) (col 63)) + step (col 32) (col 59) = (-step (col 53) (col 63)) + step (col 53) (col 59) := by
    simpa only [reverseStep _ _ e32_63, reverseStep _ _ e53_63] using squareStep _ _ _ _ e32_63.symm e32_59 e53_63.symm e53_59
  have s3_2 : (-step (col 12) (col 59)) + step (col 12) (col 79) = step (col 59) (col 75) + step (col 75) (col 79) := by
    simpa only [reverseStep _ _ e12_59] using squareStep _ _ _ _ e12_59.symm e12_79 e59_75 e75_79
  have s3_4 : (-step (col 45) (col 79)) + step (col 45) (col 48) = (-step (col 25) (col 79)) + step (col 25) (col 48) := by
    simpa only [reverseStep _ _ e45_79, reverseStep _ _ e25_79] using squareStep _ _ _ _ e45_79.symm e45_48 e25_79.symm e25_48
  have s3_6 : (-step (col 47) (col 48)) + (-step (col 29) (col 47)) = (-step (col 21) (col 48)) + step (col 21) (col 29) := by
    simpa only [reverseStep _ _ e47_48, reverseStep _ _ e29_47, reverseStep _ _ e21_48] using squareStep _ _ _ _ e47_48.symm e29_47.symm e21_48.symm e21_29
  have s3_8 : step (col 29) (col 50) + step (col 50) (col 88) = (-step (col 11) (col 29)) + step (col 11) (col 88) := by
    simpa only [reverseStep _ _ e11_29] using squareStep _ _ _ _ e29_50 e50_88 e11_29.symm e11_88
  have s3_10 : (-step (col 0) (col 88)) + step (col 0) (col 24) = (-step (col 39) (col 88)) + (-step (col 24) (col 39)) := by
    simpa only [reverseStep _ _ e0_88, reverseStep _ _ e39_88, reverseStep _ _ e24_39] using squareStep _ _ _ _ e0_88.symm e0_24 e39_88.symm e24_39.symm
  have s3_12 : step (col 24) (col 38) + step (col 38) (col 43) = step (col 24) (col 36) + step (col 36) (col 43) := by
    exact squareStep _ _ _ _ e24_38 e38_43 e24_36 e36_43
  have s3_14 : step (col 43) (col 86) + (-step (col 73) (col 86)) = (-step (col 28) (col 43)) + step (col 28) (col 73) := by
    simpa only [reverseStep _ _ e73_86, reverseStep _ _ e28_43] using squareStep _ _ _ _ e43_86 e73_86.symm e28_43.symm e28_73
  have s3_16 : (-step (col 30) (col 73)) + step (col 30) (col 34) = step (col 73) (col 83) + (-step (col 34) (col 83)) := by
    simpa only [reverseStep _ _ e30_73, reverseStep _ _ e34_83] using squareStep _ _ _ _ e30_73.symm e30_34 e73_83 e34_83.symm
  have s3_18 : step (col 34) (col 69) + (-step (col 42) (col 69)) = (-step (col 9) (col 34)) + step (col 9) (col 42) := by
    simpa only [reverseStep _ _ e42_69, reverseStep _ _ e9_34] using squareStep _ _ _ _ e34_69 e42_69.symm e9_34.symm e9_42
  have s3_20 : step (col 42) (col 90) + (-step (col 63) (col 90)) = (-step (col 37) (col 42)) + step (col 37) (col 63) := by
    simpa only [reverseStep _ _ e63_90, reverseStep _ _ e37_42] using squareStep _ _ _ _ e42_90 e63_90.symm e37_42.symm e37_63
  have s4_1 : step (col 53) (col 59) + step (col 59) (col 75) = step (col 53) (col 67) + step (col 67) (col 75) := by
    exact squareStep _ _ _ _ e53_59 e59_75 e53_67 e67_75
  have s4_3 : step (col 75) (col 79) + (-step (col 25) (col 79)) = (-step (col 44) (col 75)) + (-step (col 25) (col 44)) := by
    simpa only [reverseStep _ _ e25_79, reverseStep _ _ e44_75, reverseStep _ _ e25_44] using squareStep _ _ _ _ e75_79 e25_79.symm e44_75.symm e25_44.symm
  have s4_5 : step (col 25) (col 48) + (-step (col 21) (col 48)) = (-step (col 23) (col 25)) + (-step (col 21) (col 23)) := by
    simpa only [reverseStep _ _ e21_48, reverseStep _ _ e23_25, reverseStep _ _ e21_23] using squareStep _ _ _ _ e25_48 e21_48.symm e23_25.symm e21_23.symm
  have s4_7 : step (col 21) (col 29) + (-step (col 11) (col 29)) = (-step (col 17) (col 21)) + (-step (col 11) (col 17)) := by
    simpa only [reverseStep _ _ e11_29, reverseStep _ _ e17_21, reverseStep _ _ e11_17] using squareStep _ _ _ _ e21_29 e11_29.symm e17_21.symm e11_17.symm
  have s4_9 : step (col 11) (col 88) + (-step (col 39) (col 88)) = (-step (col 4) (col 11)) + step (col 4) (col 39) := by
    simpa only [reverseStep _ _ e39_88, reverseStep _ _ e4_11] using squareStep _ _ _ _ e11_88 e39_88.symm e4_11.symm e4_39
  have s4_11 : (-step (col 24) (col 39)) + step (col 24) (col 36) = (-step (col 35) (col 39)) + step (col 35) (col 36) := by
    simpa only [reverseStep _ _ e24_39, reverseStep _ _ e35_39] using squareStep _ _ _ _ e24_39.symm e24_36 e35_39.symm e35_36
  have s4_13 : step (col 36) (col 43) + (-step (col 28) (col 43)) = step (col 36) (col 68) + (-step (col 28) (col 68)) := by
    simpa only [reverseStep _ _ e28_43, reverseStep _ _ e28_68] using squareStep _ _ _ _ e36_43 e28_43.symm e36_68 e28_68.symm
  have s4_15 : step (col 28) (col 73) + step (col 73) (col 83) = step (col 28) (col 60) + step (col 60) (col 83) := by
    exact squareStep _ _ _ _ e28_73 e73_83 e28_60 e60_83
  have s4_17 : (-step (col 34) (col 83)) + (-step (col 9) (col 34)) = (-step (col 70) (col 83)) + (-step (col 9) (col 70)) := by
    simpa only [reverseStep _ _ e34_83, reverseStep _ _ e9_34, reverseStep _ _ e70_83, reverseStep _ _ e9_70] using squareStep _ _ _ _ e34_83.symm e9_34.symm e70_83.symm e9_70.symm
  have s4_19 : step (col 9) (col 42) + (-step (col 37) (col 42)) = (-step (col 2) (col 9)) + step (col 2) (col 37) := by
    simpa only [reverseStep _ _ e37_42, reverseStep _ _ e2_9] using squareStep _ _ _ _ e9_42 e37_42.symm e2_9.symm e2_37
  have s4_21 : step (col 37) (col 63) + (-step (col 53) (col 63)) = step (col 37) (col 82) + (-step (col 53) (col 82)) := by
    simpa only [reverseStep _ _ e53_63, reverseStep _ _ e53_82] using squareStep _ _ _ _ e37_63 e53_63.symm e37_82 e53_82.symm
  have s5_0 : (-step (col 53) (col 82)) + step (col 53) (col 67) = (-step (col 71) (col 82)) + (-step (col 67) (col 71)) := by
    simpa only [reverseStep _ _ e53_82, reverseStep _ _ e71_82, reverseStep _ _ e67_71] using squareStep _ _ _ _ e53_82.symm e53_67 e71_82.symm e67_71.symm
  have s5_2 : step (col 67) (col 75) + (-step (col 44) (col 75)) = (-step (col 27) (col 67)) + step (col 27) (col 44) := by
    simpa only [reverseStep _ _ e44_75, reverseStep _ _ e27_67] using squareStep _ _ _ _ e67_75 e44_75.symm e27_67.symm e27_44
  have s5_4 : (-step (col 25) (col 44)) + (-step (col 23) (col 25)) = step (col 44) (col 74) + (-step (col 23) (col 74)) := by
    simpa only [reverseStep _ _ e25_44, reverseStep _ _ e23_25, reverseStep _ _ e23_74] using squareStep _ _ _ _ e25_44.symm e23_25.symm e44_74 e23_74.symm
  have s5_6 : (-step (col 21) (col 23)) + (-step (col 17) (col 21)) = (-step (col 13) (col 23)) + step (col 13) (col 17) := by
    simpa only [reverseStep _ _ e21_23, reverseStep _ _ e17_21, reverseStep _ _ e13_23] using squareStep _ _ _ _ e21_23.symm e17_21.symm e13_23.symm e13_17
  have s5_8 : (-step (col 11) (col 17)) + (-step (col 4) (col 11)) = (-step (col 7) (col 17)) + (-step (col 4) (col 7)) := by
    simpa only [reverseStep _ _ e11_17, reverseStep _ _ e4_11, reverseStep _ _ e7_17, reverseStep _ _ e4_7] using squareStep _ _ _ _ e11_17.symm e4_11.symm e7_17.symm e4_7.symm
  have s5_10 : step (col 4) (col 39) + (-step (col 35) (col 39)) = step (col 4) (col 66) + (-step (col 35) (col 66)) := by
    simpa only [reverseStep _ _ e35_39, reverseStep _ _ e35_66] using squareStep _ _ _ _ e4_39 e35_39.symm e4_66 e35_66.symm
  have s5_12 : step (col 35) (col 36) + step (col 36) (col 68) = step (col 35) (col 49) + step (col 49) (col 68) := by
    exact squareStep _ _ _ _ e35_36 e36_68 e35_49 e49_68
  have s5_14 : (-step (col 28) (col 68)) + step (col 28) (col 60) = (-step (col 1) (col 68)) + step (col 1) (col 60) := by
    simpa only [reverseStep _ _ e28_68, reverseStep _ _ e1_68] using squareStep _ _ _ _ e28_68.symm e28_60 e1_68.symm e1_60
  have s5_16 : step (col 60) (col 83) + (-step (col 70) (col 83)) = (-step (col 20) (col 60)) + step (col 20) (col 70) := by
    simpa only [reverseStep _ _ e70_83, reverseStep _ _ e20_60] using squareStep _ _ _ _ e60_83 e70_83.symm e20_60.symm e20_70
  have s5_18 : (-step (col 9) (col 70)) + (-step (col 2) (col 9)) = step (col 70) (col 80) + (-step (col 2) (col 80)) := by
    simpa only [reverseStep _ _ e9_70, reverseStep _ _ e2_9, reverseStep _ _ e2_80] using squareStep _ _ _ _ e9_70.symm e2_9.symm e70_80 e2_80.symm
  have s5_20 : step (col 2) (col 37) + step (col 37) (col 82) = step (col 2) (col 77) + step (col 77) (col 82) := by
    exact squareStep _ _ _ _ e2_37 e37_82 e2_77 e77_82
  have s6_1 : (-step (col 67) (col 71)) + (-step (col 27) (col 67)) = (-step (col 8) (col 71)) + step (col 8) (col 27) := by
    simpa only [reverseStep _ _ e67_71, reverseStep _ _ e27_67, reverseStep _ _ e8_71] using squareStep _ _ _ _ e67_71.symm e27_67.symm e8_71.symm e8_27
  have s6_3 : step (col 27) (col 44) + step (col 44) (col 74) = (-step (col 8) (col 27)) + step (col 8) (col 74) := by
    simpa only [reverseStep _ _ e8_27] using squareStep _ _ _ _ e27_44 e44_74 e8_27.symm e8_74
  have s6_5 : (-step (col 23) (col 74)) + (-step (col 13) (col 23)) = (-step (col 8) (col 74)) + step (col 8) (col 13) := by
    simpa only [reverseStep _ _ e23_74, reverseStep _ _ e13_23, reverseStep _ _ e8_74] using squareStep _ _ _ _ e23_74.symm e13_23.symm e8_74.symm e8_13
  have s6_7 : step (col 13) (col 17) + (-step (col 7) (col 17)) = (-step (col 8) (col 13)) + (-step (col 7) (col 8)) := by
    simpa only [reverseStep _ _ e7_17, reverseStep _ _ e8_13, reverseStep _ _ e7_8] using squareStep _ _ _ _ e13_17 e7_17.symm e8_13.symm e7_8.symm
  have s6_9 : (-step (col 4) (col 7)) + step (col 4) (col 66) = step (col 7) (col 8) + step (col 8) (col 66) := by
    simpa only [reverseStep _ _ e4_7] using squareStep _ _ _ _ e4_7.symm e4_66 e7_8 e8_66
  have s6_11 : (-step (col 35) (col 66)) + step (col 35) (col 49) = (-step (col 8) (col 66)) + step (col 8) (col 49) := by
    simpa only [reverseStep _ _ e35_66, reverseStep _ _ e8_66] using squareStep _ _ _ _ e35_66.symm e35_49 e8_66.symm e8_49
  have s6_13 : step (col 49) (col 68) + (-step (col 1) (col 68)) = (-step (col 8) (col 49)) + (-step (col 1) (col 8)) := by
    simpa only [reverseStep _ _ e1_68, reverseStep _ _ e8_49, reverseStep _ _ e1_8] using squareStep _ _ _ _ e49_68 e1_68.symm e8_49.symm e1_8.symm
  have s6_15 : step (col 1) (col 60) + (-step (col 20) (col 60)) = step (col 1) (col 8) + step (col 8) (col 20) := by
    simpa only [reverseStep _ _ e20_60] using squareStep _ _ _ _ e1_60 e20_60.symm e1_8 e8_20
  have s6_17 : step (col 20) (col 70) + step (col 70) (col 80) = (-step (col 8) (col 20)) + step (col 8) (col 80) := by
    simpa only [reverseStep _ _ e8_20] using squareStep _ _ _ _ e20_70 e70_80 e8_20.symm e8_80
  have s6_19 : (-step (col 2) (col 80)) + step (col 2) (col 77) = (-step (col 8) (col 80)) + step (col 8) (col 77) := by
    simpa only [reverseStep _ _ e2_80, reverseStep _ _ e8_80] using squareStep _ _ _ _ e2_80.symm e2_77 e8_80.symm e8_77
  have s6_21 : step (col 77) (col 82) + (-step (col 71) (col 82)) = (-step (col 8) (col 77)) + step (col 8) (col 71) := by
    simpa only [reverseStep _ _ e71_82, reverseStep _ _ e8_77] using squareStep _ _ _ _ e77_82 e71_82.symm e8_77.symm e8_71
  have cancel : 2 * (step (col 5) (col 22) + step (col 22) (col 76) + (-step (col 15) (col 76)) + (-step (col 10) (col 15)) + step (col 10) (col 46) + step (col 46) (col 72) + (-step (col 14) (col 72)) + step (col 14) (col 89) + (-step (col 62) (col 89)) + (-step (col 52) (col 62)) + (-step (col 5) (col 52))) = 0 := by
    linear_combination s1_0 + s1_2 + s1_4 + s1_6 + s1_8 + s1_10 + s1_12 + s1_14 + s1_16 + s1_18 + s1_20 + s2_1 + s2_3 + s2_5 + s2_7 + s2_9 + s2_11 + s2_13 + s2_15 + s2_17 + s2_19 + s2_21 + s3_0 + s3_2 + s3_4 + s3_6 + s3_8 + s3_10 + s3_12 + s3_14 + s3_16 + s3_18 + s3_20 + s4_1 + s4_3 + s4_5 + s4_7 + s4_9 + s4_11 + s4_13 + s4_15 + s4_17 + s4_19 + s4_21 + s5_0 + s5_2 + s5_4 + s5_6 + s5_8 + s5_10 + s5_12 + s5_14 + s5_16 + s5_18 + s5_20 + s6_1 + s6_3 + s6_5 + s6_7 + s6_9 + s6_11 + s6_13 + s6_15 + s6_17 + s6_19 + s6_21
  have odd0 := oddStep (col 5) (col 22)
  have odd1 := oddStep (col 22) (col 76)
  have odd2 := oddStep (col 15) (col 76)
  have odd3 := oddStep (col 10) (col 15)
  have odd4 := oddStep (col 10) (col 46)
  have odd5 := oddStep (col 46) (col 72)
  have odd6 := oddStep (col 14) (col 72)
  have odd7 := oddStep (col 14) (col 89)
  have odd8 := oddStep (col 62) (col 89)
  have odd9 := oddStep (col 52) (col 62)
  have odd10 := oddStep (col 5) (col 52)
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block101 (original : Nat → Fin 3)
    (e19_51 : original 19 ≠ original 51)
    (e19_57 : original 19 ≠ original 57)
    (e19_58 : original 19 ≠ original 58)
    (e19_64 : original 19 ≠ original 64)
    (e26_54 : original 26 ≠ original 54)
    (e26_57 : original 26 ≠ original 57)
    (e26_58 : original 26 ≠ original 58)
    (e26_78 : original 26 ≠ original 78)
    (e51_54 : original 51 ≠ original 54)
    (e51_78 : original 51 ≠ original 78)
    (e51_85 : original 51 ≠ original 85)
    (e54_60 : original 54 ≠ original 60)
    (e54_61 : original 54 ≠ original 61)
    (e55_58 : original 55 ≠ original 58)
    (e55_60 : original 55 ≠ original 60)
    (e55_64 : original 55 ≠ original 64)
    (e55_85 : original 55 ≠ original 85)
    (e57_60 : original 57 ≠ original 60)
    (e57_85 : original 57 ≠ original 85)
    (e58_81 : original 58 ≠ original 81)
    (e60_81 : original 60 ≠ original 81)
    (e61_64 : original 61 ≠ original 64)
    (e61_81 : original 61 ≠ original 81)
    (e61_85 : original 61 ≠ original 85)
    (e64_78 : original 64 ≠ original 78)
    (e78_81 : original 78 ≠ original 81)
    : False := by
  have anchors : original 19 ≠ original 51 := e19_51
  let col := fun v => relabel (original 19) (original 51) (original v)
  have edge1 : col 19 ≠ col 57 := separates _ _ anchors _ _ (e19_57)
  have edge2 : col 19 ≠ col 58 := separates _ _ anchors _ _ (e19_58)
  have edge3 : col 19 ≠ col 64 := separates _ _ anchors _ _ (e19_64)
  have edge4 : col 26 ≠ col 54 := separates _ _ anchors _ _ (e26_54)
  have edge5 : col 26 ≠ col 57 := separates _ _ anchors _ _ (e26_57)
  have edge6 : col 26 ≠ col 58 := separates _ _ anchors _ _ (e26_58)
  have edge7 : col 26 ≠ col 78 := separates _ _ anchors _ _ (e26_78)
  have edge8 : col 51 ≠ col 54 := separates _ _ anchors _ _ (e51_54)
  have edge9 : col 51 ≠ col 78 := separates _ _ anchors _ _ (e51_78)
  have edge10 : col 51 ≠ col 85 := separates _ _ anchors _ _ (e51_85)
  have edge11 : col 54 ≠ col 60 := separates _ _ anchors _ _ (e54_60)
  have edge12 : col 54 ≠ col 61 := separates _ _ anchors _ _ (e54_61)
  have edge13 : col 55 ≠ col 58 := separates _ _ anchors _ _ (e55_58)
  have edge14 : col 55 ≠ col 60 := separates _ _ anchors _ _ (e55_60)
  have edge15 : col 55 ≠ col 64 := separates _ _ anchors _ _ (e55_64)
  have edge16 : col 55 ≠ col 85 := separates _ _ anchors _ _ (e55_85)
  have edge17 : col 57 ≠ col 60 := separates _ _ anchors _ _ (e57_60)
  have edge18 : col 57 ≠ col 85 := separates _ _ anchors _ _ (e57_85)
  have edge19 : col 58 ≠ col 81 := separates _ _ anchors _ _ (e58_81)
  have edge20 : col 60 ≠ col 81 := separates _ _ anchors _ _ (e60_81)
  have edge21 : col 61 ≠ col 64 := separates _ _ anchors _ _ (e61_64)
  have edge22 : col 61 ≠ col 81 := separates _ _ anchors _ _ (e61_81)
  have edge23 : col 61 ≠ col 85 := separates _ _ anchors _ _ (e61_85)
  have edge24 : col 64 ≠ col 78 := separates _ _ anchors _ _ (e64_78)
  have edge25 : col 78 ≠ col 81 := separates _ _ anchors _ _ (e78_81)
  have clause27 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := hasColor (col 26)
  have clause55 : col 54 ≠ 0 → col 54 ≠ 1 → col 54 ≠ 2 → False := hasColor (col 54)
  have clause56 : col 55 ≠ 0 → col 55 ≠ 1 → col 55 ≠ 2 → False := hasColor (col 55)
  have clause58 : col 57 ≠ 0 → col 57 ≠ 1 → col 57 ≠ 2 → False := hasColor (col 57)
  have clause59 : col 58 ≠ 0 → col 58 ≠ 1 → col 58 ≠ 2 → False := hasColor (col 58)
  have clause61 : col 60 ≠ 0 → col 60 ≠ 1 → col 60 ≠ 2 → False := hasColor (col 60)
  have clause62 : col 61 ≠ 0 → col 61 ≠ 1 → col 61 ≠ 2 → False := hasColor (col 61)
  have clause65 : col 64 ≠ 0 → col 64 ≠ 1 → col 64 ≠ 2 → False := hasColor (col 64)
  have clause79 : col 78 ≠ 0 → col 78 ≠ 1 → col 78 ≠ 2 → False := hasColor (col 78)
  have clause82 : col 81 ≠ 0 → col 81 ≠ 1 → col 81 ≠ 2 → False := hasColor (col 81)
  have clause86 : col 85 ≠ 0 → col 85 ≠ 1 → col 85 ≠ 2 → False := hasColor (col 85)
  have clause90 : col 19 = 0 → col 57 = 0 → False := fun h1 h2 => edge1 (h1.trans h2.symm)
  have clause93 : col 19 = 0 → col 58 = 0 → False := fun h1 h2 => edge2 (h1.trans h2.symm)
  have clause96 : col 19 = 0 → col 64 = 0 → False := fun h1 h2 => edge3 (h1.trans h2.symm)
  have clause99 : col 26 = 0 → col 54 = 0 → False := fun h1 h2 => edge4 (h1.trans h2.symm)
  have clause103 : col 26 = 1 → col 57 = 1 → False := fun h1 h2 => edge5 (h1.trans h2.symm)
  have clause106 : col 26 = 1 → col 58 = 1 → False := fun h1 h2 => edge6 (h1.trans h2.symm)
  have clause107 : col 26 = 2 → col 58 = 2 → False := fun h1 h2 => edge6 (h1.trans h2.symm)
  have clause108 : col 26 = 0 → col 78 = 0 → False := fun h1 h2 => edge7 (h1.trans h2.symm)
  have clause110 : col 26 = 2 → col 78 = 2 → False := fun h1 h2 => edge7 (h1.trans h2.symm)
  have clause112 : col 51 = 1 → col 54 = 1 → False := fun h1 h2 => edge8 (h1.trans h2.symm)
  have clause115 : col 51 = 1 → col 78 = 1 → False := fun h1 h2 => edge9 (h1.trans h2.symm)
  have clause118 : col 51 = 1 → col 85 = 1 → False := fun h1 h2 => edge10 (h1.trans h2.symm)
  have clause122 : col 54 = 2 → col 60 = 2 → False := fun h1 h2 => edge11 (h1.trans h2.symm)
  have clause123 : col 54 = 0 → col 61 = 0 → False := fun h1 h2 => edge12 (h1.trans h2.symm)
  have clause125 : col 54 = 2 → col 61 = 2 → False := fun h1 h2 => edge12 (h1.trans h2.symm)
  have clause127 : col 55 = 1 → col 58 = 1 → False := fun h1 h2 => edge13 (h1.trans h2.symm)
  have clause128 : col 55 = 2 → col 58 = 2 → False := fun h1 h2 => edge13 (h1.trans h2.symm)
  have clause129 : col 55 = 0 → col 60 = 0 → False := fun h1 h2 => edge14 (h1.trans h2.symm)
  have clause133 : col 55 = 1 → col 64 = 1 → False := fun h1 h2 => edge15 (h1.trans h2.symm)
  have clause134 : col 55 = 2 → col 64 = 2 → False := fun h1 h2 => edge15 (h1.trans h2.symm)
  have clause135 : col 55 = 0 → col 85 = 0 → False := fun h1 h2 => edge16 (h1.trans h2.symm)
  have clause137 : col 55 = 2 → col 85 = 2 → False := fun h1 h2 => edge16 (h1.trans h2.symm)
  have clause139 : col 57 = 1 → col 60 = 1 → False := fun h1 h2 => edge17 (h1.trans h2.symm)
  have clause143 : col 57 = 2 → col 85 = 2 → False := fun h1 h2 => edge18 (h1.trans h2.symm)
  have clause145 : col 58 = 1 → col 81 = 1 → False := fun h1 h2 => edge19 (h1.trans h2.symm)
  have clause146 : col 58 = 2 → col 81 = 2 → False := fun h1 h2 => edge19 (h1.trans h2.symm)
  have clause149 : col 60 = 2 → col 81 = 2 → False := fun h1 h2 => edge20 (h1.trans h2.symm)
  have clause151 : col 61 = 1 → col 64 = 1 → False := fun h1 h2 => edge21 (h1.trans h2.symm)
  have clause152 : col 61 = 2 → col 64 = 2 → False := fun h1 h2 => edge21 (h1.trans h2.symm)
  have clause154 : col 61 = 1 → col 81 = 1 → False := fun h1 h2 => edge22 (h1.trans h2.symm)
  have clause155 : col 61 = 2 → col 81 = 2 → False := fun h1 h2 => edge22 (h1.trans h2.symm)
  have clause156 : col 61 = 0 → col 85 = 0 → False := fun h1 h2 => edge23 (h1.trans h2.symm)
  have clause158 : col 61 = 2 → col 85 = 2 → False := fun h1 h2 => edge23 (h1.trans h2.symm)
  have clause161 : col 64 = 2 → col 78 = 2 → False := fun h1 h2 => edge24 (h1.trans h2.symm)
  have clause162 : col 78 = 0 → col 81 = 0 → False := fun h1 h2 => edge25 (h1.trans h2.symm)
  have clause165 : col 19 ≠ 0 → False := fun h => h (by simp [col, relabel])
  have clause166 : col 51 ≠ 1 → False := fun h => h (by simp [col, relabel, Ne.symm anchors])
  have clause168 : col 57 = 0 → False := by
    intro h0
    have v0 : col 19 = 0 := Classical.byContradiction (fun h => clause165 h)
    exact clause90 v0 h0
  have clause169 : col 58 = 0 → False := by
    intro h0
    have v0 : col 19 = 0 := Classical.byContradiction (fun h => clause165 h)
    exact clause93 v0 h0
  have clause170 : col 64 = 0 → False := by
    intro h0
    have v0 : col 19 = 0 := Classical.byContradiction (fun h => clause165 h)
    exact clause96 v0 h0
  have clause172 : col 54 = 1 → False := by
    intro h0
    have v0 : col 51 = 1 := Classical.byContradiction (fun h => clause166 h)
    exact clause112 v0 h0
  have clause173 : col 78 = 1 → False := by
    intro h0
    have v0 : col 51 = 1 := Classical.byContradiction (fun h => clause166 h)
    exact clause115 v0 h0
  have clause174 : col 85 = 1 → False := by
    intro h0
    have v0 : col 51 = 1 := Classical.byContradiction (fun h => clause166 h)
    exact clause118 v0 h0
  have clause175 : col 55 = 1 → col 26 ≠ 1 → False := by
    intro h0 h1
    have v0 : col 58 ≠ 0 := fun h => clause169 h
    have v1 : col 64 ≠ 0 := fun h => clause170 h
    have v2 : col 78 ≠ 1 := fun h => clause173 h
    have v3 : col 58 ≠ 1 := fun h => clause127 h0 h
    have v4 : col 64 ≠ 1 := fun h => clause133 h0 h
    have v5 : col 58 = 2 := Classical.byContradiction (fun h => clause59 v0 v3 h)
    have v6 : col 64 = 2 := Classical.byContradiction (fun h => clause65 v1 v4 h)
    have v7 : col 26 ≠ 2 := fun h => clause107 h v5
    have v8 : col 78 ≠ 2 := fun h => clause161 v6 h
    have v9 : col 26 = 0 := Classical.byContradiction (fun h => clause27 h h1 v7)
    have v10 : col 78 = 0 := Classical.byContradiction (fun h => clause79 h v2 v8)
    exact clause108 v9 v10
  have clause176 : col 85 = 2 → False := by
    intro h0
    have v0 : col 57 ≠ 0 := fun h => clause168 h
    have v1 : col 54 ≠ 1 := fun h => clause172 h
    have v2 : col 78 ≠ 1 := fun h => clause173 h
    have v3 : col 55 ≠ 2 := fun h => clause137 h h0
    have v4 : col 57 ≠ 2 := fun h => clause143 h h0
    have v5 : col 61 ≠ 2 := fun h => clause158 h h0
    have v6 : col 57 = 1 := Classical.byContradiction (fun h => clause58 v0 h v4)
    have v7 : col 26 ≠ 1 := fun h => clause103 h v6
    have v8 : col 60 ≠ 1 := fun h => clause139 v6 h
    have v9 : col 55 ≠ 1 := fun h => clause175 h v7
    have v10 : col 55 = 0 := Classical.byContradiction (fun h => clause56 h v9 v3)
    have v11 : col 60 ≠ 0 := fun h => clause129 v10 h
    have v12 : col 60 = 2 := Classical.byContradiction (fun h => clause61 v11 v8 h)
    have v13 : col 54 ≠ 2 := fun h => clause122 h v12
    have v14 : col 81 ≠ 2 := fun h => clause149 v12 h
    have v15 : col 54 = 0 := Classical.byContradiction (fun h => clause55 h v1 v13)
    have v16 : col 26 ≠ 0 := fun h => clause99 h v15
    have v17 : col 61 ≠ 0 := fun h => clause123 v15 h
    have v18 : col 26 = 2 := Classical.byContradiction (fun h => clause27 v16 v7 h)
    have v19 : col 61 = 1 := Classical.byContradiction (fun h => clause62 v17 h v5)
    have v20 : col 78 ≠ 2 := fun h => clause110 v18 h
    have v21 : col 81 ≠ 1 := fun h => clause154 v19 h
    have v22 : col 78 = 0 := Classical.byContradiction (fun h => clause79 h v2 v20)
    have v23 : col 81 = 0 := Classical.byContradiction (fun h => clause82 h v21 v14)
    exact clause162 v22 v23
  have clause177 : col 85 ≠ 0 → False := by
    intro h0
    have v0 : col 85 ≠ 2 := fun h => clause176 h
    have v1 : col 85 ≠ 1 := fun h => clause174 h
    exact clause86 h0 v1 v0
  have clause178 : col 55 = 0 → False := by
    intro h0
    have v0 : col 85 = 0 := Classical.byContradiction (fun h => clause177 h)
    exact clause135 h0 v0
  have clause179 : col 61 = 0 → False := by
    intro h0
    have v0 : col 85 = 0 := Classical.byContradiction (fun h => clause177 h)
    exact clause156 h0 v0
  have clause180 : col 64 = 2 → col 81 ≠ 0 → False := by
    intro h0 h1
    have v0 : col 55 ≠ 0 := fun h => clause178 h
    have v1 : col 61 ≠ 0 := fun h => clause179 h
    have v2 : col 58 ≠ 0 := fun h => clause169 h
    have v3 : col 55 ≠ 2 := fun h => clause134 h h0
    have v4 : col 61 ≠ 2 := fun h => clause152 h h0
    have v5 : col 55 = 1 := Classical.byContradiction (fun h => clause56 v0 h v3)
    have v6 : col 61 = 1 := Classical.byContradiction (fun h => clause62 v1 h v4)
    have v7 : col 58 ≠ 1 := fun h => clause127 v5 h
    have v8 : col 81 ≠ 1 := fun h => clause154 v6 h
    have v9 : col 58 = 2 := Classical.byContradiction (fun h => clause59 v2 v7 h)
    have v10 : col 81 = 2 := Classical.byContradiction (fun h => clause82 h1 v8 h)
    exact clause146 v9 v10
  have clause181 : col 81 ≠ 0 → False := by
    intro h0
    have v0 : col 64 ≠ 0 := fun h => clause170 h
    have v1 : col 55 ≠ 0 := fun h => clause178 h
    have v2 : col 61 ≠ 0 := fun h => clause179 h
    have v3 : col 58 ≠ 0 := fun h => clause169 h
    have v4 : col 64 ≠ 2 := fun h => clause180 h h0
    have v5 : col 64 = 1 := Classical.byContradiction (fun h => clause65 v0 h v4)
    have v6 : col 55 ≠ 1 := fun h => clause133 h v5
    have v7 : col 61 ≠ 1 := fun h => clause151 h v5
    have v8 : col 55 = 2 := Classical.byContradiction (fun h => clause56 v1 v6 h)
    have v9 : col 61 = 2 := Classical.byContradiction (fun h => clause62 v2 v7 h)
    have v10 : col 58 ≠ 2 := fun h => clause128 v8 h
    have v11 : col 81 ≠ 2 := fun h => clause155 v9 h
    have v12 : col 58 = 1 := Classical.byContradiction (fun h => clause59 v3 h v10)
    have v13 : col 81 = 1 := Classical.byContradiction (fun h => clause82 h0 h v11)
    exact clause145 v12 v13
  have clause183 : col 78 = 0 → False := by
    intro h0
    have v0 : col 81 = 0 := Classical.byContradiction (fun h => clause181 h)
    exact clause162 h0 v0
  have clause184 : col 78 ≠ 2 → False := by
    intro h0
    have v0 : col 78 ≠ 0 := fun h => clause183 h
    have v1 : col 78 ≠ 1 := fun h => clause173 h
    exact clause79 v0 v1 h0
  have clause185 : col 26 = 2 → False := by
    intro h0
    have v0 : col 78 = 2 := Classical.byContradiction (fun h => clause184 h)
    exact clause110 h0 v0
  have clause187 : col 64 = 2 → False := by
    intro h0
    have v0 : col 78 = 2 := Classical.byContradiction (fun h => clause184 h)
    exact clause161 h0 v0
  have clause189 : col 64 ≠ 1 → False := by
    intro h0
    have v0 : col 64 ≠ 2 := fun h => clause187 h
    have v1 : col 64 ≠ 0 := fun h => clause170 h
    exact clause65 v1 h0 v0
  have clause190 : col 55 = 1 → False := by
    intro h0
    have v0 : col 64 = 1 := Classical.byContradiction (fun h => clause189 h)
    exact clause133 h0 v0
  have clause191 : col 61 = 1 → False := by
    intro h0
    have v0 : col 64 = 1 := Classical.byContradiction (fun h => clause189 h)
    exact clause151 h0 v0
  have clause192 : col 55 ≠ 2 → False := by
    intro h0
    have v0 : col 55 ≠ 1 := fun h => clause190 h
    have v1 : col 55 ≠ 0 := fun h => clause178 h
    exact clause56 v1 v0 h0
  have clause193 : col 61 ≠ 2 → False := by
    intro h0
    have v0 : col 61 ≠ 1 := fun h => clause191 h
    have v1 : col 61 ≠ 0 := fun h => clause179 h
    exact clause62 v1 v0 h0
  have clause194 : col 58 = 2 → False := by
    intro h0
    have v0 : col 55 = 2 := Classical.byContradiction (fun h => clause192 h)
    exact clause128 v0 h0
  have clause196 : col 54 = 2 → False := by
    intro h0
    have v0 : col 61 = 2 := Classical.byContradiction (fun h => clause193 h)
    exact clause125 h0 v0
  have clause197 : col 58 ≠ 1 → False := by
    intro h0
    have v0 : col 58 ≠ 2 := fun h => clause194 h
    have v1 : col 58 ≠ 0 := fun h => clause169 h
    exact clause59 v1 h0 v0
  have clause199 : col 54 ≠ 0 → False := by
    intro h0
    have v0 : col 54 ≠ 2 := fun h => clause196 h
    have v1 : col 54 ≠ 1 := fun h => clause172 h
    exact clause55 h0 v1 v0
  have clause200 : col 26 = 1 → False := by
    intro h0
    have v0 : col 58 = 1 := Classical.byContradiction (fun h => clause197 h)
    exact clause106 h0 v0
  have clause203 : col 26 = 0 → False := by
    intro h0
    have v0 : col 54 = 0 := Classical.byContradiction (fun h => clause199 h)
    exact clause99 h0 v0
  have v0 : col 26 ≠ 1 := fun h => clause200 h
  have v1 : col 26 ≠ 0 := fun h => clause203 h
  have v2 : col 26 ≠ 2 := fun h => clause185 h
  exact clause27 v1 v0 v2

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block10 (col : Nat → Fin 3)
    (e0_5 : col 0 ≠ col 5)
    (e0_24 : col 0 ≠ col 24)
    (e0_62 : col 0 ≠ col 62)
    (e0_88 : col 0 ≠ col 88)
    (e1_8 : col 1 ≠ col 8)
    (e1_57 : col 1 ≠ col 57)
    (e1_68 : col 1 ≠ col 68)
    (e2_9 : col 2 ≠ col 9)
    (e2_37 : col 2 ≠ col 37)
    (e2_77 : col 2 ≠ col 77)
    (e2_80 : col 2 ≠ col 80)
    (e4_7 : col 4 ≠ col 7)
    (e4_11 : col 4 ≠ col 11)
    (e4_39 : col 4 ≠ col 39)
    (e4_66 : col 4 ≠ col 66)
    (e5_22 : col 5 ≠ col 22)
    (e5_38 : col 5 ≠ col 38)
    (e5_52 : col 5 ≠ col 52)
    (e7_8 : col 7 ≠ col 8)
    (e7_17 : col 7 ≠ col 17)
    (e8_13 : col 8 ≠ col 13)
    (e8_20 : col 8 ≠ col 20)
    (e8_27 : col 8 ≠ col 27)
    (e8_49 : col 8 ≠ col 49)
    (e8_66 : col 8 ≠ col 66)
    (e8_71 : col 8 ≠ col 71)
    (e8_74 : col 8 ≠ col 74)
    (e8_77 : col 8 ≠ col 77)
    (e8_80 : col 8 ≠ col 80)
    (e9_34 : col 9 ≠ col 34)
    (e9_42 : col 9 ≠ col 42)
    (e9_70 : col 9 ≠ col 70)
    (e10_15 : col 10 ≠ col 15)
    (e10_30 : col 10 ≠ col 30)
    (e10_46 : col 10 ≠ col 46)
    (e10_86 : col 10 ≠ col 86)
    (e11_17 : col 11 ≠ col 17)
    (e11_29 : col 11 ≠ col 29)
    (e11_88 : col 11 ≠ col 88)
    (e12_15 : col 12 ≠ col 15)
    (e12_22 : col 12 ≠ col 22)
    (e12_59 : col 12 ≠ col 59)
    (e12_79 : col 12 ≠ col 79)
    (e13_17 : col 13 ≠ col 17)
    (e13_23 : col 13 ≠ col 23)
    (e14_47 : col 14 ≠ col 47)
    (e14_50 : col 14 ≠ col 50)
    (e14_72 : col 14 ≠ col 72)
    (e14_89 : col 14 ≠ col 89)
    (e15_45 : col 15 ≠ col 45)
    (e15_76 : col 15 ≠ col 76)
    (e17_21 : col 17 ≠ col 21)
    (e19_51 : col 19 ≠ col 51)
    (e19_57 : col 19 ≠ col 57)
    (e19_58 : col 19 ≠ col 58)
    (e19_64 : col 19 ≠ col 64)
    (e20_60 : col 20 ≠ col 60)
    (e20_70 : col 20 ≠ col 70)
    (e21_23 : col 21 ≠ col 23)
    (e21_29 : col 21 ≠ col 29)
    (e21_48 : col 21 ≠ col 48)
    (e22_32 : col 22 ≠ col 32)
    (e22_76 : col 22 ≠ col 76)
    (e23_25 : col 23 ≠ col 25)
    (e23_74 : col 23 ≠ col 74)
    (e24_36 : col 24 ≠ col 36)
    (e24_38 : col 24 ≠ col 38)
    (e24_39 : col 24 ≠ col 39)
    (e25_44 : col 25 ≠ col 44)
    (e25_48 : col 25 ≠ col 48)
    (e25_79 : col 25 ≠ col 79)
    (e26_54 : col 26 ≠ col 54)
    (e26_57 : col 26 ≠ col 57)
    (e26_58 : col 26 ≠ col 58)
    (e26_78 : col 26 ≠ col 78)
    (e27_44 : col 27 ≠ col 44)
    (e27_67 : col 27 ≠ col 67)
    (e28_43 : col 28 ≠ col 43)
    (e28_60 : col 28 ≠ col 60)
    (e28_68 : col 28 ≠ col 68)
    (e28_73 : col 28 ≠ col 73)
    (e29_47 : col 29 ≠ col 47)
    (e29_50 : col 29 ≠ col 50)
    (e30_34 : col 30 ≠ col 34)
    (e30_72 : col 30 ≠ col 72)
    (e30_73 : col 30 ≠ col 73)
    (e32_52 : col 32 ≠ col 52)
    (e32_59 : col 32 ≠ col 59)
    (e32_63 : col 32 ≠ col 63)
    (e34_69 : col 34 ≠ col 69)
    (e34_83 : col 34 ≠ col 83)
    (e35_36 : col 35 ≠ col 36)
    (e35_39 : col 35 ≠ col 39)
    (e35_49 : col 35 ≠ col 49)
    (e35_66 : col 35 ≠ col 66)
    (e36_43 : col 36 ≠ col 43)
    (e36_68 : col 36 ≠ col 68)
    (e37_42 : col 37 ≠ col 42)
    (e37_63 : col 37 ≠ col 63)
    (e37_82 : col 37 ≠ col 82)
    (e38_43 : col 38 ≠ col 43)
    (e38_76 : col 38 ≠ col 76)
    (e39_88 : col 39 ≠ col 88)
    (e42_69 : col 42 ≠ col 69)
    (e42_90 : col 42 ≠ col 90)
    (e43_86 : col 43 ≠ col 86)
    (e44_74 : col 44 ≠ col 74)
    (e44_75 : col 44 ≠ col 75)
    (e45_46 : col 45 ≠ col 46)
    (e45_48 : col 45 ≠ col 48)
    (e45_79 : col 45 ≠ col 79)
    (e46_47 : col 46 ≠ col 47)
    (e46_72 : col 46 ≠ col 72)
    (e47_48 : col 47 ≠ col 48)
    (e49_68 : col 49 ≠ col 68)
    (e50_62 : col 50 ≠ col 62)
    (e50_88 : col 50 ≠ col 88)
    (e51_54 : col 51 ≠ col 54)
    (e51_78 : col 51 ≠ col 78)
    (e51_85 : col 51 ≠ col 85)
    (e52_62 : col 52 ≠ col 62)
    (e52_90 : col 52 ≠ col 90)
    (e53_59 : col 53 ≠ col 59)
    (e53_63 : col 53 ≠ col 63)
    (e53_67 : col 53 ≠ col 67)
    (e53_82 : col 53 ≠ col 82)
    (e54_60 : col 54 ≠ col 60)
    (e54_61 : col 54 ≠ col 61)
    (e55_58 : col 55 ≠ col 58)
    (e55_60 : col 55 ≠ col 60)
    (e55_64 : col 55 ≠ col 64)
    (e55_85 : col 55 ≠ col 85)
    (e57_85 : col 57 ≠ col 85)
    (e58_81 : col 58 ≠ col 81)
    (e59_75 : col 59 ≠ col 75)
    (e60_81 : col 60 ≠ col 81)
    (e60_83 : col 60 ≠ col 83)
    (e61_64 : col 61 ≠ col 64)
    (e61_81 : col 61 ≠ col 81)
    (e61_85 : col 61 ≠ col 85)
    (e62_89 : col 62 ≠ col 89)
    (e63_90 : col 63 ≠ col 90)
    (e64_78 : col 64 ≠ col 78)
    (e67_71 : col 67 ≠ col 71)
    (e67_75 : col 67 ≠ col 75)
    (e69_72 : col 69 ≠ col 72)
    (e69_89 : col 69 ≠ col 89)
    (e70_80 : col 70 ≠ col 80)
    (e70_83 : col 70 ≠ col 83)
    (e71_82 : col 71 ≠ col 82)
    (e73_83 : col 73 ≠ col 83)
    (e73_86 : col 73 ≠ col 86)
    (e75_79 : col 75 ≠ col 79)
    (e76_86 : col 76 ≠ col 86)
    (e77_82 : col 77 ≠ col 82)
    (e78_81 : col 78 ≠ col 81)
    (e89_90 : col 89 ≠ col 90)
    : False := by
  have eq1 : col 1 = col 60 := by
    by_contra e1_60
    exact block100 col e0_5 e0_24 e0_62 e0_88 e1_8 e1_60 e1_68 e2_9 e2_37 e2_77 e2_80 e4_7 e4_11 e4_39 e4_66 e5_22 e5_38 e5_52 e7_8 e7_17 e8_13 e8_20 e8_27 e8_49 e8_66 e8_71 e8_74 e8_77 e8_80 e9_34 e9_42 e9_70 e10_15 e10_30 e10_46 e10_86 e11_17 e11_29 e11_88 e12_15 e12_22 e12_59 e12_79 e13_17 e13_23 e14_47 e14_50 e14_72 e14_89 e15_45 e15_76 e17_21 e20_60 e20_70 e21_23 e21_29 e21_48 e22_32 e22_76 e23_25 e23_74 e24_36 e24_38 e24_39 e25_44 e25_48 e25_79 e27_44 e27_67 e28_43 e28_60 e28_68 e28_73 e29_47 e29_50 e30_34 e30_72 e30_73 e32_52 e32_59 e32_63 e34_69 e34_83 e35_36 e35_39 e35_49 e35_66 e36_43 e36_68 e37_42 e37_63 e37_82 e38_43 e38_76 e39_88 e42_69 e42_90 e43_86 e44_74 e44_75 e45_46 e45_48 e45_79 e46_47 e46_72 e47_48 e49_68 e50_62 e50_88 e52_62 e52_90 e53_59 e53_63 e53_67 e53_82 e59_75 e60_83 e62_89 e63_90 e67_71 e67_75 e69_72 e69_89 e70_80 e70_83 e71_82 e73_83 e73_86 e75_79 e76_86 e77_82 e89_90
  have eq57 : col 57 = col 60 := by
    by_contra e57_60
    exact block101 col e19_51 e19_57 e19_58 e19_64 e26_54 e26_57 e26_58 e26_78 e51_54 e51_78 e51_85 e54_60 e54_61 e55_58 e55_60 e55_64 e55_85 e57_60 e57_85 e58_81 e60_81 e61_64 e61_81 e61_85 e64_78 e78_81
  exact e1_57 (eq1.trans eq57.symm)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block11 (original : Nat → Fin 3)
    (e3_16 : original 3 ≠ original 16)
    (e3_18 : original 3 ≠ original 18)
    (e3_40 : original 3 ≠ original 40)
    (e3_56 : original 3 ≠ original 56)
    (e6_31 : original 6 ≠ original 31)
    (e6_33 : original 6 ≠ original 33)
    (e6_41 : original 6 ≠ original 41)
    (e6_56 : original 6 ≠ original 56)
    (e16_31 : original 16 ≠ original 31)
    (e16_41 : original 16 ≠ original 41)
    (e16_65 : original 16 ≠ original 65)
    (e18_33 : original 18 ≠ original 33)
    (e18_84 : original 18 ≠ original 84)
    (e18_87 : original 18 ≠ original 87)
    (e22_33 : original 22 ≠ original 33)
    (e22_40 : original 22 ≠ original 40)
    (e22_41 : original 22 ≠ original 41)
    (e22_84 : original 22 ≠ original 84)
    (e31_40 : original 31 ≠ original 40)
    (e31_84 : original 31 ≠ original 84)
    (e33_65 : original 33 ≠ original 65)
    (e40_87 : original 40 ≠ original 87)
    (e41_87 : original 41 ≠ original 87)
    (e56_65 : original 56 ≠ original 65)
    (e56_84 : original 56 ≠ original 84)
    (e65_87 : original 65 ≠ original 87)
    : False := by
  have anchors : original 3 ≠ original 16 := e3_16
  let col := fun v => relabel (original 3) (original 16) (original v)
  have edge1 : col 3 ≠ col 18 := separates _ _ anchors _ _ (e3_18)
  have edge2 : col 3 ≠ col 40 := separates _ _ anchors _ _ (e3_40)
  have edge3 : col 3 ≠ col 56 := separates _ _ anchors _ _ (e3_56)
  have edge4 : col 6 ≠ col 31 := separates _ _ anchors _ _ (e6_31)
  have edge5 : col 6 ≠ col 33 := separates _ _ anchors _ _ (e6_33)
  have edge6 : col 6 ≠ col 41 := separates _ _ anchors _ _ (e6_41)
  have edge7 : col 6 ≠ col 56 := separates _ _ anchors _ _ (e6_56)
  have edge8 : col 16 ≠ col 31 := separates _ _ anchors _ _ (e16_31)
  have edge9 : col 16 ≠ col 41 := separates _ _ anchors _ _ (e16_41)
  have edge10 : col 16 ≠ col 65 := separates _ _ anchors _ _ (e16_65)
  have edge11 : col 18 ≠ col 33 := separates _ _ anchors _ _ (e18_33)
  have edge12 : col 18 ≠ col 84 := separates _ _ anchors _ _ (e18_84)
  have edge13 : col 18 ≠ col 87 := separates _ _ anchors _ _ (e18_87)
  have edge14 : col 22 ≠ col 33 := separates _ _ anchors _ _ (e22_33)
  have edge15 : col 22 ≠ col 40 := separates _ _ anchors _ _ (e22_40)
  have edge16 : col 22 ≠ col 41 := separates _ _ anchors _ _ (e22_41)
  have edge17 : col 22 ≠ col 84 := separates _ _ anchors _ _ (e22_84)
  have edge18 : col 31 ≠ col 40 := separates _ _ anchors _ _ (e31_40)
  have edge19 : col 31 ≠ col 84 := separates _ _ anchors _ _ (e31_84)
  have edge20 : col 33 ≠ col 65 := separates _ _ anchors _ _ (e33_65)
  have edge21 : col 40 ≠ col 87 := separates _ _ anchors _ _ (e40_87)
  have edge22 : col 41 ≠ col 87 := separates _ _ anchors _ _ (e41_87)
  have edge23 : col 56 ≠ col 65 := separates _ _ anchors _ _ (e56_65)
  have edge24 : col 56 ≠ col 84 := separates _ _ anchors _ _ (e56_84)
  have edge25 : col 65 ≠ col 87 := separates _ _ anchors _ _ (e65_87)
  have clause7 : col 6 ≠ 0 → col 6 ≠ 1 → col 6 ≠ 2 → False := hasColor (col 6)
  have clause19 : col 18 ≠ 0 → col 18 ≠ 1 → col 18 ≠ 2 → False := hasColor (col 18)
  have clause23 : col 22 ≠ 0 → col 22 ≠ 1 → col 22 ≠ 2 → False := hasColor (col 22)
  have clause32 : col 31 ≠ 0 → col 31 ≠ 1 → col 31 ≠ 2 → False := hasColor (col 31)
  have clause34 : col 33 ≠ 0 → col 33 ≠ 1 → col 33 ≠ 2 → False := hasColor (col 33)
  have clause41 : col 40 ≠ 0 → col 40 ≠ 1 → col 40 ≠ 2 → False := hasColor (col 40)
  have clause42 : col 41 ≠ 0 → col 41 ≠ 1 → col 41 ≠ 2 → False := hasColor (col 41)
  have clause57 : col 56 ≠ 0 → col 56 ≠ 1 → col 56 ≠ 2 → False := hasColor (col 56)
  have clause66 : col 65 ≠ 0 → col 65 ≠ 1 → col 65 ≠ 2 → False := hasColor (col 65)
  have clause85 : col 84 ≠ 0 → col 84 ≠ 1 → col 84 ≠ 2 → False := hasColor (col 84)
  have clause88 : col 87 ≠ 0 → col 87 ≠ 1 → col 87 ≠ 2 → False := hasColor (col 87)
  have clause92 : col 3 = 0 → col 18 = 0 → False := fun h1 h2 => edge1 (h1.trans h2.symm)
  have clause95 : col 3 = 0 → col 40 = 0 → False := fun h1 h2 => edge2 (h1.trans h2.symm)
  have clause98 : col 3 = 0 → col 56 = 0 → False := fun h1 h2 => edge3 (h1.trans h2.symm)
  have clause101 : col 6 = 0 → col 31 = 0 → False := fun h1 h2 => edge4 (h1.trans h2.symm)
  have clause104 : col 6 = 0 → col 33 = 0 → False := fun h1 h2 => edge5 (h1.trans h2.symm)
  have clause105 : col 6 = 1 → col 33 = 1 → False := fun h1 h2 => edge5 (h1.trans h2.symm)
  have clause109 : col 6 = 2 → col 41 = 2 → False := fun h1 h2 => edge6 (h1.trans h2.symm)
  have clause111 : col 6 = 1 → col 56 = 1 → False := fun h1 h2 => edge7 (h1.trans h2.symm)
  have clause112 : col 6 = 2 → col 56 = 2 → False := fun h1 h2 => edge7 (h1.trans h2.symm)
  have clause114 : col 16 = 1 → col 31 = 1 → False := fun h1 h2 => edge8 (h1.trans h2.symm)
  have clause117 : col 16 = 1 → col 41 = 1 → False := fun h1 h2 => edge9 (h1.trans h2.symm)
  have clause120 : col 16 = 1 → col 65 = 1 → False := fun h1 h2 => edge10 (h1.trans h2.symm)
  have clause123 : col 18 = 1 → col 33 = 1 → False := fun h1 h2 => edge11 (h1.trans h2.symm)
  have clause124 : col 18 = 2 → col 33 = 2 → False := fun h1 h2 => edge11 (h1.trans h2.symm)
  have clause127 : col 18 = 2 → col 84 = 2 → False := fun h1 h2 => edge12 (h1.trans h2.symm)
  have clause129 : col 18 = 1 → col 87 = 1 → False := fun h1 h2 => edge13 (h1.trans h2.symm)
  have clause130 : col 18 = 2 → col 87 = 2 → False := fun h1 h2 => edge13 (h1.trans h2.symm)
  have clause131 : col 22 = 0 → col 33 = 0 → False := fun h1 h2 => edge14 (h1.trans h2.symm)
  have clause132 : col 22 = 1 → col 33 = 1 → False := fun h1 h2 => edge14 (h1.trans h2.symm)
  have clause133 : col 22 = 2 → col 33 = 2 → False := fun h1 h2 => edge14 (h1.trans h2.symm)
  have clause135 : col 22 = 1 → col 40 = 1 → False := fun h1 h2 => edge15 (h1.trans h2.symm)
  have clause136 : col 22 = 2 → col 40 = 2 → False := fun h1 h2 => edge15 (h1.trans h2.symm)
  have clause137 : col 22 = 0 → col 41 = 0 → False := fun h1 h2 => edge16 (h1.trans h2.symm)
  have clause139 : col 22 = 2 → col 41 = 2 → False := fun h1 h2 => edge16 (h1.trans h2.symm)
  have clause140 : col 22 = 0 → col 84 = 0 → False := fun h1 h2 => edge17 (h1.trans h2.symm)
  have clause141 : col 22 = 1 → col 84 = 1 → False := fun h1 h2 => edge17 (h1.trans h2.symm)
  have clause145 : col 31 = 2 → col 40 = 2 → False := fun h1 h2 => edge18 (h1.trans h2.symm)
  have clause146 : col 31 = 0 → col 84 = 0 → False := fun h1 h2 => edge19 (h1.trans h2.symm)
  have clause148 : col 31 = 2 → col 84 = 2 → False := fun h1 h2 => edge19 (h1.trans h2.symm)
  have clause149 : col 33 = 0 → col 65 = 0 → False := fun h1 h2 => edge20 (h1.trans h2.symm)
  have clause151 : col 33 = 2 → col 65 = 2 → False := fun h1 h2 => edge20 (h1.trans h2.symm)
  have clause153 : col 40 = 1 → col 87 = 1 → False := fun h1 h2 => edge21 (h1.trans h2.symm)
  have clause154 : col 40 = 2 → col 87 = 2 → False := fun h1 h2 => edge21 (h1.trans h2.symm)
  have clause155 : col 41 = 0 → col 87 = 0 → False := fun h1 h2 => edge22 (h1.trans h2.symm)
  have clause157 : col 41 = 2 → col 87 = 2 → False := fun h1 h2 => edge22 (h1.trans h2.symm)
  have clause160 : col 56 = 2 → col 65 = 2 → False := fun h1 h2 => edge23 (h1.trans h2.symm)
  have clause162 : col 56 = 1 → col 84 = 1 → False := fun h1 h2 => edge24 (h1.trans h2.symm)
  have clause164 : col 65 = 0 → col 87 = 0 → False := fun h1 h2 => edge25 (h1.trans h2.symm)
  have clause166 : col 65 = 2 → col 87 = 2 → False := fun h1 h2 => edge25 (h1.trans h2.symm)
  have clause167 : col 3 ≠ 0 → False := fun h => h (by simp [col, relabel])
  have clause168 : col 16 ≠ 1 → False := fun h => h (by simp [col, relabel, Ne.symm anchors])
  have clause170 : col 18 = 0 → False := by
    intro h0
    have v0 : col 3 = 0 := Classical.byContradiction (fun h => clause167 h)
    exact clause92 v0 h0
  have clause171 : col 40 = 0 → False := by
    intro h0
    have v0 : col 3 = 0 := Classical.byContradiction (fun h => clause167 h)
    exact clause95 v0 h0
  have clause172 : col 56 = 0 → False := by
    intro h0
    have v0 : col 3 = 0 := Classical.byContradiction (fun h => clause167 h)
    exact clause98 v0 h0
  have clause174 : col 31 = 1 → False := by
    intro h0
    have v0 : col 16 = 1 := Classical.byContradiction (fun h => clause168 h)
    exact clause114 v0 h0
  have clause175 : col 41 = 1 → False := by
    intro h0
    have v0 : col 16 = 1 := Classical.byContradiction (fun h => clause168 h)
    exact clause117 v0 h0
  have clause176 : col 65 = 1 → False := by
    intro h0
    have v0 : col 16 = 1 := Classical.byContradiction (fun h => clause168 h)
    exact clause120 v0 h0
  have clause177 : col 87 = 2 → False := by
    intro h0
    have v0 : col 18 ≠ 0 := fun h => clause170 h
    have v1 : col 40 ≠ 0 := fun h => clause171 h
    have v2 : col 41 ≠ 1 := fun h => clause175 h
    have v3 : col 65 ≠ 1 := fun h => clause176 h
    have v4 : col 18 ≠ 2 := fun h => clause130 h h0
    have v5 : col 40 ≠ 2 := fun h => clause154 h h0
    have v6 : col 41 ≠ 2 := fun h => clause157 h h0
    have v7 : col 65 ≠ 2 := fun h => clause166 h h0
    have v8 : col 18 = 1 := Classical.byContradiction (fun h => clause19 v0 h v4)
    have v9 : col 40 = 1 := Classical.byContradiction (fun h => clause41 v1 h v5)
    have v10 : col 41 = 0 := Classical.byContradiction (fun h => clause42 h v2 v6)
    have v11 : col 65 = 0 := Classical.byContradiction (fun h => clause66 h v3 v7)
    have v12 : col 33 ≠ 1 := fun h => clause123 v8 h
    have v13 : col 22 ≠ 1 := fun h => clause135 h v9
    have v14 : col 22 ≠ 0 := fun h => clause137 h v10
    have v15 : col 33 ≠ 0 := fun h => clause149 h v11
    have v16 : col 22 = 2 := Classical.byContradiction (fun h => clause23 v14 v13 h)
    have v17 : col 33 = 2 := Classical.byContradiction (fun h => clause34 v15 v12 h)
    exact clause133 v16 v17
  have clause178 : col 87 = 0 → False := by
    intro h0
    have v0 : col 41 ≠ 1 := fun h => clause175 h
    have v1 : col 65 ≠ 1 := fun h => clause176 h
    have v2 : col 56 ≠ 0 := fun h => clause172 h
    have v3 : col 31 ≠ 1 := fun h => clause174 h
    have v4 : col 41 ≠ 0 := fun h => clause155 h h0
    have v5 : col 65 ≠ 0 := fun h => clause164 h h0
    have v6 : col 41 = 2 := Classical.byContradiction (fun h => clause42 v4 v0 h)
    have v7 : col 65 = 2 := Classical.byContradiction (fun h => clause66 v5 v1 h)
    have v8 : col 6 ≠ 2 := fun h => clause109 h v6
    have v9 : col 22 ≠ 2 := fun h => clause139 h v6
    have v10 : col 33 ≠ 2 := fun h => clause151 h v7
    have v11 : col 56 ≠ 2 := fun h => clause160 h v7
    have v12 : col 56 = 1 := Classical.byContradiction (fun h => clause57 v2 h v11)
    have v13 : col 6 ≠ 1 := fun h => clause111 h v12
    have v14 : col 84 ≠ 1 := fun h => clause162 v12 h
    have v15 : col 6 = 0 := Classical.byContradiction (fun h => clause7 h v13 v8)
    have v16 : col 31 ≠ 0 := fun h => clause101 v15 h
    have v17 : col 33 ≠ 0 := fun h => clause104 v15 h
    have v18 : col 31 = 2 := Classical.byContradiction (fun h => clause32 v16 v3 h)
    have v19 : col 33 = 1 := Classical.byContradiction (fun h => clause34 v17 h v10)
    have v20 : col 84 ≠ 2 := fun h => clause148 v18 h
    have v21 : col 22 ≠ 1 := fun h => clause132 h v19
    have v22 : col 84 = 0 := Classical.byContradiction (fun h => clause85 h v14 v20)
    have v23 : col 22 = 0 := Classical.byContradiction (fun h => clause23 h v21 v9)
    exact clause140 v23 v22
  have clause179 : col 87 ≠ 1 → False := by
    intro h0
    have v0 : col 87 ≠ 0 := fun h => clause178 h
    have v1 : col 87 ≠ 2 := fun h => clause177 h
    exact clause88 v0 h0 v1
  have clause180 : col 18 = 1 → False := by
    intro h0
    have v0 : col 87 = 1 := Classical.byContradiction (fun h => clause179 h)
    exact clause129 h0 v0
  have clause181 : col 40 = 1 → False := by
    intro h0
    have v0 : col 87 = 1 := Classical.byContradiction (fun h => clause179 h)
    exact clause153 h0 v0
  have clause182 : col 18 ≠ 2 → False := by
    intro h0
    have v0 : col 18 ≠ 1 := fun h => clause180 h
    have v1 : col 18 ≠ 0 := fun h => clause170 h
    exact clause19 v1 v0 h0
  have clause183 : col 40 ≠ 2 → False := by
    intro h0
    have v0 : col 40 ≠ 1 := fun h => clause181 h
    have v1 : col 40 ≠ 0 := fun h => clause171 h
    exact clause41 v1 v0 h0
  have clause185 : col 33 = 2 → False := by
    intro h0
    have v0 : col 18 = 2 := Classical.byContradiction (fun h => clause182 h)
    exact clause124 v0 h0
  have clause186 : col 84 = 2 → False := by
    intro h0
    have v0 : col 18 = 2 := Classical.byContradiction (fun h => clause182 h)
    exact clause127 v0 h0
  have clause187 : col 22 = 2 → False := by
    intro h0
    have v0 : col 40 = 2 := Classical.byContradiction (fun h => clause183 h)
    exact clause136 h0 v0
  have clause188 : col 31 = 2 → False := by
    intro h0
    have v0 : col 40 = 2 := Classical.byContradiction (fun h => clause183 h)
    exact clause145 h0 v0
  have clause189 : col 31 ≠ 0 → False := by
    intro h0
    have v0 : col 31 ≠ 2 := fun h => clause188 h
    have v1 : col 31 ≠ 1 := fun h => clause174 h
    exact clause32 h0 v1 v0
  have clause190 : col 6 = 0 → False := by
    intro h0
    have v0 : col 31 = 0 := Classical.byContradiction (fun h => clause189 h)
    exact clause101 h0 v0
  have clause191 : col 84 = 0 → False := by
    intro h0
    have v0 : col 31 = 0 := Classical.byContradiction (fun h => clause189 h)
    exact clause146 v0 h0
  have clause192 : col 84 ≠ 1 → False := by
    intro h0
    have v0 : col 84 ≠ 0 := fun h => clause191 h
    have v1 : col 84 ≠ 2 := fun h => clause186 h
    exact clause85 v0 h0 v1
  have clause193 : col 22 = 1 → False := by
    intro h0
    have v0 : col 84 = 1 := Classical.byContradiction (fun h => clause192 h)
    exact clause141 h0 v0
  have clause194 : col 56 = 1 → False := by
    intro h0
    have v0 : col 84 = 1 := Classical.byContradiction (fun h => clause192 h)
    exact clause162 h0 v0
  have clause195 : col 22 ≠ 0 → False := by
    intro h0
    have v0 : col 22 ≠ 1 := fun h => clause193 h
    have v1 : col 22 ≠ 2 := fun h => clause187 h
    exact clause23 h0 v0 v1
  have clause196 : col 56 ≠ 2 → False := by
    intro h0
    have v0 : col 56 ≠ 1 := fun h => clause194 h
    have v1 : col 56 ≠ 0 := fun h => clause172 h
    exact clause57 v1 v0 h0
  have clause197 : col 33 = 0 → False := by
    intro h0
    have v0 : col 22 = 0 := Classical.byContradiction (fun h => clause195 h)
    exact clause131 v0 h0
  have clause199 : col 6 = 2 → False := by
    intro h0
    have v0 : col 56 = 2 := Classical.byContradiction (fun h => clause196 h)
    exact clause112 h0 v0
  have clause201 : col 33 ≠ 1 → False := by
    intro h0
    have v0 : col 33 ≠ 0 := fun h => clause197 h
    have v1 : col 33 ≠ 2 := fun h => clause185 h
    exact clause34 v0 h0 v1
  have clause203 : col 6 ≠ 1 → False := by
    intro h0
    have v0 : col 6 ≠ 2 := fun h => clause199 h
    have v1 : col 6 ≠ 0 := fun h => clause190 h
    exact clause7 v1 h0 v0
  have v0 : col 6 = 1 := Classical.byContradiction (fun h => clause203 h)
  have v1 : col 33 = 1 := Classical.byContradiction (fun h => clause201 h)
  exact clause105 v0 v1

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block1 (col : Nat → Fin 3)
    (e0_5 : col 0 ≠ col 5)
    (e0_24 : col 0 ≠ col 24)
    (e0_62 : col 0 ≠ col 62)
    (e0_88 : col 0 ≠ col 88)
    (e1_8 : col 1 ≠ col 8)
    (e1_57 : col 1 ≠ col 57)
    (e1_68 : col 1 ≠ col 68)
    (e2_9 : col 2 ≠ col 9)
    (e2_37 : col 2 ≠ col 37)
    (e2_77 : col 2 ≠ col 77)
    (e2_80 : col 2 ≠ col 80)
    (e3_16 : col 3 ≠ col 16)
    (e3_18 : col 3 ≠ col 18)
    (e3_40 : col 3 ≠ col 40)
    (e3_56 : col 3 ≠ col 56)
    (e4_7 : col 4 ≠ col 7)
    (e4_11 : col 4 ≠ col 11)
    (e4_39 : col 4 ≠ col 39)
    (e4_66 : col 4 ≠ col 66)
    (e5_38 : col 5 ≠ col 38)
    (e5_40 : col 5 ≠ col 40)
    (e5_52 : col 5 ≠ col 52)
    (e6_31 : col 6 ≠ col 31)
    (e6_33 : col 6 ≠ col 33)
    (e6_41 : col 6 ≠ col 41)
    (e6_56 : col 6 ≠ col 56)
    (e7_8 : col 7 ≠ col 8)
    (e7_17 : col 7 ≠ col 17)
    (e8_13 : col 8 ≠ col 13)
    (e8_20 : col 8 ≠ col 20)
    (e8_27 : col 8 ≠ col 27)
    (e8_49 : col 8 ≠ col 49)
    (e8_66 : col 8 ≠ col 66)
    (e8_71 : col 8 ≠ col 71)
    (e8_74 : col 8 ≠ col 74)
    (e8_77 : col 8 ≠ col 77)
    (e8_80 : col 8 ≠ col 80)
    (e9_34 : col 9 ≠ col 34)
    (e9_42 : col 9 ≠ col 42)
    (e9_70 : col 9 ≠ col 70)
    (e10_15 : col 10 ≠ col 15)
    (e10_30 : col 10 ≠ col 30)
    (e10_46 : col 10 ≠ col 46)
    (e10_86 : col 10 ≠ col 86)
    (e11_17 : col 11 ≠ col 17)
    (e11_29 : col 11 ≠ col 29)
    (e11_88 : col 11 ≠ col 88)
    (e12_15 : col 12 ≠ col 15)
    (e12_22 : col 12 ≠ col 22)
    (e12_59 : col 12 ≠ col 59)
    (e12_79 : col 12 ≠ col 79)
    (e13_17 : col 13 ≠ col 17)
    (e13_23 : col 13 ≠ col 23)
    (e14_47 : col 14 ≠ col 47)
    (e14_50 : col 14 ≠ col 50)
    (e14_72 : col 14 ≠ col 72)
    (e14_89 : col 14 ≠ col 89)
    (e15_45 : col 15 ≠ col 45)
    (e15_76 : col 15 ≠ col 76)
    (e16_31 : col 16 ≠ col 31)
    (e16_41 : col 16 ≠ col 41)
    (e16_65 : col 16 ≠ col 65)
    (e17_21 : col 17 ≠ col 21)
    (e18_33 : col 18 ≠ col 33)
    (e18_84 : col 18 ≠ col 84)
    (e18_87 : col 18 ≠ col 87)
    (e19_51 : col 19 ≠ col 51)
    (e19_57 : col 19 ≠ col 57)
    (e19_58 : col 19 ≠ col 58)
    (e19_64 : col 19 ≠ col 64)
    (e20_60 : col 20 ≠ col 60)
    (e20_70 : col 20 ≠ col 70)
    (e21_23 : col 21 ≠ col 23)
    (e21_29 : col 21 ≠ col 29)
    (e21_48 : col 21 ≠ col 48)
    (e22_32 : col 22 ≠ col 32)
    (e22_33 : col 22 ≠ col 33)
    (e22_41 : col 22 ≠ col 41)
    (e22_76 : col 22 ≠ col 76)
    (e22_84 : col 22 ≠ col 84)
    (e23_25 : col 23 ≠ col 25)
    (e23_74 : col 23 ≠ col 74)
    (e24_36 : col 24 ≠ col 36)
    (e24_38 : col 24 ≠ col 38)
    (e24_39 : col 24 ≠ col 39)
    (e25_44 : col 25 ≠ col 44)
    (e25_48 : col 25 ≠ col 48)
    (e25_79 : col 25 ≠ col 79)
    (e26_54 : col 26 ≠ col 54)
    (e26_57 : col 26 ≠ col 57)
    (e26_58 : col 26 ≠ col 58)
    (e26_78 : col 26 ≠ col 78)
    (e27_44 : col 27 ≠ col 44)
    (e27_67 : col 27 ≠ col 67)
    (e28_43 : col 28 ≠ col 43)
    (e28_60 : col 28 ≠ col 60)
    (e28_68 : col 28 ≠ col 68)
    (e28_73 : col 28 ≠ col 73)
    (e29_47 : col 29 ≠ col 47)
    (e29_50 : col 29 ≠ col 50)
    (e30_34 : col 30 ≠ col 34)
    (e30_72 : col 30 ≠ col 72)
    (e30_73 : col 30 ≠ col 73)
    (e31_40 : col 31 ≠ col 40)
    (e31_84 : col 31 ≠ col 84)
    (e32_52 : col 32 ≠ col 52)
    (e32_59 : col 32 ≠ col 59)
    (e32_63 : col 32 ≠ col 63)
    (e33_65 : col 33 ≠ col 65)
    (e34_69 : col 34 ≠ col 69)
    (e34_83 : col 34 ≠ col 83)
    (e35_36 : col 35 ≠ col 36)
    (e35_39 : col 35 ≠ col 39)
    (e35_49 : col 35 ≠ col 49)
    (e35_66 : col 35 ≠ col 66)
    (e36_43 : col 36 ≠ col 43)
    (e36_68 : col 36 ≠ col 68)
    (e37_42 : col 37 ≠ col 42)
    (e37_63 : col 37 ≠ col 63)
    (e37_82 : col 37 ≠ col 82)
    (e38_43 : col 38 ≠ col 43)
    (e38_76 : col 38 ≠ col 76)
    (e39_88 : col 39 ≠ col 88)
    (e40_87 : col 40 ≠ col 87)
    (e41_87 : col 41 ≠ col 87)
    (e42_69 : col 42 ≠ col 69)
    (e42_90 : col 42 ≠ col 90)
    (e43_86 : col 43 ≠ col 86)
    (e44_74 : col 44 ≠ col 74)
    (e44_75 : col 44 ≠ col 75)
    (e45_46 : col 45 ≠ col 46)
    (e45_48 : col 45 ≠ col 48)
    (e45_79 : col 45 ≠ col 79)
    (e46_47 : col 46 ≠ col 47)
    (e46_72 : col 46 ≠ col 72)
    (e47_48 : col 47 ≠ col 48)
    (e49_68 : col 49 ≠ col 68)
    (e50_62 : col 50 ≠ col 62)
    (e50_88 : col 50 ≠ col 88)
    (e51_54 : col 51 ≠ col 54)
    (e51_78 : col 51 ≠ col 78)
    (e51_85 : col 51 ≠ col 85)
    (e52_62 : col 52 ≠ col 62)
    (e52_90 : col 52 ≠ col 90)
    (e53_59 : col 53 ≠ col 59)
    (e53_63 : col 53 ≠ col 63)
    (e53_67 : col 53 ≠ col 67)
    (e53_82 : col 53 ≠ col 82)
    (e54_60 : col 54 ≠ col 60)
    (e54_61 : col 54 ≠ col 61)
    (e55_58 : col 55 ≠ col 58)
    (e55_60 : col 55 ≠ col 60)
    (e55_64 : col 55 ≠ col 64)
    (e55_85 : col 55 ≠ col 85)
    (e56_65 : col 56 ≠ col 65)
    (e56_84 : col 56 ≠ col 84)
    (e57_85 : col 57 ≠ col 85)
    (e58_81 : col 58 ≠ col 81)
    (e59_75 : col 59 ≠ col 75)
    (e60_81 : col 60 ≠ col 81)
    (e60_83 : col 60 ≠ col 83)
    (e61_64 : col 61 ≠ col 64)
    (e61_81 : col 61 ≠ col 81)
    (e61_85 : col 61 ≠ col 85)
    (e62_89 : col 62 ≠ col 89)
    (e63_90 : col 63 ≠ col 90)
    (e64_78 : col 64 ≠ col 78)
    (e65_87 : col 65 ≠ col 87)
    (e67_71 : col 67 ≠ col 71)
    (e67_75 : col 67 ≠ col 75)
    (e69_72 : col 69 ≠ col 72)
    (e69_89 : col 69 ≠ col 89)
    (e70_80 : col 70 ≠ col 80)
    (e70_83 : col 70 ≠ col 83)
    (e71_82 : col 71 ≠ col 82)
    (e73_83 : col 73 ≠ col 83)
    (e73_86 : col 73 ≠ col 86)
    (e75_79 : col 75 ≠ col 79)
    (e76_86 : col 76 ≠ col 86)
    (e77_82 : col 77 ≠ col 82)
    (e78_81 : col 78 ≠ col 81)
    (e89_90 : col 89 ≠ col 90)
    : False := by
  have eq5 : col 5 = col 22 := by
    by_contra e5_22
    exact block10 col e0_5 e0_24 e0_62 e0_88 e1_8 e1_57 e1_68 e2_9 e2_37 e2_77 e2_80 e4_7 e4_11 e4_39 e4_66 e5_22 e5_38 e5_52 e7_8 e7_17 e8_13 e8_20 e8_27 e8_49 e8_66 e8_71 e8_74 e8_77 e8_80 e9_34 e9_42 e9_70 e10_15 e10_30 e10_46 e10_86 e11_17 e11_29 e11_88 e12_15 e12_22 e12_59 e12_79 e13_17 e13_23 e14_47 e14_50 e14_72 e14_89 e15_45 e15_76 e17_21 e19_51 e19_57 e19_58 e19_64 e20_60 e20_70 e21_23 e21_29 e21_48 e22_32 e22_76 e23_25 e23_74 e24_36 e24_38 e24_39 e25_44 e25_48 e25_79 e26_54 e26_57 e26_58 e26_78 e27_44 e27_67 e28_43 e28_60 e28_68 e28_73 e29_47 e29_50 e30_34 e30_72 e30_73 e32_52 e32_59 e32_63 e34_69 e34_83 e35_36 e35_39 e35_49 e35_66 e36_43 e36_68 e37_42 e37_63 e37_82 e38_43 e38_76 e39_88 e42_69 e42_90 e43_86 e44_74 e44_75 e45_46 e45_48 e45_79 e46_47 e46_72 e47_48 e49_68 e50_62 e50_88 e51_54 e51_78 e51_85 e52_62 e52_90 e53_59 e53_63 e53_67 e53_82 e54_60 e54_61 e55_58 e55_60 e55_64 e55_85 e57_85 e58_81 e59_75 e60_81 e60_83 e61_64 e61_81 e61_85 e62_89 e63_90 e64_78 e67_71 e67_75 e69_72 e69_89 e70_80 e70_83 e71_82 e73_83 e73_86 e75_79 e76_86 e77_82 e78_81 e89_90
  have eq40 : col 22 = col 40 := by
    by_contra e22_40
    exact block11 col e3_16 e3_18 e3_40 e3_56 e6_31 e6_33 e6_41 e6_56 e16_31 e16_41 e16_65 e18_33 e18_84 e18_87 e22_33 e22_40 e22_41 e22_84 e31_40 e31_84 e33_65 e40_87 e41_87 e56_65 e56_84 e65_87
  exact e5_40 (eq5.trans eq40)

end PEqualNP.Outside.L_lib_28005_aux

open PEqualNP.Outside.L_lib_28005_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_28005 : (
∀ (E : List (ℕ × ℕ)),
  E = [(0, 5), (0, 24), (0, 62), (0, 88), (1, 8), (1, 57), (1, 68), (2, 9), (2, 37), (2, 77), (2, 80), (3, 16), (3, 18), (3, 40), (3, 56), (4, 7), (4, 11), (4, 39), (4, 66), (5, 38), (5, 40), (5, 52), (6, 31), (6, 33), (6, 41), (6, 56), (7, 8), (7, 17), (8, 13), (8, 20), (8, 27), (8, 49), (8, 66), (8, 71), (8, 74), (8, 77), (8, 80), (9, 34), (9, 42), (9, 70), (10, 15), (10, 30), (10, 46), (10, 86), (11, 17), (11, 29), (11, 88), (12, 15), (12, 22), (12, 59), (12, 79), (13, 17), (13, 23), (14, 47), (14, 50), (14, 72), (14, 89), (15, 45), (15, 76), (16, 31), (16, 41), (16, 65), (17, 21), (18, 33), (18, 84), (18, 87), (19, 51), (19, 57), (19, 58), (19, 64), (20, 60), (20, 70), (21, 23), (21, 29), (21, 48), (22, 32), (22, 33), (22, 41), (22, 76), (22, 84), (23, 25), (23, 74), (24, 36), (24, 38), (24, 39), (25, 44), (25, 48), (25, 79), (26, 54), (26, 57), (26, 58), (26, 78), (27, 44), (27, 67), (28, 43), (28, 60), (28, 68), (28, 73), (29, 47), (29, 50), (30, 34), (30, 72), (30, 73), (31, 40), (31, 84), (32, 52), (32, 59), (32, 63), (33, 65), (34, 69), (34, 83), (35, 36), (35, 39), (35, 49), (35, 66), (36, 43), (36, 68), (37, 42), (37, 63), (37, 82), (38, 43), (38, 76), (39, 88), (40, 87), (41, 87), (42, 69), (42, 90), (43, 86), (44, 74), (44, 75), (45, 46), (45, 48), (45, 79), (46, 47), (46, 72), (47, 48), (49, 68), (50, 62), (50, 88), (51, 54), (51, 78), (51, 85), (52, 62), (52, 90), (53, 59), (53, 63), (53, 67), (53, 82), (54, 60), (54, 61), (55, 58), (55, 60), (55, 64), (55, 85), (56, 65), (56, 84), (57, 85), (58, 81), (59, 75), (60, 81), (60, 83), (61, 64), (61, 81), (61, 85), (62, 89), (63, 90), (64, 78), (65, 87), (67, 71), (67, 75), (69, 72), (69, 89), (70, 80), (70, 83), (71, 82), (73, 83), (73, 86), (75, 79), (76, 86), (77, 82), (78, 81), (89, 90)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
) := by
  rintro E rfl ⟨col, proper⟩
  apply block1 col
  · exact proper (0, 5) (by decide +kernel)
  · exact proper (0, 24) (by decide +kernel)
  · exact proper (0, 62) (by decide +kernel)
  · exact proper (0, 88) (by decide +kernel)
  · exact proper (1, 8) (by decide +kernel)
  · exact proper (1, 57) (by decide +kernel)
  · exact proper (1, 68) (by decide +kernel)
  · exact proper (2, 9) (by decide +kernel)
  · exact proper (2, 37) (by decide +kernel)
  · exact proper (2, 77) (by decide +kernel)
  · exact proper (2, 80) (by decide +kernel)
  · exact proper (3, 16) (by decide +kernel)
  · exact proper (3, 18) (by decide +kernel)
  · exact proper (3, 40) (by decide +kernel)
  · exact proper (3, 56) (by decide +kernel)
  · exact proper (4, 7) (by decide +kernel)
  · exact proper (4, 11) (by decide +kernel)
  · exact proper (4, 39) (by decide +kernel)
  · exact proper (4, 66) (by decide +kernel)
  · exact proper (5, 38) (by decide +kernel)
  · exact proper (5, 40) (by decide +kernel)
  · exact proper (5, 52) (by decide +kernel)
  · exact proper (6, 31) (by decide +kernel)
  · exact proper (6, 33) (by decide +kernel)
  · exact proper (6, 41) (by decide +kernel)
  · exact proper (6, 56) (by decide +kernel)
  · exact proper (7, 8) (by decide +kernel)
  · exact proper (7, 17) (by decide +kernel)
  · exact proper (8, 13) (by decide +kernel)
  · exact proper (8, 20) (by decide +kernel)
  · exact proper (8, 27) (by decide +kernel)
  · exact proper (8, 49) (by decide +kernel)
  · exact proper (8, 66) (by decide +kernel)
  · exact proper (8, 71) (by decide +kernel)
  · exact proper (8, 74) (by decide +kernel)
  · exact proper (8, 77) (by decide +kernel)
  · exact proper (8, 80) (by decide +kernel)
  · exact proper (9, 34) (by decide +kernel)
  · exact proper (9, 42) (by decide +kernel)
  · exact proper (9, 70) (by decide +kernel)
  · exact proper (10, 15) (by decide +kernel)
  · exact proper (10, 30) (by decide +kernel)
  · exact proper (10, 46) (by decide +kernel)
  · exact proper (10, 86) (by decide +kernel)
  · exact proper (11, 17) (by decide +kernel)
  · exact proper (11, 29) (by decide +kernel)
  · exact proper (11, 88) (by decide +kernel)
  · exact proper (12, 15) (by decide +kernel)
  · exact proper (12, 22) (by decide +kernel)
  · exact proper (12, 59) (by decide +kernel)
  · exact proper (12, 79) (by decide +kernel)
  · exact proper (13, 17) (by decide +kernel)
  · exact proper (13, 23) (by decide +kernel)
  · exact proper (14, 47) (by decide +kernel)
  · exact proper (14, 50) (by decide +kernel)
  · exact proper (14, 72) (by decide +kernel)
  · exact proper (14, 89) (by decide +kernel)
  · exact proper (15, 45) (by decide +kernel)
  · exact proper (15, 76) (by decide +kernel)
  · exact proper (16, 31) (by decide +kernel)
  · exact proper (16, 41) (by decide +kernel)
  · exact proper (16, 65) (by decide +kernel)
  · exact proper (17, 21) (by decide +kernel)
  · exact proper (18, 33) (by decide +kernel)
  · exact proper (18, 84) (by decide +kernel)
  · exact proper (18, 87) (by decide +kernel)
  · exact proper (19, 51) (by decide +kernel)
  · exact proper (19, 57) (by decide +kernel)
  · exact proper (19, 58) (by decide +kernel)
  · exact proper (19, 64) (by decide +kernel)
  · exact proper (20, 60) (by decide +kernel)
  · exact proper (20, 70) (by decide +kernel)
  · exact proper (21, 23) (by decide +kernel)
  · exact proper (21, 29) (by decide +kernel)
  · exact proper (21, 48) (by decide +kernel)
  · exact proper (22, 32) (by decide +kernel)
  · exact proper (22, 33) (by decide +kernel)
  · exact proper (22, 41) (by decide +kernel)
  · exact proper (22, 76) (by decide +kernel)
  · exact proper (22, 84) (by decide +kernel)
  · exact proper (23, 25) (by decide +kernel)
  · exact proper (23, 74) (by decide +kernel)
  · exact proper (24, 36) (by decide +kernel)
  · exact proper (24, 38) (by decide +kernel)
  · exact proper (24, 39) (by decide +kernel)
  · exact proper (25, 44) (by decide +kernel)
  · exact proper (25, 48) (by decide +kernel)
  · exact proper (25, 79) (by decide +kernel)
  · exact proper (26, 54) (by decide +kernel)
  · exact proper (26, 57) (by decide +kernel)
  · exact proper (26, 58) (by decide +kernel)
  · exact proper (26, 78) (by decide +kernel)
  · exact proper (27, 44) (by decide +kernel)
  · exact proper (27, 67) (by decide +kernel)
  · exact proper (28, 43) (by decide +kernel)
  · exact proper (28, 60) (by decide +kernel)
  · exact proper (28, 68) (by decide +kernel)
  · exact proper (28, 73) (by decide +kernel)
  · exact proper (29, 47) (by decide +kernel)
  · exact proper (29, 50) (by decide +kernel)
  · exact proper (30, 34) (by decide +kernel)
  · exact proper (30, 72) (by decide +kernel)
  · exact proper (30, 73) (by decide +kernel)
  · exact proper (31, 40) (by decide +kernel)
  · exact proper (31, 84) (by decide +kernel)
  · exact proper (32, 52) (by decide +kernel)
  · exact proper (32, 59) (by decide +kernel)
  · exact proper (32, 63) (by decide +kernel)
  · exact proper (33, 65) (by decide +kernel)
  · exact proper (34, 69) (by decide +kernel)
  · exact proper (34, 83) (by decide +kernel)
  · exact proper (35, 36) (by decide +kernel)
  · exact proper (35, 39) (by decide +kernel)
  · exact proper (35, 49) (by decide +kernel)
  · exact proper (35, 66) (by decide +kernel)
  · exact proper (36, 43) (by decide +kernel)
  · exact proper (36, 68) (by decide +kernel)
  · exact proper (37, 42) (by decide +kernel)
  · exact proper (37, 63) (by decide +kernel)
  · exact proper (37, 82) (by decide +kernel)
  · exact proper (38, 43) (by decide +kernel)
  · exact proper (38, 76) (by decide +kernel)
  · exact proper (39, 88) (by decide +kernel)
  · exact proper (40, 87) (by decide +kernel)
  · exact proper (41, 87) (by decide +kernel)
  · exact proper (42, 69) (by decide +kernel)
  · exact proper (42, 90) (by decide +kernel)
  · exact proper (43, 86) (by decide +kernel)
  · exact proper (44, 74) (by decide +kernel)
  · exact proper (44, 75) (by decide +kernel)
  · exact proper (45, 46) (by decide +kernel)
  · exact proper (45, 48) (by decide +kernel)
  · exact proper (45, 79) (by decide +kernel)
  · exact proper (46, 47) (by decide +kernel)
  · exact proper (46, 72) (by decide +kernel)
  · exact proper (47, 48) (by decide +kernel)
  · exact proper (49, 68) (by decide +kernel)
  · exact proper (50, 62) (by decide +kernel)
  · exact proper (50, 88) (by decide +kernel)
  · exact proper (51, 54) (by decide +kernel)
  · exact proper (51, 78) (by decide +kernel)
  · exact proper (51, 85) (by decide +kernel)
  · exact proper (52, 62) (by decide +kernel)
  · exact proper (52, 90) (by decide +kernel)
  · exact proper (53, 59) (by decide +kernel)
  · exact proper (53, 63) (by decide +kernel)
  · exact proper (53, 67) (by decide +kernel)
  · exact proper (53, 82) (by decide +kernel)
  · exact proper (54, 60) (by decide +kernel)
  · exact proper (54, 61) (by decide +kernel)
  · exact proper (55, 58) (by decide +kernel)
  · exact proper (55, 60) (by decide +kernel)
  · exact proper (55, 64) (by decide +kernel)
  · exact proper (55, 85) (by decide +kernel)
  · exact proper (56, 65) (by decide +kernel)
  · exact proper (56, 84) (by decide +kernel)
  · exact proper (57, 85) (by decide +kernel)
  · exact proper (58, 81) (by decide +kernel)
  · exact proper (59, 75) (by decide +kernel)
  · exact proper (60, 81) (by decide +kernel)
  · exact proper (60, 83) (by decide +kernel)
  · exact proper (61, 64) (by decide +kernel)
  · exact proper (61, 81) (by decide +kernel)
  · exact proper (61, 85) (by decide +kernel)
  · exact proper (62, 89) (by decide +kernel)
  · exact proper (63, 90) (by decide +kernel)
  · exact proper (64, 78) (by decide +kernel)
  · exact proper (65, 87) (by decide +kernel)
  · exact proper (67, 71) (by decide +kernel)
  · exact proper (67, 75) (by decide +kernel)
  · exact proper (69, 72) (by decide +kernel)
  · exact proper (69, 89) (by decide +kernel)
  · exact proper (70, 80) (by decide +kernel)
  · exact proper (70, 83) (by decide +kernel)
  · exact proper (71, 82) (by decide +kernel)
  · exact proper (73, 83) (by decide +kernel)
  · exact proper (73, 86) (by decide +kernel)
  · exact proper (75, 79) (by decide +kernel)
  · exact proper (76, 86) (by decide +kernel)
  · exact proper (77, 82) (by decide +kernel)
  · exact proper (78, 81) (by decide +kernel)
  · exact proper (89, 90) (by decide +kernel)
