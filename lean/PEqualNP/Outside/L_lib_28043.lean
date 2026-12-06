import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Notation

namespace PEqualNP.Outside.L_lib_28043_aux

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
private theorem block10 (col : Nat → Fin 3)
    (e0_4 : col 0 ≠ col 4)
    (e0_82 : col 0 ≠ col 82)
    (e0_89 : col 0 ≠ col 89)
    (e2_27 : col 2 ≠ col 27)
    (e2_36 : col 2 ≠ col 36)
    (e2_70 : col 2 ≠ col 70)
    (e2_83 : col 2 ≠ col 83)
    (e4_53 : col 4 ≠ col 53)
    (e4_58 : col 4 ≠ col 58)
    (e4_77 : col 4 ≠ col 77)
    (e10_60 : col 10 ≠ col 60)
    (e10_67 : col 10 ≠ col 67)
    (e10_89 : col 10 ≠ col 89)
    (e16_52 : col 16 ≠ col 52)
    (e16_82 : col 16 ≠ col 82)
    (e16_89 : col 16 ≠ col 89)
    (e19_25 : col 19 ≠ col 25)
    (e19_65 : col 19 ≠ col 65)
    (e19_81 : col 19 ≠ col 81)
    (e19_85 : col 19 ≠ col 85)
    (e20_29 : col 20 ≠ col 29)
    (e20_37 : col 20 ≠ col 37)
    (e20_86 : col 20 ≠ col 86)
    (e20_92 : col 20 ≠ col 92)
    (e25_32 : col 25 ≠ col 32)
    (e25_51 : col 25 ≠ col 51)
    (e25_53 : col 25 ≠ col 53)
    (e26_34 : col 26 ≠ col 34)
    (e26_54 : col 26 ≠ col 54)
    (e26_56 : col 26 ≠ col 56)
    (e26_85 : col 26 ≠ col 85)
    (e27_37 : col 27 ≠ col 37)
    (e27_73 : col 27 ≠ col 73)
    (e27_86 : col 27 ≠ col 86)
    (e29_34 : col 29 ≠ col 34)
    (e29_65 : col 29 ≠ col 65)
    (e29_85 : col 29 ≠ col 85)
    (e32_54 : col 32 ≠ col 54)
    (e32_85 : col 32 ≠ col 85)
    (e32_96 : col 32 ≠ col 96)
    (e34_44 : col 34 ≠ col 44)
    (e34_86 : col 34 ≠ col 86)
    (e36_73 : col 36 ≠ col 73)
    (e36_89 : col 36 ≠ col 89)
    (e37_50 : col 37 ≠ col 50)
    (e37_63 : col 37 ≠ col 63)
    (e44_56 : col 44 ≠ col 56)
    (e44_70 : col 44 ≠ col 70)
    (e44_91 : col 44 ≠ col 91)
    (e50_54 : col 50 ≠ col 54)
    (e50_92 : col 50 ≠ col 92)
    (e50_96 : col 50 ≠ col 96)
    (e51_52 : col 51 ≠ col 52)
    (e51_82 : col 51 ≠ col 82)
    (e51_96 : col 51 ≠ col 96)
    (e52_63 : col 52 ≠ col 63)
    (e52_84 : col 52 ≠ col 84)
    (e53_81 : col 53 ≠ col 81)
    (e53_82 : col 53 ≠ col 82)
    (e54_59 : col 54 ≠ col 59)
    (e56_59 : col 56 ≠ col 59)
    (e56_71 : col 56 ≠ col 71)
    (e58_60 : col 58 ≠ col 60)
    (e58_71 : col 58 ≠ col 71)
    (e58_81 : col 58 ≠ col 81)
    (e59_61 : col 59 ≠ col 61)
    (e59_92 : col 59 ≠ col 92)
    (e60_77 : col 60 ≠ col 77)
    (e60_91 : col 60 ≠ col 91)
    (e61_65 : col 61 ≠ col 65)
    (e61_71 : col 61 ≠ col 71)
    (e61_81 : col 61 ≠ col 81)
    (e63_73 : col 63 ≠ col 73)
    (e63_96 : col 63 ≠ col 96)
    (e65_92 : col 65 ≠ col 92)
    (e67_70 : col 67 ≠ col 70)
    (e67_83 : col 67 ≠ col 83)
    (e67_91 : col 67 ≠ col 91)
    (e70_86 : col 70 ≠ col 86)
    (e71_91 : col 71 ≠ col 91)
    (e73_84 : col 73 ≠ col 84)
    (e77_89 : col 77 ≠ col 89)
    (e83_89 : col 83 ≠ col 89)
    (e84_89 : col 84 ≠ col 89)
    : False := by
  have s1_0 : (-step (col 26) (col 85)) + step (col 26) (col 54) = (-step (col 32) (col 85)) + step (col 32) (col 54) := by
    simpa only [reverseStep _ _ e26_85, reverseStep _ _ e32_85] using squareStep _ _ _ _ e26_85.symm e26_54 e32_85.symm e32_54
  have s1_2 : step (col 54) (col 59) + step (col 59) (col 92) = (-step (col 50) (col 54)) + step (col 50) (col 92) := by
    simpa only [reverseStep _ _ e50_54] using squareStep _ _ _ _ e54_59 e59_92 e50_54.symm e50_92
  have s1_4 : (-step (col 65) (col 92)) + (-step (col 29) (col 65)) = (-step (col 20) (col 92)) + step (col 20) (col 29) := by
    simpa only [reverseStep _ _ e65_92, reverseStep _ _ e29_65, reverseStep _ _ e20_92] using squareStep _ _ _ _ e65_92.symm e29_65.symm e20_92.symm e20_29
  have s1_6 : step (col 29) (col 85) + (-step (col 26) (col 85)) = step (col 29) (col 34) + (-step (col 26) (col 34)) := by
    simpa only [reverseStep _ _ e26_85, reverseStep _ _ e26_34] using squareStep _ _ _ _ e29_85 e26_85.symm e29_34 e26_34.symm
  have s1_8 : step (col 26) (col 54) + step (col 54) (col 59) = step (col 26) (col 56) + step (col 56) (col 59) := by
    exact squareStep _ _ _ _ e26_54 e54_59 e26_56 e56_59
  have s1_10 : step (col 59) (col 92) + (-step (col 65) (col 92)) = step (col 59) (col 61) + step (col 61) (col 65) := by
    simpa only [reverseStep _ _ e65_92] using squareStep _ _ _ _ e59_92 e65_92.symm e59_61 e61_65
  have s1_12 : (-step (col 29) (col 65)) + step (col 29) (col 85) = (-step (col 19) (col 65)) + step (col 19) (col 85) := by
    simpa only [reverseStep _ _ e29_65, reverseStep _ _ e19_65] using squareStep _ _ _ _ e29_65.symm e29_85 e19_65.symm e19_85
  have s2_1 : step (col 32) (col 54) + (-step (col 50) (col 54)) = step (col 32) (col 96) + (-step (col 50) (col 96)) := by
    simpa only [reverseStep _ _ e50_54, reverseStep _ _ e50_96] using squareStep _ _ _ _ e32_54 e50_54.symm e32_96 e50_96.symm
  have s2_3 : step (col 50) (col 92) + (-step (col 20) (col 92)) = (-step (col 37) (col 50)) + (-step (col 20) (col 37)) := by
    simpa only [reverseStep _ _ e20_92, reverseStep _ _ e37_50, reverseStep _ _ e20_37] using squareStep _ _ _ _ e50_92 e20_92.symm e37_50.symm e20_37.symm
  have s2_5 : step (col 20) (col 29) + step (col 29) (col 34) = step (col 20) (col 86) + (-step (col 34) (col 86)) := by
    simpa only [reverseStep _ _ e34_86] using squareStep _ _ _ _ e20_29 e29_34 e20_86 e34_86.symm
  have s2_7 : (-step (col 26) (col 34)) + step (col 26) (col 56) = step (col 34) (col 44) + step (col 44) (col 56) := by
    simpa only [reverseStep _ _ e26_34] using squareStep _ _ _ _ e26_34.symm e26_56 e34_44 e44_56
  have s2_9 : step (col 56) (col 59) + step (col 59) (col 61) = step (col 56) (col 71) + (-step (col 61) (col 71)) := by
    simpa only [reverseStep _ _ e61_71] using squareStep _ _ _ _ e56_59 e59_61 e56_71 e61_71.symm
  have s2_11 : step (col 61) (col 65) + (-step (col 19) (col 65)) = step (col 61) (col 81) + (-step (col 19) (col 81)) := by
    simpa only [reverseStep _ _ e19_65, reverseStep _ _ e19_81] using squareStep _ _ _ _ e61_65 e19_65.symm e61_81 e19_81.symm
  have s2_13 : step (col 19) (col 85) + (-step (col 32) (col 85)) = step (col 19) (col 25) + step (col 25) (col 32) := by
    simpa only [reverseStep _ _ e32_85] using squareStep _ _ _ _ e19_85 e32_85.symm e19_25 e25_32
  have s3_0 : step (col 25) (col 32) + step (col 32) (col 96) = step (col 25) (col 51) + step (col 51) (col 96) := by
    exact squareStep _ _ _ _ e25_32 e32_96 e25_51 e51_96
  have s3_2 : (-step (col 50) (col 96)) + (-step (col 37) (col 50)) = (-step (col 63) (col 96)) + (-step (col 37) (col 63)) := by
    simpa only [reverseStep _ _ e50_96, reverseStep _ _ e37_50, reverseStep _ _ e63_96, reverseStep _ _ e37_63] using squareStep _ _ _ _ e50_96.symm e37_50.symm e63_96.symm e37_63.symm
  have s3_4 : (-step (col 20) (col 37)) + step (col 20) (col 86) = (-step (col 27) (col 37)) + step (col 27) (col 86) := by
    simpa only [reverseStep _ _ e20_37, reverseStep _ _ e27_37] using squareStep _ _ _ _ e20_37.symm e20_86 e27_37.symm e27_86
  have s3_6 : (-step (col 34) (col 86)) + step (col 34) (col 44) = (-step (col 70) (col 86)) + (-step (col 44) (col 70)) := by
    simpa only [reverseStep _ _ e34_86, reverseStep _ _ e70_86, reverseStep _ _ e44_70] using squareStep _ _ _ _ e34_86.symm e34_44 e70_86.symm e44_70.symm
  have s3_8 : step (col 44) (col 56) + step (col 56) (col 71) = step (col 44) (col 91) + (-step (col 71) (col 91)) := by
    simpa only [reverseStep _ _ e71_91] using squareStep _ _ _ _ e44_56 e56_71 e44_91 e71_91.symm
  have s3_10 : (-step (col 61) (col 71)) + step (col 61) (col 81) = (-step (col 58) (col 71)) + step (col 58) (col 81) := by
    simpa only [reverseStep _ _ e61_71, reverseStep _ _ e58_71] using squareStep _ _ _ _ e61_71.symm e61_81 e58_71.symm e58_81
  have s3_12 : (-step (col 19) (col 81)) + step (col 19) (col 25) = (-step (col 53) (col 81)) + (-step (col 25) (col 53)) := by
    simpa only [reverseStep _ _ e19_81, reverseStep _ _ e53_81, reverseStep _ _ e25_53] using squareStep _ _ _ _ e19_81.symm e19_25 e53_81.symm e25_53.symm
  have s4_1 : step (col 51) (col 96) + (-step (col 63) (col 96)) = step (col 51) (col 52) + step (col 52) (col 63) := by
    simpa only [reverseStep _ _ e63_96] using squareStep _ _ _ _ e51_96 e63_96.symm e51_52 e52_63
  have s4_3 : (-step (col 37) (col 63)) + (-step (col 27) (col 37)) = step (col 63) (col 73) + (-step (col 27) (col 73)) := by
    simpa only [reverseStep _ _ e37_63, reverseStep _ _ e27_37, reverseStep _ _ e27_73] using squareStep _ _ _ _ e37_63.symm e27_37.symm e63_73 e27_73.symm
  have s4_5 : step (col 27) (col 86) + (-step (col 70) (col 86)) = (-step (col 2) (col 27)) + step (col 2) (col 70) := by
    simpa only [reverseStep _ _ e70_86, reverseStep _ _ e2_27] using squareStep _ _ _ _ e27_86 e70_86.symm e2_27.symm e2_70
  have s4_7 : (-step (col 44) (col 70)) + step (col 44) (col 91) = (-step (col 67) (col 70)) + step (col 67) (col 91) := by
    simpa only [reverseStep _ _ e44_70, reverseStep _ _ e67_70] using squareStep _ _ _ _ e44_70.symm e44_91 e67_70.symm e67_91
  have s4_9 : (-step (col 71) (col 91)) + (-step (col 58) (col 71)) = (-step (col 60) (col 91)) + (-step (col 58) (col 60)) := by
    simpa only [reverseStep _ _ e71_91, reverseStep _ _ e58_71, reverseStep _ _ e60_91, reverseStep _ _ e58_60] using squareStep _ _ _ _ e71_91.symm e58_71.symm e60_91.symm e58_60.symm
  have s4_11 : step (col 58) (col 81) + (-step (col 53) (col 81)) = (-step (col 4) (col 58)) + step (col 4) (col 53) := by
    simpa only [reverseStep _ _ e53_81, reverseStep _ _ e4_58] using squareStep _ _ _ _ e58_81 e53_81.symm e4_58.symm e4_53
  have s4_13 : (-step (col 25) (col 53)) + step (col 25) (col 51) = step (col 53) (col 82) + (-step (col 51) (col 82)) := by
    simpa only [reverseStep _ _ e25_53, reverseStep _ _ e51_82] using squareStep _ _ _ _ e25_53.symm e25_51 e53_82 e51_82.symm
  have s5_0 : (-step (col 51) (col 82)) + step (col 51) (col 52) = (-step (col 16) (col 82)) + step (col 16) (col 52) := by
    simpa only [reverseStep _ _ e51_82, reverseStep _ _ e16_82] using squareStep _ _ _ _ e51_82.symm e51_52 e16_82.symm e16_52
  have s5_2 : step (col 52) (col 63) + step (col 63) (col 73) = step (col 52) (col 84) + (-step (col 73) (col 84)) := by
    simpa only [reverseStep _ _ e73_84] using squareStep _ _ _ _ e52_63 e63_73 e52_84 e73_84.symm
  have s5_4 : (-step (col 27) (col 73)) + (-step (col 2) (col 27)) = (-step (col 36) (col 73)) + (-step (col 2) (col 36)) := by
    simpa only [reverseStep _ _ e27_73, reverseStep _ _ e2_27, reverseStep _ _ e36_73, reverseStep _ _ e2_36] using squareStep _ _ _ _ e27_73.symm e2_27.symm e36_73.symm e2_36.symm
  have s5_6 : step (col 2) (col 70) + (-step (col 67) (col 70)) = step (col 2) (col 83) + (-step (col 67) (col 83)) := by
    simpa only [reverseStep _ _ e67_70, reverseStep _ _ e67_83] using squareStep _ _ _ _ e2_70 e67_70.symm e2_83 e67_83.symm
  have s5_8 : step (col 67) (col 91) + (-step (col 60) (col 91)) = (-step (col 10) (col 67)) + step (col 10) (col 60) := by
    simpa only [reverseStep _ _ e60_91, reverseStep _ _ e10_67] using squareStep _ _ _ _ e67_91 e60_91.symm e10_67.symm e10_60
  have s5_10 : (-step (col 58) (col 60)) + (-step (col 4) (col 58)) = step (col 60) (col 77) + (-step (col 4) (col 77)) := by
    simpa only [reverseStep _ _ e58_60, reverseStep _ _ e4_58, reverseStep _ _ e4_77] using squareStep _ _ _ _ e58_60.symm e4_58.symm e60_77 e4_77.symm
  have s5_12 : step (col 4) (col 53) + step (col 53) (col 82) = (-step (col 0) (col 4)) + step (col 0) (col 82) := by
    simpa only [reverseStep _ _ e0_4] using squareStep _ _ _ _ e4_53 e53_82 e0_4.symm e0_82
  have s6_1 : step (col 16) (col 52) + step (col 52) (col 84) = step (col 16) (col 89) + (-step (col 84) (col 89)) := by
    simpa only [reverseStep _ _ e84_89] using squareStep _ _ _ _ e16_52 e52_84 e16_89 e84_89.symm
  have s6_3 : (-step (col 73) (col 84)) + (-step (col 36) (col 73)) = step (col 84) (col 89) + (-step (col 36) (col 89)) := by
    simpa only [reverseStep _ _ e73_84, reverseStep _ _ e36_73, reverseStep _ _ e36_89] using squareStep _ _ _ _ e73_84.symm e36_73.symm e84_89 e36_89.symm
  have s6_5 : (-step (col 2) (col 36)) + step (col 2) (col 83) = step (col 36) (col 89) + (-step (col 83) (col 89)) := by
    simpa only [reverseStep _ _ e2_36, reverseStep _ _ e83_89] using squareStep _ _ _ _ e2_36.symm e2_83 e36_89 e83_89.symm
  have s6_7 : (-step (col 67) (col 83)) + (-step (col 10) (col 67)) = step (col 83) (col 89) + (-step (col 10) (col 89)) := by
    simpa only [reverseStep _ _ e67_83, reverseStep _ _ e10_67, reverseStep _ _ e10_89] using squareStep _ _ _ _ e67_83.symm e10_67.symm e83_89 e10_89.symm
  have s6_9 : step (col 10) (col 60) + step (col 60) (col 77) = step (col 10) (col 89) + (-step (col 77) (col 89)) := by
    simpa only [reverseStep _ _ e77_89] using squareStep _ _ _ _ e10_60 e60_77 e10_89 e77_89.symm
  have s6_11 : (-step (col 4) (col 77)) + (-step (col 0) (col 4)) = step (col 77) (col 89) + (-step (col 0) (col 89)) := by
    simpa only [reverseStep _ _ e4_77, reverseStep _ _ e0_4, reverseStep _ _ e0_89] using squareStep _ _ _ _ e4_77.symm e0_4.symm e77_89 e0_89.symm
  have s6_13 : step (col 0) (col 82) + (-step (col 16) (col 82)) = step (col 0) (col 89) + (-step (col 16) (col 89)) := by
    simpa only [reverseStep _ _ e16_82, reverseStep _ _ e16_89] using squareStep _ _ _ _ e0_82 e16_82.symm e0_89 e16_89.symm
  have cancel : 2 * (step (col 26) (col 54) + step (col 54) (col 59) + step (col 59) (col 92) + (-step (col 65) (col 92)) + (-step (col 29) (col 65)) + step (col 29) (col 85) + (-step (col 26) (col 85))) = 0 := by
    linear_combination s1_0 + s1_2 + s1_4 + s1_6 + s1_8 + s1_10 + s1_12 + s2_1 + s2_3 + s2_5 + s2_7 + s2_9 + s2_11 + s2_13 + s3_0 + s3_2 + s3_4 + s3_6 + s3_8 + s3_10 + s3_12 + s4_1 + s4_3 + s4_5 + s4_7 + s4_9 + s4_11 + s4_13 + s5_0 + s5_2 + s5_4 + s5_6 + s5_8 + s5_10 + s5_12 + s6_1 + s6_3 + s6_5 + s6_7 + s6_9 + s6_11 + s6_13
  have odd0 := oddStep (col 26) (col 54)
  have odd1 := oddStep (col 54) (col 59)
  have odd2 := oddStep (col 59) (col 92)
  have odd3 := oddStep (col 65) (col 92)
  have odd4 := oddStep (col 29) (col 65)
  have odd5 := oddStep (col 29) (col 85)
  have odd6 := oddStep (col 26) (col 85)
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block11 (col : Nat → Fin 3)
    (e1_24 : col 1 ≠ col 24)
    (e1_49 : col 1 ≠ col 49)
    (e1_74 : col 1 ≠ col 74)
    (e1_80 : col 1 ≠ col 80)
    (e5_21 : col 5 ≠ col 21)
    (e5_43 : col 5 ≠ col 43)
    (e5_45 : col 5 ≠ col 45)
    (e6_8 : col 6 ≠ col 8)
    (e6_68 : col 6 ≠ col 68)
    (e6_88 : col 6 ≠ col 88)
    (e6_94 : col 6 ≠ col 94)
    (e7_32 : col 7 ≠ col 32)
    (e7_33 : col 7 ≠ col 33)
    (e7_47 : col 7 ≠ col 47)
    (e7_62 : col 7 ≠ col 62)
    (e8_35 : col 8 ≠ col 35)
    (e8_38 : col 8 ≠ col 38)
    (e8_75 : col 8 ≠ col 75)
    (e9_22 : col 9 ≠ col 22)
    (e9_40 : col 9 ≠ col 40)
    (e9_41 : col 9 ≠ col 41)
    (e9_66 : col 9 ≠ col 66)
    (e11_15 : col 11 ≠ col 15)
    (e11_43 : col 11 ≠ col 43)
    (e11_55 : col 11 ≠ col 55)
    (e12_23 : col 12 ≠ col 23)
    (e12_33 : col 12 ≠ col 33)
    (e12_47 : col 12 ≠ col 47)
    (e12_90 : col 12 ≠ col 90)
    (e13_14 : col 13 ≠ col 14)
    (e13_68 : col 13 ≠ col 68)
    (e13_72 : col 13 ≠ col 72)
    (e13_88 : col 13 ≠ col 88)
    (e14_18 : col 14 ≠ col 18)
    (e14_55 : col 14 ≠ col 55)
    (e14_93 : col 14 ≠ col 93)
    (e15_68 : col 15 ≠ col 68)
    (e15_69 : col 15 ≠ col 69)
    (e15_94 : col 15 ≠ col 94)
    (e18_57 : col 18 ≠ col 57)
    (e18_74 : col 18 ≠ col 74)
    (e18_87 : col 18 ≠ col 87)
    (e21_22 : col 21 ≠ col 22)
    (e21_24 : col 21 ≠ col 24)
    (e21_64 : col 21 ≠ col 64)
    (e22_45 : col 22 ≠ col 45)
    (e22_78 : col 22 ≠ col 78)
    (e23_28 : col 23 ≠ col 28)
    (e23_38 : col 23 ≠ col 38)
    (e23_75 : col 23 ≠ col 75)
    (e24_48 : col 24 ≠ col 48)
    (e24_78 : col 24 ≠ col 78)
    (e28_43 : col 28 ≠ col 43)
    (e28_90 : col 28 ≠ col 90)
    (e30_43 : col 30 ≠ col 43)
    (e30_49 : col 30 ≠ col 49)
    (e30_80 : col 30 ≠ col 80)
    (e31_40 : col 31 ≠ col 40)
    (e31_43 : col 31 ≠ col 43)
    (e31_49 : col 31 ≠ col 49)
    (e32_42 : col 32 ≠ col 42)
    (e32_43 : col 32 ≠ col 43)
    (e33_41 : col 33 ≠ col 41)
    (e33_66 : col 33 ≠ col 66)
    (e35_43 : col 35 ≠ col 43)
    (e35_88 : col 35 ≠ col 88)
    (e38_45 : col 38 ≠ col 45)
    (e38_47 : col 38 ≠ col 47)
    (e38_94 : col 38 ≠ col 94)
    (e39_43 : col 39 ≠ col 43)
    (e39_72 : col 39 ≠ col 72)
    (e39_80 : col 39 ≠ col 80)
    (e40_78 : col 40 ≠ col 78)
    (e40_79 : col 40 ≠ col 79)
    (e41_62 : col 41 ≠ col 62)
    (e41_79 : col 41 ≠ col 79)
    (e42_47 : col 42 ≠ col 47)
    (e42_69 : col 42 ≠ col 69)
    (e42_94 : col 42 ≠ col 94)
    (e43_46 : col 43 ≠ col 46)
    (e43_57 : col 43 ≠ col 57)
    (e43_62 : col 43 ≠ col 62)
    (e43_64 : col 43 ≠ col 64)
    (e43_69 : col 43 ≠ col 69)
    (e43_75 : col 43 ≠ col 75)
    (e43_76 : col 43 ≠ col 76)
    (e43_79 : col 43 ≠ col 79)
    (e43_87 : col 43 ≠ col 87)
    (e45_66 : col 45 ≠ col 66)
    (e45_76 : col 45 ≠ col 76)
    (e46_72 : col 46 ≠ col 72)
    (e46_88 : col 46 ≠ col 88)
    (e48_57 : col 48 ≠ col 57)
    (e48_64 : col 48 ≠ col 64)
    (e48_74 : col 48 ≠ col 74)
    (e49_78 : col 49 ≠ col 78)
    (e55_68 : col 55 ≠ col 68)
    (e55_87 : col 55 ≠ col 87)
    (e66_90 : col 66 ≠ col 90)
    (e72_93 : col 72 ≠ col 93)
    (e74_93 : col 74 ≠ col 93)
    (e76_90 : col 76 ≠ col 90)
    (e80_93 : col 80 ≠ col 93)
    : False := by
  have s1_0 : (-step (col 1) (col 74)) + step (col 1) (col 24) = (-step (col 48) (col 74)) + (-step (col 24) (col 48)) := by
    simpa only [reverseStep _ _ e1_74, reverseStep _ _ e48_74, reverseStep _ _ e24_48] using squareStep _ _ _ _ e1_74.symm e1_24 e48_74.symm e24_48.symm
  have s1_2 : step (col 24) (col 78) + (-step (col 22) (col 78)) = (-step (col 21) (col 24)) + step (col 21) (col 22) := by
    simpa only [reverseStep _ _ e22_78, reverseStep _ _ e21_24] using squareStep _ _ _ _ e24_78 e22_78.symm e21_24.symm e21_22
  have s1_4 : (-step (col 9) (col 22)) + step (col 9) (col 66) = step (col 22) (col 45) + step (col 45) (col 66) := by
    simpa only [reverseStep _ _ e9_22] using squareStep _ _ _ _ e9_22.symm e9_66 e22_45 e45_66
  have s1_6 : (-step (col 33) (col 66)) + (-step (col 12) (col 33)) = step (col 66) (col 90) + (-step (col 12) (col 90)) := by
    simpa only [reverseStep _ _ e33_66, reverseStep _ _ e12_33, reverseStep _ _ e12_90] using squareStep _ _ _ _ e33_66.symm e12_33.symm e66_90 e12_90.symm
  have s1_8 : step (col 12) (col 47) + (-step (col 38) (col 47)) = step (col 12) (col 23) + step (col 23) (col 38) := by
    simpa only [reverseStep _ _ e38_47] using squareStep _ _ _ _ e12_47 e38_47.symm e12_23 e23_38
  have s1_10 : step (col 38) (col 94) + (-step (col 6) (col 94)) = (-step (col 8) (col 38)) + (-step (col 6) (col 8)) := by
    simpa only [reverseStep _ _ e6_94, reverseStep _ _ e8_38, reverseStep _ _ e6_8] using squareStep _ _ _ _ e38_94 e6_94.symm e8_38.symm e6_8.symm
  have s1_12 : step (col 6) (col 68) + (-step (col 13) (col 68)) = step (col 6) (col 88) + (-step (col 13) (col 88)) := by
    simpa only [reverseStep _ _ e13_68, reverseStep _ _ e13_88] using squareStep _ _ _ _ e6_68 e13_68.symm e6_88 e13_88.symm
  have s1_14 : step (col 13) (col 14) + step (col 14) (col 93) = step (col 13) (col 72) + step (col 72) (col 93) := by
    exact squareStep _ _ _ _ e13_14 e14_93 e13_72 e72_93
  have s1_16 : (-step (col 74) (col 93)) + (-step (col 1) (col 74)) = (-step (col 80) (col 93)) + (-step (col 1) (col 80)) := by
    simpa only [reverseStep _ _ e74_93, reverseStep _ _ e1_74, reverseStep _ _ e80_93, reverseStep _ _ e1_80] using squareStep _ _ _ _ e74_93.symm e1_74.symm e80_93.symm e1_80.symm
  have s1_18 : step (col 1) (col 24) + step (col 24) (col 78) = step (col 1) (col 49) + step (col 49) (col 78) := by
    exact squareStep _ _ _ _ e1_24 e24_78 e1_49 e49_78
  have s1_20 : (-step (col 22) (col 78)) + (-step (col 9) (col 22)) = (-step (col 40) (col 78)) + (-step (col 9) (col 40)) := by
    simpa only [reverseStep _ _ e22_78, reverseStep _ _ e9_22, reverseStep _ _ e40_78, reverseStep _ _ e9_40] using squareStep _ _ _ _ e22_78.symm e9_22.symm e40_78.symm e9_40.symm
  have s1_22 : step (col 9) (col 66) + (-step (col 33) (col 66)) = step (col 9) (col 41) + (-step (col 33) (col 41)) := by
    simpa only [reverseStep _ _ e33_66, reverseStep _ _ e33_41] using squareStep _ _ _ _ e9_66 e33_66.symm e9_41 e33_41.symm
  have s1_24 : (-step (col 12) (col 33)) + step (col 12) (col 47) = (-step (col 7) (col 33)) + step (col 7) (col 47) := by
    simpa only [reverseStep _ _ e12_33, reverseStep _ _ e7_33] using squareStep _ _ _ _ e12_33.symm e12_47 e7_33.symm e7_47
  have s1_26 : (-step (col 38) (col 47)) + step (col 38) (col 94) = (-step (col 42) (col 47)) + step (col 42) (col 94) := by
    simpa only [reverseStep _ _ e38_47, reverseStep _ _ e42_47] using squareStep _ _ _ _ e38_47.symm e38_94 e42_47.symm e42_94
  have s1_28 : (-step (col 6) (col 94)) + step (col 6) (col 68) = (-step (col 15) (col 94)) + step (col 15) (col 68) := by
    simpa only [reverseStep _ _ e6_94, reverseStep _ _ e15_94] using squareStep _ _ _ _ e6_94.symm e6_68 e15_94.symm e15_68
  have s1_30 : (-step (col 13) (col 68)) + step (col 13) (col 14) = (-step (col 55) (col 68)) + (-step (col 14) (col 55)) := by
    simpa only [reverseStep _ _ e13_68, reverseStep _ _ e55_68, reverseStep _ _ e14_55] using squareStep _ _ _ _ e13_68.symm e13_14 e55_68.symm e14_55.symm
  have s1_32 : step (col 14) (col 93) + (-step (col 74) (col 93)) = step (col 14) (col 18) + step (col 18) (col 74) := by
    simpa only [reverseStep _ _ e74_93] using squareStep _ _ _ _ e14_93 e74_93.symm e14_18 e18_74
  have s2_1 : (-step (col 24) (col 48)) + (-step (col 21) (col 24)) = step (col 48) (col 64) + (-step (col 21) (col 64)) := by
    simpa only [reverseStep _ _ e24_48, reverseStep _ _ e21_24, reverseStep _ _ e21_64] using squareStep _ _ _ _ e24_48.symm e21_24.symm e48_64 e21_64.symm
  have s2_3 : step (col 21) (col 22) + step (col 22) (col 45) = (-step (col 5) (col 21)) + step (col 5) (col 45) := by
    simpa only [reverseStep _ _ e5_21] using squareStep _ _ _ _ e21_22 e22_45 e5_21.symm e5_45
  have s2_5 : step (col 45) (col 66) + step (col 66) (col 90) = step (col 45) (col 76) + step (col 76) (col 90) := by
    exact squareStep _ _ _ _ e45_66 e66_90 e45_76 e76_90
  have s2_7 : (-step (col 12) (col 90)) + step (col 12) (col 23) = (-step (col 28) (col 90)) + (-step (col 23) (col 28)) := by
    simpa only [reverseStep _ _ e12_90, reverseStep _ _ e28_90, reverseStep _ _ e23_28] using squareStep _ _ _ _ e12_90.symm e12_23 e28_90.symm e23_28.symm
  have s2_9 : step (col 23) (col 38) + (-step (col 8) (col 38)) = step (col 23) (col 75) + (-step (col 8) (col 75)) := by
    simpa only [reverseStep _ _ e8_38, reverseStep _ _ e8_75] using squareStep _ _ _ _ e23_38 e8_38.symm e23_75 e8_75.symm
  have s2_11 : (-step (col 6) (col 8)) + step (col 6) (col 88) = step (col 8) (col 35) + step (col 35) (col 88) := by
    simpa only [reverseStep _ _ e6_8] using squareStep _ _ _ _ e6_8.symm e6_88 e8_35 e35_88
  have s2_13 : (-step (col 13) (col 88)) + step (col 13) (col 72) = (-step (col 46) (col 88)) + step (col 46) (col 72) := by
    simpa only [reverseStep _ _ e13_88, reverseStep _ _ e46_88] using squareStep _ _ _ _ e13_88.symm e13_72 e46_88.symm e46_72
  have s2_15 : step (col 72) (col 93) + (-step (col 80) (col 93)) = (-step (col 39) (col 72)) + step (col 39) (col 80) := by
    simpa only [reverseStep _ _ e80_93, reverseStep _ _ e39_72] using squareStep _ _ _ _ e72_93 e80_93.symm e39_72.symm e39_80
  have s2_17 : (-step (col 1) (col 80)) + step (col 1) (col 49) = (-step (col 30) (col 80)) + step (col 30) (col 49) := by
    simpa only [reverseStep _ _ e1_80, reverseStep _ _ e30_80] using squareStep _ _ _ _ e1_80.symm e1_49 e30_80.symm e30_49
  have s2_19 : step (col 49) (col 78) + (-step (col 40) (col 78)) = (-step (col 31) (col 49)) + step (col 31) (col 40) := by
    simpa only [reverseStep _ _ e40_78, reverseStep _ _ e31_49] using squareStep _ _ _ _ e49_78 e40_78.symm e31_49.symm e31_40
  have s2_21 : (-step (col 9) (col 40)) + step (col 9) (col 41) = step (col 40) (col 79) + (-step (col 41) (col 79)) := by
    simpa only [reverseStep _ _ e9_40, reverseStep _ _ e41_79] using squareStep _ _ _ _ e9_40.symm e9_41 e40_79 e41_79.symm
  have s2_23 : (-step (col 33) (col 41)) + (-step (col 7) (col 33)) = step (col 41) (col 62) + (-step (col 7) (col 62)) := by
    simpa only [reverseStep _ _ e33_41, reverseStep _ _ e7_33, reverseStep _ _ e7_62] using squareStep _ _ _ _ e33_41.symm e7_33.symm e41_62 e7_62.symm
  have s2_25 : step (col 7) (col 47) + (-step (col 42) (col 47)) = step (col 7) (col 32) + step (col 32) (col 42) := by
    simpa only [reverseStep _ _ e42_47] using squareStep _ _ _ _ e7_47 e42_47.symm e7_32 e32_42
  have s2_27 : step (col 42) (col 94) + (-step (col 15) (col 94)) = step (col 42) (col 69) + (-step (col 15) (col 69)) := by
    simpa only [reverseStep _ _ e15_94, reverseStep _ _ e15_69] using squareStep _ _ _ _ e42_94 e15_94.symm e42_69 e15_69.symm
  have s2_29 : step (col 15) (col 68) + (-step (col 55) (col 68)) = (-step (col 11) (col 15)) + step (col 11) (col 55) := by
    simpa only [reverseStep _ _ e55_68, reverseStep _ _ e11_15] using squareStep _ _ _ _ e15_68 e55_68.symm e11_15.symm e11_55
  have s2_31 : (-step (col 14) (col 55)) + step (col 14) (col 18) = step (col 55) (col 87) + (-step (col 18) (col 87)) := by
    simpa only [reverseStep _ _ e14_55, reverseStep _ _ e18_87] using squareStep _ _ _ _ e14_55.symm e14_18 e55_87 e18_87.symm
  have s2_33 : step (col 18) (col 74) + (-step (col 48) (col 74)) = step (col 18) (col 57) + (-step (col 48) (col 57)) := by
    simpa only [reverseStep _ _ e48_74, reverseStep _ _ e48_57] using squareStep _ _ _ _ e18_74 e48_74.symm e18_57 e48_57.symm
  have s3_0 : (-step (col 48) (col 57)) + step (col 48) (col 64) = (-step (col 43) (col 57)) + step (col 43) (col 64) := by
    simpa only [reverseStep _ _ e48_57, reverseStep _ _ e43_57] using squareStep _ _ _ _ e48_57.symm e48_64 e43_57.symm e43_64
  have s3_2 : (-step (col 21) (col 64)) + (-step (col 5) (col 21)) = (-step (col 43) (col 64)) + (-step (col 5) (col 43)) := by
    simpa only [reverseStep _ _ e21_64, reverseStep _ _ e5_21, reverseStep _ _ e43_64, reverseStep _ _ e5_43] using squareStep _ _ _ _ e21_64.symm e5_21.symm e43_64.symm e5_43.symm
  have s3_4 : step (col 5) (col 45) + step (col 45) (col 76) = step (col 5) (col 43) + step (col 43) (col 76) := by
    exact squareStep _ _ _ _ e5_45 e45_76 e5_43 e43_76
  have s3_6 : step (col 76) (col 90) + (-step (col 28) (col 90)) = (-step (col 43) (col 76)) + (-step (col 28) (col 43)) := by
    simpa only [reverseStep _ _ e28_90, reverseStep _ _ e43_76, reverseStep _ _ e28_43] using squareStep _ _ _ _ e76_90 e28_90.symm e43_76.symm e28_43.symm
  have s3_8 : (-step (col 23) (col 28)) + step (col 23) (col 75) = step (col 28) (col 43) + step (col 43) (col 75) := by
    simpa only [reverseStep _ _ e23_28] using squareStep _ _ _ _ e23_28.symm e23_75 e28_43 e43_75
  have s3_10 : (-step (col 8) (col 75)) + step (col 8) (col 35) = (-step (col 43) (col 75)) + (-step (col 35) (col 43)) := by
    simpa only [reverseStep _ _ e8_75, reverseStep _ _ e43_75, reverseStep _ _ e35_43] using squareStep _ _ _ _ e8_75.symm e8_35 e43_75.symm e35_43.symm
  have s3_12 : step (col 35) (col 88) + (-step (col 46) (col 88)) = step (col 35) (col 43) + step (col 43) (col 46) := by
    simpa only [reverseStep _ _ e46_88] using squareStep _ _ _ _ e35_88 e46_88.symm e35_43 e43_46
  have s3_14 : step (col 46) (col 72) + (-step (col 39) (col 72)) = (-step (col 43) (col 46)) + (-step (col 39) (col 43)) := by
    simpa only [reverseStep _ _ e39_72, reverseStep _ _ e43_46, reverseStep _ _ e39_43] using squareStep _ _ _ _ e46_72 e39_72.symm e43_46.symm e39_43.symm
  have s3_16 : step (col 39) (col 80) + (-step (col 30) (col 80)) = step (col 39) (col 43) + (-step (col 30) (col 43)) := by
    simpa only [reverseStep _ _ e30_80, reverseStep _ _ e30_43] using squareStep _ _ _ _ e39_80 e30_80.symm e39_43 e30_43.symm
  have s3_18 : step (col 30) (col 49) + (-step (col 31) (col 49)) = step (col 30) (col 43) + (-step (col 31) (col 43)) := by
    simpa only [reverseStep _ _ e31_49, reverseStep _ _ e31_43] using squareStep _ _ _ _ e30_49 e31_49.symm e30_43 e31_43.symm
  have s3_20 : step (col 31) (col 40) + step (col 40) (col 79) = step (col 31) (col 43) + step (col 43) (col 79) := by
    exact squareStep _ _ _ _ e31_40 e40_79 e31_43 e43_79
  have s3_22 : (-step (col 41) (col 79)) + step (col 41) (col 62) = (-step (col 43) (col 79)) + step (col 43) (col 62) := by
    simpa only [reverseStep _ _ e41_79, reverseStep _ _ e43_79] using squareStep _ _ _ _ e41_79.symm e41_62 e43_79.symm e43_62
  have s3_24 : (-step (col 7) (col 62)) + step (col 7) (col 32) = (-step (col 43) (col 62)) + (-step (col 32) (col 43)) := by
    simpa only [reverseStep _ _ e7_62, reverseStep _ _ e43_62, reverseStep _ _ e32_43] using squareStep _ _ _ _ e7_62.symm e7_32 e43_62.symm e32_43.symm
  have s3_26 : step (col 32) (col 42) + step (col 42) (col 69) = step (col 32) (col 43) + step (col 43) (col 69) := by
    exact squareStep _ _ _ _ e32_42 e42_69 e32_43 e43_69
  have s3_28 : (-step (col 15) (col 69)) + (-step (col 11) (col 15)) = (-step (col 43) (col 69)) + (-step (col 11) (col 43)) := by
    simpa only [reverseStep _ _ e15_69, reverseStep _ _ e11_15, reverseStep _ _ e43_69, reverseStep _ _ e11_43] using squareStep _ _ _ _ e15_69.symm e11_15.symm e43_69.symm e11_43.symm
  have s3_30 : step (col 11) (col 55) + step (col 55) (col 87) = step (col 11) (col 43) + step (col 43) (col 87) := by
    exact squareStep _ _ _ _ e11_55 e55_87 e11_43 e43_87
  have s3_32 : (-step (col 18) (col 87)) + step (col 18) (col 57) = (-step (col 43) (col 87)) + step (col 43) (col 57) := by
    simpa only [reverseStep _ _ e18_87, reverseStep _ _ e43_87] using squareStep _ _ _ _ e18_87.symm e18_57 e43_87.symm e43_57
  have cancel : 2 * (step (col 1) (col 24) + step (col 24) (col 78) + (-step (col 22) (col 78)) + (-step (col 9) (col 22)) + step (col 9) (col 66) + (-step (col 33) (col 66)) + (-step (col 12) (col 33)) + step (col 12) (col 47) + (-step (col 38) (col 47)) + step (col 38) (col 94) + (-step (col 6) (col 94)) + step (col 6) (col 68) + (-step (col 13) (col 68)) + step (col 13) (col 14) + step (col 14) (col 93) + (-step (col 74) (col 93)) + (-step (col 1) (col 74))) = 0 := by
    linear_combination s1_0 + s1_2 + s1_4 + s1_6 + s1_8 + s1_10 + s1_12 + s1_14 + s1_16 + s1_18 + s1_20 + s1_22 + s1_24 + s1_26 + s1_28 + s1_30 + s1_32 + s2_1 + s2_3 + s2_5 + s2_7 + s2_9 + s2_11 + s2_13 + s2_15 + s2_17 + s2_19 + s2_21 + s2_23 + s2_25 + s2_27 + s2_29 + s2_31 + s2_33 + s3_0 + s3_2 + s3_4 + s3_6 + s3_8 + s3_10 + s3_12 + s3_14 + s3_16 + s3_18 + s3_20 + s3_22 + s3_24 + s3_26 + s3_28 + s3_30 + s3_32
  have odd0 := oddStep (col 1) (col 24)
  have odd1 := oddStep (col 24) (col 78)
  have odd2 := oddStep (col 22) (col 78)
  have odd3 := oddStep (col 9) (col 22)
  have odd4 := oddStep (col 9) (col 66)
  have odd5 := oddStep (col 33) (col 66)
  have odd6 := oddStep (col 12) (col 33)
  have odd7 := oddStep (col 12) (col 47)
  have odd8 := oddStep (col 38) (col 47)
  have odd9 := oddStep (col 38) (col 94)
  have odd10 := oddStep (col 6) (col 94)
  have odd11 := oddStep (col 6) (col 68)
  have odd12 := oddStep (col 13) (col 68)
  have odd13 := oddStep (col 13) (col 14)
  have odd14 := oddStep (col 14) (col 93)
  have odd15 := oddStep (col 74) (col 93)
  have odd16 := oddStep (col 1) (col 74)
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block1 (col : Nat → Fin 3)
    (e0_4 : col 0 ≠ col 4)
    (e0_82 : col 0 ≠ col 82)
    (e0_89 : col 0 ≠ col 89)
    (e1_24 : col 1 ≠ col 24)
    (e1_49 : col 1 ≠ col 49)
    (e1_74 : col 1 ≠ col 74)
    (e1_80 : col 1 ≠ col 80)
    (e2_27 : col 2 ≠ col 27)
    (e2_36 : col 2 ≠ col 36)
    (e2_70 : col 2 ≠ col 70)
    (e2_83 : col 2 ≠ col 83)
    (e4_53 : col 4 ≠ col 53)
    (e4_58 : col 4 ≠ col 58)
    (e4_77 : col 4 ≠ col 77)
    (e5_21 : col 5 ≠ col 21)
    (e5_43 : col 5 ≠ col 43)
    (e5_45 : col 5 ≠ col 45)
    (e6_8 : col 6 ≠ col 8)
    (e6_68 : col 6 ≠ col 68)
    (e6_88 : col 6 ≠ col 88)
    (e6_94 : col 6 ≠ col 94)
    (e7_32 : col 7 ≠ col 32)
    (e7_33 : col 7 ≠ col 33)
    (e7_47 : col 7 ≠ col 47)
    (e7_62 : col 7 ≠ col 62)
    (e8_35 : col 8 ≠ col 35)
    (e8_38 : col 8 ≠ col 38)
    (e8_75 : col 8 ≠ col 75)
    (e9_22 : col 9 ≠ col 22)
    (e9_40 : col 9 ≠ col 40)
    (e9_41 : col 9 ≠ col 41)
    (e9_66 : col 9 ≠ col 66)
    (e10_60 : col 10 ≠ col 60)
    (e10_67 : col 10 ≠ col 67)
    (e10_89 : col 10 ≠ col 89)
    (e11_15 : col 11 ≠ col 15)
    (e11_43 : col 11 ≠ col 43)
    (e11_55 : col 11 ≠ col 55)
    (e12_23 : col 12 ≠ col 23)
    (e12_33 : col 12 ≠ col 33)
    (e12_47 : col 12 ≠ col 47)
    (e12_90 : col 12 ≠ col 90)
    (e13_14 : col 13 ≠ col 14)
    (e13_68 : col 13 ≠ col 68)
    (e13_72 : col 13 ≠ col 72)
    (e13_88 : col 13 ≠ col 88)
    (e14_18 : col 14 ≠ col 18)
    (e14_55 : col 14 ≠ col 55)
    (e14_93 : col 14 ≠ col 93)
    (e15_68 : col 15 ≠ col 68)
    (e15_69 : col 15 ≠ col 69)
    (e15_94 : col 15 ≠ col 94)
    (e16_52 : col 16 ≠ col 52)
    (e16_82 : col 16 ≠ col 82)
    (e16_89 : col 16 ≠ col 89)
    (e18_57 : col 18 ≠ col 57)
    (e18_74 : col 18 ≠ col 74)
    (e18_87 : col 18 ≠ col 87)
    (e19_25 : col 19 ≠ col 25)
    (e19_65 : col 19 ≠ col 65)
    (e19_81 : col 19 ≠ col 81)
    (e19_85 : col 19 ≠ col 85)
    (e20_29 : col 20 ≠ col 29)
    (e20_37 : col 20 ≠ col 37)
    (e20_86 : col 20 ≠ col 86)
    (e20_92 : col 20 ≠ col 92)
    (e21_22 : col 21 ≠ col 22)
    (e21_24 : col 21 ≠ col 24)
    (e21_64 : col 21 ≠ col 64)
    (e22_45 : col 22 ≠ col 45)
    (e22_78 : col 22 ≠ col 78)
    (e23_28 : col 23 ≠ col 28)
    (e23_38 : col 23 ≠ col 38)
    (e23_75 : col 23 ≠ col 75)
    (e24_48 : col 24 ≠ col 48)
    (e24_78 : col 24 ≠ col 78)
    (e25_43 : col 25 ≠ col 43)
    (e25_51 : col 25 ≠ col 51)
    (e25_53 : col 25 ≠ col 53)
    (e26_34 : col 26 ≠ col 34)
    (e26_54 : col 26 ≠ col 54)
    (e26_56 : col 26 ≠ col 56)
    (e26_85 : col 26 ≠ col 85)
    (e27_37 : col 27 ≠ col 37)
    (e27_73 : col 27 ≠ col 73)
    (e27_86 : col 27 ≠ col 86)
    (e28_43 : col 28 ≠ col 43)
    (e28_90 : col 28 ≠ col 90)
    (e29_34 : col 29 ≠ col 34)
    (e29_65 : col 29 ≠ col 65)
    (e29_85 : col 29 ≠ col 85)
    (e30_43 : col 30 ≠ col 43)
    (e30_49 : col 30 ≠ col 49)
    (e30_80 : col 30 ≠ col 80)
    (e31_40 : col 31 ≠ col 40)
    (e31_43 : col 31 ≠ col 43)
    (e31_49 : col 31 ≠ col 49)
    (e32_42 : col 32 ≠ col 42)
    (e32_54 : col 32 ≠ col 54)
    (e32_85 : col 32 ≠ col 85)
    (e32_96 : col 32 ≠ col 96)
    (e33_41 : col 33 ≠ col 41)
    (e33_66 : col 33 ≠ col 66)
    (e34_44 : col 34 ≠ col 44)
    (e34_86 : col 34 ≠ col 86)
    (e35_43 : col 35 ≠ col 43)
    (e35_88 : col 35 ≠ col 88)
    (e36_73 : col 36 ≠ col 73)
    (e36_89 : col 36 ≠ col 89)
    (e37_50 : col 37 ≠ col 50)
    (e37_63 : col 37 ≠ col 63)
    (e38_45 : col 38 ≠ col 45)
    (e38_47 : col 38 ≠ col 47)
    (e38_94 : col 38 ≠ col 94)
    (e39_43 : col 39 ≠ col 43)
    (e39_72 : col 39 ≠ col 72)
    (e39_80 : col 39 ≠ col 80)
    (e40_78 : col 40 ≠ col 78)
    (e40_79 : col 40 ≠ col 79)
    (e41_62 : col 41 ≠ col 62)
    (e41_79 : col 41 ≠ col 79)
    (e42_47 : col 42 ≠ col 47)
    (e42_69 : col 42 ≠ col 69)
    (e42_94 : col 42 ≠ col 94)
    (e43_46 : col 43 ≠ col 46)
    (e43_57 : col 43 ≠ col 57)
    (e43_62 : col 43 ≠ col 62)
    (e43_64 : col 43 ≠ col 64)
    (e43_69 : col 43 ≠ col 69)
    (e43_75 : col 43 ≠ col 75)
    (e43_76 : col 43 ≠ col 76)
    (e43_79 : col 43 ≠ col 79)
    (e43_87 : col 43 ≠ col 87)
    (e44_56 : col 44 ≠ col 56)
    (e44_70 : col 44 ≠ col 70)
    (e44_91 : col 44 ≠ col 91)
    (e45_66 : col 45 ≠ col 66)
    (e45_76 : col 45 ≠ col 76)
    (e46_72 : col 46 ≠ col 72)
    (e46_88 : col 46 ≠ col 88)
    (e48_57 : col 48 ≠ col 57)
    (e48_64 : col 48 ≠ col 64)
    (e48_74 : col 48 ≠ col 74)
    (e49_78 : col 49 ≠ col 78)
    (e50_54 : col 50 ≠ col 54)
    (e50_92 : col 50 ≠ col 92)
    (e50_96 : col 50 ≠ col 96)
    (e51_52 : col 51 ≠ col 52)
    (e51_82 : col 51 ≠ col 82)
    (e51_96 : col 51 ≠ col 96)
    (e52_63 : col 52 ≠ col 63)
    (e52_84 : col 52 ≠ col 84)
    (e53_81 : col 53 ≠ col 81)
    (e53_82 : col 53 ≠ col 82)
    (e54_59 : col 54 ≠ col 59)
    (e55_68 : col 55 ≠ col 68)
    (e55_87 : col 55 ≠ col 87)
    (e56_59 : col 56 ≠ col 59)
    (e56_71 : col 56 ≠ col 71)
    (e58_60 : col 58 ≠ col 60)
    (e58_71 : col 58 ≠ col 71)
    (e58_81 : col 58 ≠ col 81)
    (e59_61 : col 59 ≠ col 61)
    (e59_92 : col 59 ≠ col 92)
    (e60_77 : col 60 ≠ col 77)
    (e60_91 : col 60 ≠ col 91)
    (e61_65 : col 61 ≠ col 65)
    (e61_71 : col 61 ≠ col 71)
    (e61_81 : col 61 ≠ col 81)
    (e63_73 : col 63 ≠ col 73)
    (e63_96 : col 63 ≠ col 96)
    (e65_92 : col 65 ≠ col 92)
    (e66_90 : col 66 ≠ col 90)
    (e67_70 : col 67 ≠ col 70)
    (e67_83 : col 67 ≠ col 83)
    (e67_91 : col 67 ≠ col 91)
    (e70_86 : col 70 ≠ col 86)
    (e71_91 : col 71 ≠ col 91)
    (e72_93 : col 72 ≠ col 93)
    (e73_84 : col 73 ≠ col 84)
    (e74_93 : col 74 ≠ col 93)
    (e76_90 : col 76 ≠ col 90)
    (e77_89 : col 77 ≠ col 89)
    (e80_93 : col 80 ≠ col 93)
    (e83_89 : col 83 ≠ col 89)
    (e84_89 : col 84 ≠ col 89)
    : False := by
  have eq25 : col 25 = col 32 := by
    by_contra e25_32
    exact block10 col e0_4 e0_82 e0_89 e2_27 e2_36 e2_70 e2_83 e4_53 e4_58 e4_77 e10_60 e10_67 e10_89 e16_52 e16_82 e16_89 e19_25 e19_65 e19_81 e19_85 e20_29 e20_37 e20_86 e20_92 e25_32 e25_51 e25_53 e26_34 e26_54 e26_56 e26_85 e27_37 e27_73 e27_86 e29_34 e29_65 e29_85 e32_54 e32_85 e32_96 e34_44 e34_86 e36_73 e36_89 e37_50 e37_63 e44_56 e44_70 e44_91 e50_54 e50_92 e50_96 e51_52 e51_82 e51_96 e52_63 e52_84 e53_81 e53_82 e54_59 e56_59 e56_71 e58_60 e58_71 e58_81 e59_61 e59_92 e60_77 e60_91 e61_65 e61_71 e61_81 e63_73 e63_96 e65_92 e67_70 e67_83 e67_91 e70_86 e71_91 e73_84 e77_89 e83_89 e84_89
  have eq43 : col 32 = col 43 := by
    by_contra e32_43
    exact block11 col e1_24 e1_49 e1_74 e1_80 e5_21 e5_43 e5_45 e6_8 e6_68 e6_88 e6_94 e7_32 e7_33 e7_47 e7_62 e8_35 e8_38 e8_75 e9_22 e9_40 e9_41 e9_66 e11_15 e11_43 e11_55 e12_23 e12_33 e12_47 e12_90 e13_14 e13_68 e13_72 e13_88 e14_18 e14_55 e14_93 e15_68 e15_69 e15_94 e18_57 e18_74 e18_87 e21_22 e21_24 e21_64 e22_45 e22_78 e23_28 e23_38 e23_75 e24_48 e24_78 e28_43 e28_90 e30_43 e30_49 e30_80 e31_40 e31_43 e31_49 e32_42 e32_43 e33_41 e33_66 e35_43 e35_88 e38_45 e38_47 e38_94 e39_43 e39_72 e39_80 e40_78 e40_79 e41_62 e41_79 e42_47 e42_69 e42_94 e43_46 e43_57 e43_62 e43_64 e43_69 e43_75 e43_76 e43_79 e43_87 e45_66 e45_76 e46_72 e46_88 e48_57 e48_64 e48_74 e49_78 e55_68 e55_87 e66_90 e72_93 e74_93 e76_90 e80_93
  exact e25_43 (eq25.trans eq43)

end PEqualNP.Outside.L_lib_28043_aux

open PEqualNP.Outside.L_lib_28043_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_28043 : (
∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 82), (0, 89), (1, 24), (1, 49), (1, 74), (1, 80), (2, 27), (2, 36), (2, 70), (2, 83), (3, 23), (3, 51), (4, 53), (4, 58), (4, 77), (5, 21), (5, 43), (5, 45), (6, 8), (6, 68), (6, 88), (6, 94), (7, 32), (7, 33), (7, 47), (7, 62), (8, 35), (8, 38), (8, 75), (9, 22), (9, 40), (9, 41), (9, 66), (10, 17), (10, 60), (10, 67), (10, 89), (11, 15), (11, 43), (11, 55), (12, 23), (12, 33), (12, 47), (12, 90), (13, 14), (13, 68), (13, 72), (13, 88), (14, 18), (14, 55), (14, 93), (15, 68), (15, 69), (15, 94), (16, 52), (16, 82), (16, 89), (17, 62), (18, 57), (18, 74), (18, 87), (19, 25), (19, 65), (19, 81), (19, 85), (20, 29), (20, 37), (20, 86), (20, 92), (21, 22), (21, 24), (21, 64), (22, 45), (22, 78), (23, 28), (23, 38), (23, 75), (24, 48), (24, 78), (25, 43), (25, 51), (25, 53), (26, 34), (26, 54), (26, 56), (26, 85), (27, 37), (27, 73), (27, 86), (28, 43), (28, 90), (29, 34), (29, 65), (29, 85), (30, 43), (30, 49), (30, 80), (31, 40), (31, 43), (31, 49), (32, 42), (32, 54), (32, 85), (32, 95), (32, 96), (33, 41), (33, 66), (34, 44), (34, 86), (35, 43), (35, 88), (36, 73), (36, 89), (37, 50), (37, 63), (38, 45), (38, 47), (38, 94), (39, 43), (39, 72), (39, 80), (40, 78), (40, 79), (41, 62), (41, 79), (42, 47), (42, 69), (42, 94), (43, 46), (43, 57), (43, 62), (43, 64), (43, 69), (43, 75), (43, 76), (43, 79), (43, 87), (44, 56), (44, 70), (44, 91), (45, 66), (45, 76), (46, 72), (46, 88), (48, 57), (48, 64), (48, 74), (49, 78), (50, 54), (50, 92), (50, 95), (50, 96), (51, 52), (51, 82), (51, 96), (52, 63), (52, 84), (53, 81), (53, 82), (54, 59), (55, 68), (55, 87), (56, 59), (56, 71), (58, 60), (58, 71), (58, 81), (59, 61), (59, 92), (60, 77), (60, 91), (61, 65), (61, 71), (61, 81), (63, 73), (63, 96), (65, 92), (66, 90), (67, 70), (67, 83), (67, 91), (70, 86), (71, 91), (72, 93), (73, 84), (74, 93), (76, 90), (77, 89), (80, 93), (83, 89), (84, 89)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
) := by
  rintro E rfl ⟨col, proper⟩
  apply block1 col
  · exact proper (0, 4) (by decide +kernel)
  · exact proper (0, 82) (by decide +kernel)
  · exact proper (0, 89) (by decide +kernel)
  · exact proper (1, 24) (by decide +kernel)
  · exact proper (1, 49) (by decide +kernel)
  · exact proper (1, 74) (by decide +kernel)
  · exact proper (1, 80) (by decide +kernel)
  · exact proper (2, 27) (by decide +kernel)
  · exact proper (2, 36) (by decide +kernel)
  · exact proper (2, 70) (by decide +kernel)
  · exact proper (2, 83) (by decide +kernel)
  · exact proper (4, 53) (by decide +kernel)
  · exact proper (4, 58) (by decide +kernel)
  · exact proper (4, 77) (by decide +kernel)
  · exact proper (5, 21) (by decide +kernel)
  · exact proper (5, 43) (by decide +kernel)
  · exact proper (5, 45) (by decide +kernel)
  · exact proper (6, 8) (by decide +kernel)
  · exact proper (6, 68) (by decide +kernel)
  · exact proper (6, 88) (by decide +kernel)
  · exact proper (6, 94) (by decide +kernel)
  · exact proper (7, 32) (by decide +kernel)
  · exact proper (7, 33) (by decide +kernel)
  · exact proper (7, 47) (by decide +kernel)
  · exact proper (7, 62) (by decide +kernel)
  · exact proper (8, 35) (by decide +kernel)
  · exact proper (8, 38) (by decide +kernel)
  · exact proper (8, 75) (by decide +kernel)
  · exact proper (9, 22) (by decide +kernel)
  · exact proper (9, 40) (by decide +kernel)
  · exact proper (9, 41) (by decide +kernel)
  · exact proper (9, 66) (by decide +kernel)
  · exact proper (10, 60) (by decide +kernel)
  · exact proper (10, 67) (by decide +kernel)
  · exact proper (10, 89) (by decide +kernel)
  · exact proper (11, 15) (by decide +kernel)
  · exact proper (11, 43) (by decide +kernel)
  · exact proper (11, 55) (by decide +kernel)
  · exact proper (12, 23) (by decide +kernel)
  · exact proper (12, 33) (by decide +kernel)
  · exact proper (12, 47) (by decide +kernel)
  · exact proper (12, 90) (by decide +kernel)
  · exact proper (13, 14) (by decide +kernel)
  · exact proper (13, 68) (by decide +kernel)
  · exact proper (13, 72) (by decide +kernel)
  · exact proper (13, 88) (by decide +kernel)
  · exact proper (14, 18) (by decide +kernel)
  · exact proper (14, 55) (by decide +kernel)
  · exact proper (14, 93) (by decide +kernel)
  · exact proper (15, 68) (by decide +kernel)
  · exact proper (15, 69) (by decide +kernel)
  · exact proper (15, 94) (by decide +kernel)
  · exact proper (16, 52) (by decide +kernel)
  · exact proper (16, 82) (by decide +kernel)
  · exact proper (16, 89) (by decide +kernel)
  · exact proper (18, 57) (by decide +kernel)
  · exact proper (18, 74) (by decide +kernel)
  · exact proper (18, 87) (by decide +kernel)
  · exact proper (19, 25) (by decide +kernel)
  · exact proper (19, 65) (by decide +kernel)
  · exact proper (19, 81) (by decide +kernel)
  · exact proper (19, 85) (by decide +kernel)
  · exact proper (20, 29) (by decide +kernel)
  · exact proper (20, 37) (by decide +kernel)
  · exact proper (20, 86) (by decide +kernel)
  · exact proper (20, 92) (by decide +kernel)
  · exact proper (21, 22) (by decide +kernel)
  · exact proper (21, 24) (by decide +kernel)
  · exact proper (21, 64) (by decide +kernel)
  · exact proper (22, 45) (by decide +kernel)
  · exact proper (22, 78) (by decide +kernel)
  · exact proper (23, 28) (by decide +kernel)
  · exact proper (23, 38) (by decide +kernel)
  · exact proper (23, 75) (by decide +kernel)
  · exact proper (24, 48) (by decide +kernel)
  · exact proper (24, 78) (by decide +kernel)
  · exact proper (25, 43) (by decide +kernel)
  · exact proper (25, 51) (by decide +kernel)
  · exact proper (25, 53) (by decide +kernel)
  · exact proper (26, 34) (by decide +kernel)
  · exact proper (26, 54) (by decide +kernel)
  · exact proper (26, 56) (by decide +kernel)
  · exact proper (26, 85) (by decide +kernel)
  · exact proper (27, 37) (by decide +kernel)
  · exact proper (27, 73) (by decide +kernel)
  · exact proper (27, 86) (by decide +kernel)
  · exact proper (28, 43) (by decide +kernel)
  · exact proper (28, 90) (by decide +kernel)
  · exact proper (29, 34) (by decide +kernel)
  · exact proper (29, 65) (by decide +kernel)
  · exact proper (29, 85) (by decide +kernel)
  · exact proper (30, 43) (by decide +kernel)
  · exact proper (30, 49) (by decide +kernel)
  · exact proper (30, 80) (by decide +kernel)
  · exact proper (31, 40) (by decide +kernel)
  · exact proper (31, 43) (by decide +kernel)
  · exact proper (31, 49) (by decide +kernel)
  · exact proper (32, 42) (by decide +kernel)
  · exact proper (32, 54) (by decide +kernel)
  · exact proper (32, 85) (by decide +kernel)
  · exact proper (32, 96) (by decide +kernel)
  · exact proper (33, 41) (by decide +kernel)
  · exact proper (33, 66) (by decide +kernel)
  · exact proper (34, 44) (by decide +kernel)
  · exact proper (34, 86) (by decide +kernel)
  · exact proper (35, 43) (by decide +kernel)
  · exact proper (35, 88) (by decide +kernel)
  · exact proper (36, 73) (by decide +kernel)
  · exact proper (36, 89) (by decide +kernel)
  · exact proper (37, 50) (by decide +kernel)
  · exact proper (37, 63) (by decide +kernel)
  · exact proper (38, 45) (by decide +kernel)
  · exact proper (38, 47) (by decide +kernel)
  · exact proper (38, 94) (by decide +kernel)
  · exact proper (39, 43) (by decide +kernel)
  · exact proper (39, 72) (by decide +kernel)
  · exact proper (39, 80) (by decide +kernel)
  · exact proper (40, 78) (by decide +kernel)
  · exact proper (40, 79) (by decide +kernel)
  · exact proper (41, 62) (by decide +kernel)
  · exact proper (41, 79) (by decide +kernel)
  · exact proper (42, 47) (by decide +kernel)
  · exact proper (42, 69) (by decide +kernel)
  · exact proper (42, 94) (by decide +kernel)
  · exact proper (43, 46) (by decide +kernel)
  · exact proper (43, 57) (by decide +kernel)
  · exact proper (43, 62) (by decide +kernel)
  · exact proper (43, 64) (by decide +kernel)
  · exact proper (43, 69) (by decide +kernel)
  · exact proper (43, 75) (by decide +kernel)
  · exact proper (43, 76) (by decide +kernel)
  · exact proper (43, 79) (by decide +kernel)
  · exact proper (43, 87) (by decide +kernel)
  · exact proper (44, 56) (by decide +kernel)
  · exact proper (44, 70) (by decide +kernel)
  · exact proper (44, 91) (by decide +kernel)
  · exact proper (45, 66) (by decide +kernel)
  · exact proper (45, 76) (by decide +kernel)
  · exact proper (46, 72) (by decide +kernel)
  · exact proper (46, 88) (by decide +kernel)
  · exact proper (48, 57) (by decide +kernel)
  · exact proper (48, 64) (by decide +kernel)
  · exact proper (48, 74) (by decide +kernel)
  · exact proper (49, 78) (by decide +kernel)
  · exact proper (50, 54) (by decide +kernel)
  · exact proper (50, 92) (by decide +kernel)
  · exact proper (50, 96) (by decide +kernel)
  · exact proper (51, 52) (by decide +kernel)
  · exact proper (51, 82) (by decide +kernel)
  · exact proper (51, 96) (by decide +kernel)
  · exact proper (52, 63) (by decide +kernel)
  · exact proper (52, 84) (by decide +kernel)
  · exact proper (53, 81) (by decide +kernel)
  · exact proper (53, 82) (by decide +kernel)
  · exact proper (54, 59) (by decide +kernel)
  · exact proper (55, 68) (by decide +kernel)
  · exact proper (55, 87) (by decide +kernel)
  · exact proper (56, 59) (by decide +kernel)
  · exact proper (56, 71) (by decide +kernel)
  · exact proper (58, 60) (by decide +kernel)
  · exact proper (58, 71) (by decide +kernel)
  · exact proper (58, 81) (by decide +kernel)
  · exact proper (59, 61) (by decide +kernel)
  · exact proper (59, 92) (by decide +kernel)
  · exact proper (60, 77) (by decide +kernel)
  · exact proper (60, 91) (by decide +kernel)
  · exact proper (61, 65) (by decide +kernel)
  · exact proper (61, 71) (by decide +kernel)
  · exact proper (61, 81) (by decide +kernel)
  · exact proper (63, 73) (by decide +kernel)
  · exact proper (63, 96) (by decide +kernel)
  · exact proper (65, 92) (by decide +kernel)
  · exact proper (66, 90) (by decide +kernel)
  · exact proper (67, 70) (by decide +kernel)
  · exact proper (67, 83) (by decide +kernel)
  · exact proper (67, 91) (by decide +kernel)
  · exact proper (70, 86) (by decide +kernel)
  · exact proper (71, 91) (by decide +kernel)
  · exact proper (72, 93) (by decide +kernel)
  · exact proper (73, 84) (by decide +kernel)
  · exact proper (74, 93) (by decide +kernel)
  · exact proper (76, 90) (by decide +kernel)
  · exact proper (77, 89) (by decide +kernel)
  · exact proper (80, 93) (by decide +kernel)
  · exact proper (83, 89) (by decide +kernel)
  · exact proper (84, 89) (by decide +kernel)
