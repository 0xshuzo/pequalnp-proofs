import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Notation

namespace PEqualNP.Outside.L_lib_28059_aux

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
    (e1_23 : col 1 ≠ col 23)
    (e1_52 : col 1 ≠ col 52)
    (e1_82 : col 1 ≠ col 82)
    (e1_98 : col 1 ≠ col 98)
    (e5_51 : col 5 ≠ col 51)
    (e5_77 : col 5 ≠ col 77)
    (e5_90 : col 5 ≠ col 90)
    (e5_95 : col 5 ≠ col 95)
    (e6_10 : col 6 ≠ col 10)
    (e6_90 : col 6 ≠ col 90)
    (e6_91 : col 6 ≠ col 91)
    (e6_95 : col 6 ≠ col 95)
    (e9_10 : col 9 ≠ col 10)
    (e9_25 : col 9 ≠ col 25)
    (e9_59 : col 9 ≠ col 59)
    (e9_91 : col 9 ≠ col 91)
    (e10_53 : col 10 ≠ col 53)
    (e11_15 : col 11 ≠ col 15)
    (e11_43 : col 11 ≠ col 43)
    (e11_68 : col 11 ≠ col 68)
    (e11_74 : col 11 ≠ col 74)
    (e15_31 : col 15 ≠ col 31)
    (e15_63 : col 15 ≠ col 63)
    (e15_71 : col 15 ≠ col 71)
    (e16_31 : col 16 ≠ col 31)
    (e16_73 : col 16 ≠ col 73)
    (e16_75 : col 16 ≠ col 75)
    (e16_84 : col 16 ≠ col 84)
    (e19_27 : col 19 ≠ col 27)
    (e19_28 : col 19 ≠ col 28)
    (e19_63 : col 19 ≠ col 63)
    (e19_71 : col 19 ≠ col 71)
    (e23_73 : col 23 ≠ col 73)
    (e23_80 : col 23 ≠ col 80)
    (e23_84 : col 23 ≠ col 84)
    (e25_53 : col 25 ≠ col 53)
    (e25_75 : col 25 ≠ col 75)
    (e27_58 : col 27 ≠ col 58)
    (e27_65 : col 27 ≠ col 65)
    (e27_85 : col 27 ≠ col 85)
    (e28_65 : col 28 ≠ col 65)
    (e28_90 : col 28 ≠ col 90)
    (e28_91 : col 28 ≠ col 91)
    (e29_53 : col 29 ≠ col 53)
    (e29_80 : col 29 ≠ col 80)
    (e29_85 : col 29 ≠ col 85)
    (e31_43 : col 31 ≠ col 43)
    (e31_59 : col 31 ≠ col 59)
    (e34_47 : col 34 ≠ col 47)
    (e34_51 : col 34 ≠ col 51)
    (e34_77 : col 34 ≠ col 77)
    (e34_81 : col 34 ≠ col 81)
    (e43_47 : col 43 ≠ col 47)
    (e43_73 : col 43 ≠ col 73)
    (e46_53 : col 46 ≠ col 53)
    (e46_75 : col 46 ≠ col 75)
    (e46_84 : col 46 ≠ col 84)
    (e47_52 : col 47 ≠ col 52)
    (e47_74 : col 47 ≠ col 74)
    (e51_52 : col 51 ≠ col 52)
    (e51_98 : col 51 ≠ col 98)
    (e52_73 : col 52 ≠ col 73)
    (e53_55 : col 53 ≠ col 55)
    (e53_61 : col 53 ≠ col 61)
    (e53_76 : col 53 ≠ col 76)
    (e53_77 : col 53 ≠ col 77)
    (e53_81 : col 53 ≠ col 81)
    (e53_92 : col 53 ≠ col 92)
    (e53_95 : col 53 ≠ col 95)
    (e55_58 : col 55 ≠ col 58)
    (e55_85 : col 55 ≠ col 85)
    (e58_63 : col 58 ≠ col 63)
    (e58_76 : col 58 ≠ col 76)
    (e59_71 : col 59 ≠ col 71)
    (e59_75 : col 59 ≠ col 75)
    (e61_68 : col 61 ≠ col 68)
    (e61_74 : col 61 ≠ col 74)
    (e63_68 : col 63 ≠ col 68)
    (e65_82 : col 65 ≠ col 82)
    (e65_98 : col 65 ≠ col 98)
    (e68_76 : col 68 ≠ col 76)
    (e71_91 : col 71 ≠ col 91)
    (e74_81 : col 74 ≠ col 81)
    (e80_82 : col 80 ≠ col 82)
    (e80_92 : col 80 ≠ col 92)
    (e82_85 : col 82 ≠ col 85)
    (e84_92 : col 84 ≠ col 92)
    (e90_98 : col 90 ≠ col 98)
    : False := by
  have s1_0 : (-step (col 1) (col 98)) + step (col 1) (col 52) = (-step (col 51) (col 98)) + step (col 51) (col 52) := by
    simpa only [reverseStep _ _ e1_98, reverseStep _ _ e51_98] using squareStep _ _ _ _ e1_98.symm e1_52 e51_98.symm e51_52
  have s1_2 : step (col 52) (col 73) + (-step (col 43) (col 73)) = (-step (col 47) (col 52)) + (-step (col 43) (col 47)) := by
    simpa only [reverseStep _ _ e43_73, reverseStep _ _ e47_52, reverseStep _ _ e43_47] using squareStep _ _ _ _ e52_73 e43_73.symm e47_52.symm e43_47.symm
  have s1_4 : (-step (col 31) (col 43)) + (-step (col 15) (col 31)) = (-step (col 11) (col 43)) + step (col 11) (col 15) := by
    simpa only [reverseStep _ _ e31_43, reverseStep _ _ e15_31, reverseStep _ _ e11_43] using squareStep _ _ _ _ e31_43.symm e15_31.symm e11_43.symm e11_15
  have s1_6 : step (col 15) (col 71) + (-step (col 19) (col 71)) = step (col 15) (col 63) + (-step (col 19) (col 63)) := by
    simpa only [reverseStep _ _ e19_71, reverseStep _ _ e19_63] using squareStep _ _ _ _ e15_71 e19_71.symm e15_63 e19_63.symm
  have s1_8 : step (col 19) (col 28) + step (col 28) (col 65) = step (col 19) (col 27) + step (col 27) (col 65) := by
    exact squareStep _ _ _ _ e19_28 e28_65 e19_27 e27_65
  have s1_10 : step (col 65) (col 98) + (-step (col 1) (col 98)) = step (col 65) (col 82) + (-step (col 1) (col 82)) := by
    simpa only [reverseStep _ _ e1_98, reverseStep _ _ e1_82] using squareStep _ _ _ _ e65_98 e1_98.symm e65_82 e1_82.symm
  have s1_12 : step (col 1) (col 52) + step (col 52) (col 73) = step (col 1) (col 23) + step (col 23) (col 73) := by
    exact squareStep _ _ _ _ e1_52 e52_73 e1_23 e23_73
  have s1_14 : (-step (col 43) (col 73)) + (-step (col 31) (col 43)) = (-step (col 16) (col 73)) + step (col 16) (col 31) := by
    simpa only [reverseStep _ _ e43_73, reverseStep _ _ e31_43, reverseStep _ _ e16_73] using squareStep _ _ _ _ e43_73.symm e31_43.symm e16_73.symm e16_31
  have s1_16 : (-step (col 15) (col 31)) + step (col 15) (col 71) = step (col 31) (col 59) + step (col 59) (col 71) := by
    simpa only [reverseStep _ _ e15_31] using squareStep _ _ _ _ e15_31.symm e15_71 e31_59 e59_71
  have s1_18 : (-step (col 19) (col 71)) + step (col 19) (col 28) = step (col 71) (col 91) + (-step (col 28) (col 91)) := by
    simpa only [reverseStep _ _ e19_71, reverseStep _ _ e28_91] using squareStep _ _ _ _ e19_71.symm e19_28 e71_91 e28_91.symm
  have s1_20 : step (col 28) (col 65) + step (col 65) (col 98) = step (col 28) (col 90) + step (col 90) (col 98) := by
    exact squareStep _ _ _ _ e28_65 e65_98 e28_90 e90_98
  have s2_1 : step (col 51) (col 52) + (-step (col 47) (col 52)) = (-step (col 34) (col 51)) + step (col 34) (col 47) := by
    simpa only [reverseStep _ _ e47_52, reverseStep _ _ e34_51] using squareStep _ _ _ _ e51_52 e47_52.symm e34_51.symm e34_47
  have s2_3 : (-step (col 43) (col 47)) + (-step (col 11) (col 43)) = step (col 47) (col 74) + (-step (col 11) (col 74)) := by
    simpa only [reverseStep _ _ e43_47, reverseStep _ _ e11_43, reverseStep _ _ e11_74] using squareStep _ _ _ _ e43_47.symm e11_43.symm e47_74 e11_74.symm
  have s2_5 : step (col 11) (col 15) + step (col 15) (col 63) = step (col 11) (col 68) + (-step (col 63) (col 68)) := by
    simpa only [reverseStep _ _ e63_68] using squareStep _ _ _ _ e11_15 e15_63 e11_68 e63_68.symm
  have s2_7 : (-step (col 19) (col 63)) + step (col 19) (col 27) = (-step (col 58) (col 63)) + (-step (col 27) (col 58)) := by
    simpa only [reverseStep _ _ e19_63, reverseStep _ _ e58_63, reverseStep _ _ e27_58] using squareStep _ _ _ _ e19_63.symm e19_27 e58_63.symm e27_58.symm
  have s2_9 : step (col 27) (col 65) + step (col 65) (col 82) = step (col 27) (col 85) + (-step (col 82) (col 85)) := by
    simpa only [reverseStep _ _ e82_85] using squareStep _ _ _ _ e27_65 e65_82 e27_85 e82_85.symm
  have s2_11 : (-step (col 1) (col 82)) + step (col 1) (col 23) = (-step (col 80) (col 82)) + (-step (col 23) (col 80)) := by
    simpa only [reverseStep _ _ e1_82, reverseStep _ _ e80_82, reverseStep _ _ e23_80] using squareStep _ _ _ _ e1_82.symm e1_23 e80_82.symm e23_80.symm
  have s2_13 : step (col 23) (col 73) + (-step (col 16) (col 73)) = step (col 23) (col 84) + (-step (col 16) (col 84)) := by
    simpa only [reverseStep _ _ e16_73, reverseStep _ _ e16_84] using squareStep _ _ _ _ e23_73 e16_73.symm e23_84 e16_84.symm
  have s2_15 : step (col 16) (col 31) + step (col 31) (col 59) = step (col 16) (col 75) + (-step (col 59) (col 75)) := by
    simpa only [reverseStep _ _ e59_75] using squareStep _ _ _ _ e16_31 e31_59 e16_75 e59_75.symm
  have s2_17 : step (col 59) (col 71) + step (col 71) (col 91) = (-step (col 9) (col 59)) + step (col 9) (col 91) := by
    simpa only [reverseStep _ _ e9_59] using squareStep _ _ _ _ e59_71 e71_91 e9_59.symm e9_91
  have s2_19 : (-step (col 28) (col 91)) + step (col 28) (col 90) = (-step (col 6) (col 91)) + step (col 6) (col 90) := by
    simpa only [reverseStep _ _ e28_91, reverseStep _ _ e6_91] using squareStep _ _ _ _ e28_91.symm e28_90 e6_91.symm e6_90
  have s2_21 : step (col 90) (col 98) + (-step (col 51) (col 98)) = (-step (col 5) (col 90)) + step (col 5) (col 51) := by
    simpa only [reverseStep _ _ e51_98, reverseStep _ _ e5_90] using squareStep _ _ _ _ e90_98 e51_98.symm e5_90.symm e5_51
  have s3_0 : step (col 5) (col 51) + (-step (col 34) (col 51)) = step (col 5) (col 77) + (-step (col 34) (col 77)) := by
    simpa only [reverseStep _ _ e34_51, reverseStep _ _ e34_77] using squareStep _ _ _ _ e5_51 e34_51.symm e5_77 e34_77.symm
  have s3_2 : step (col 34) (col 47) + step (col 47) (col 74) = step (col 34) (col 81) + (-step (col 74) (col 81)) := by
    simpa only [reverseStep _ _ e74_81] using squareStep _ _ _ _ e34_47 e47_74 e34_81 e74_81.symm
  have s3_4 : (-step (col 11) (col 74)) + step (col 11) (col 68) = (-step (col 61) (col 74)) + step (col 61) (col 68) := by
    simpa only [reverseStep _ _ e11_74, reverseStep _ _ e61_74] using squareStep _ _ _ _ e11_74.symm e11_68 e61_74.symm e61_68
  have s3_6 : (-step (col 63) (col 68)) + (-step (col 58) (col 63)) = step (col 68) (col 76) + (-step (col 58) (col 76)) := by
    simpa only [reverseStep _ _ e63_68, reverseStep _ _ e58_63, reverseStep _ _ e58_76] using squareStep _ _ _ _ e63_68.symm e58_63.symm e68_76 e58_76.symm
  have s3_8 : (-step (col 27) (col 58)) + step (col 27) (col 85) = (-step (col 55) (col 58)) + step (col 55) (col 85) := by
    simpa only [reverseStep _ _ e27_58, reverseStep _ _ e55_58] using squareStep _ _ _ _ e27_58.symm e27_85 e55_58.symm e55_85
  have s3_10 : (-step (col 82) (col 85)) + (-step (col 80) (col 82)) = (-step (col 29) (col 85)) + step (col 29) (col 80) := by
    simpa only [reverseStep _ _ e82_85, reverseStep _ _ e80_82, reverseStep _ _ e29_85] using squareStep _ _ _ _ e82_85.symm e80_82.symm e29_85.symm e29_80
  have s3_12 : (-step (col 23) (col 80)) + step (col 23) (col 84) = step (col 80) (col 92) + (-step (col 84) (col 92)) := by
    simpa only [reverseStep _ _ e23_80, reverseStep _ _ e84_92] using squareStep _ _ _ _ e23_80.symm e23_84 e80_92 e84_92.symm
  have s3_14 : (-step (col 16) (col 84)) + step (col 16) (col 75) = (-step (col 46) (col 84)) + step (col 46) (col 75) := by
    simpa only [reverseStep _ _ e16_84, reverseStep _ _ e46_84] using squareStep _ _ _ _ e16_84.symm e16_75 e46_84.symm e46_75
  have s3_16 : (-step (col 59) (col 75)) + (-step (col 9) (col 59)) = (-step (col 25) (col 75)) + (-step (col 9) (col 25)) := by
    simpa only [reverseStep _ _ e59_75, reverseStep _ _ e9_59, reverseStep _ _ e25_75, reverseStep _ _ e9_25] using squareStep _ _ _ _ e59_75.symm e9_59.symm e25_75.symm e9_25.symm
  have s3_18 : step (col 9) (col 91) + (-step (col 6) (col 91)) = step (col 9) (col 10) + (-step (col 6) (col 10)) := by
    simpa only [reverseStep _ _ e6_91, reverseStep _ _ e6_10] using squareStep _ _ _ _ e9_91 e6_91.symm e9_10 e6_10.symm
  have s3_20 : step (col 6) (col 90) + (-step (col 5) (col 90)) = step (col 6) (col 95) + (-step (col 5) (col 95)) := by
    simpa only [reverseStep _ _ e5_90, reverseStep _ _ e5_95] using squareStep _ _ _ _ e6_90 e5_90.symm e6_95 e5_95.symm
  have s4_1 : (-step (col 34) (col 77)) + step (col 34) (col 81) = (-step (col 53) (col 77)) + step (col 53) (col 81) := by
    simpa only [reverseStep _ _ e34_77, reverseStep _ _ e53_77] using squareStep _ _ _ _ e34_77.symm e34_81 e53_77.symm e53_81
  have s4_3 : (-step (col 74) (col 81)) + (-step (col 61) (col 74)) = (-step (col 53) (col 81)) + step (col 53) (col 61) := by
    simpa only [reverseStep _ _ e74_81, reverseStep _ _ e61_74, reverseStep _ _ e53_81] using squareStep _ _ _ _ e74_81.symm e61_74.symm e53_81.symm e53_61
  have s4_5 : step (col 61) (col 68) + step (col 68) (col 76) = (-step (col 53) (col 61)) + step (col 53) (col 76) := by
    simpa only [reverseStep _ _ e53_61] using squareStep _ _ _ _ e61_68 e68_76 e53_61.symm e53_76
  have s4_7 : (-step (col 58) (col 76)) + (-step (col 55) (col 58)) = (-step (col 53) (col 76)) + step (col 53) (col 55) := by
    simpa only [reverseStep _ _ e58_76, reverseStep _ _ e55_58, reverseStep _ _ e53_76] using squareStep _ _ _ _ e58_76.symm e55_58.symm e53_76.symm e53_55
  have s4_9 : step (col 55) (col 85) + (-step (col 29) (col 85)) = (-step (col 53) (col 55)) + (-step (col 29) (col 53)) := by
    simpa only [reverseStep _ _ e29_85, reverseStep _ _ e53_55, reverseStep _ _ e29_53] using squareStep _ _ _ _ e55_85 e29_85.symm e53_55.symm e29_53.symm
  have s4_11 : step (col 29) (col 80) + step (col 80) (col 92) = step (col 29) (col 53) + step (col 53) (col 92) := by
    exact squareStep _ _ _ _ e29_80 e80_92 e29_53 e53_92
  have s4_13 : (-step (col 84) (col 92)) + (-step (col 46) (col 84)) = (-step (col 53) (col 92)) + (-step (col 46) (col 53)) := by
    simpa only [reverseStep _ _ e84_92, reverseStep _ _ e46_84, reverseStep _ _ e53_92, reverseStep _ _ e46_53] using squareStep _ _ _ _ e84_92.symm e46_84.symm e53_92.symm e46_53.symm
  have s4_15 : step (col 46) (col 75) + (-step (col 25) (col 75)) = step (col 46) (col 53) + (-step (col 25) (col 53)) := by
    simpa only [reverseStep _ _ e25_75, reverseStep _ _ e25_53] using squareStep _ _ _ _ e46_75 e25_75.symm e46_53 e25_53.symm
  have s4_17 : (-step (col 9) (col 25)) + step (col 9) (col 10) = step (col 25) (col 53) + (-step (col 10) (col 53)) := by
    simpa only [reverseStep _ _ e9_25, reverseStep _ _ e10_53] using squareStep _ _ _ _ e9_25.symm e9_10 e25_53 e10_53.symm
  have s4_19 : (-step (col 6) (col 10)) + step (col 6) (col 95) = step (col 10) (col 53) + step (col 53) (col 95) := by
    simpa only [reverseStep _ _ e6_10] using squareStep _ _ _ _ e6_10.symm e6_95 e10_53 e53_95
  have s4_21 : (-step (col 5) (col 95)) + step (col 5) (col 77) = (-step (col 53) (col 95)) + step (col 53) (col 77) := by
    simpa only [reverseStep _ _ e5_95, reverseStep _ _ e53_95] using squareStep _ _ _ _ e5_95.symm e5_77 e53_95.symm e53_77
  have cancel : 2 * (step (col 1) (col 52) + step (col 52) (col 73) + (-step (col 43) (col 73)) + (-step (col 31) (col 43)) + (-step (col 15) (col 31)) + step (col 15) (col 71) + (-step (col 19) (col 71)) + step (col 19) (col 28) + step (col 28) (col 65) + step (col 65) (col 98) + (-step (col 1) (col 98))) = 0 := by
    linear_combination s1_0 + s1_2 + s1_4 + s1_6 + s1_8 + s1_10 + s1_12 + s1_14 + s1_16 + s1_18 + s1_20 + s2_1 + s2_3 + s2_5 + s2_7 + s2_9 + s2_11 + s2_13 + s2_15 + s2_17 + s2_19 + s2_21 + s3_0 + s3_2 + s3_4 + s3_6 + s3_8 + s3_10 + s3_12 + s3_14 + s3_16 + s3_18 + s3_20 + s4_1 + s4_3 + s4_5 + s4_7 + s4_9 + s4_11 + s4_13 + s4_15 + s4_17 + s4_19 + s4_21
  have odd0 := oddStep (col 1) (col 52)
  have odd1 := oddStep (col 52) (col 73)
  have odd2 := oddStep (col 43) (col 73)
  have odd3 := oddStep (col 31) (col 43)
  have odd4 := oddStep (col 15) (col 31)
  have odd5 := oddStep (col 15) (col 71)
  have odd6 := oddStep (col 19) (col 71)
  have odd7 := oddStep (col 19) (col 28)
  have odd8 := oddStep (col 28) (col 65)
  have odd9 := oddStep (col 65) (col 98)
  have odd10 := oddStep (col 1) (col 98)
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block110 (original : Nat → Fin 3)
    (e15_17 : original 15 ≠ original 17)
    (e15_50 : original 15 ≠ original 50)
    (e15_60 : original 15 ≠ original 60)
    (e15_88 : original 15 ≠ original 88)
    (e17_26 : original 17 ≠ original 26)
    (e17_44 : original 17 ≠ original 44)
    (e17_87 : original 17 ≠ original 87)
    (e26_42 : original 26 ≠ original 42)
    (e26_83 : original 26 ≠ original 83)
    (e26_89 : original 26 ≠ original 89)
    (e35_44 : original 35 ≠ original 44)
    (e35_60 : original 35 ≠ original 60)
    (e35_83 : original 35 ≠ original 83)
    (e35_89 : original 35 ≠ original 89)
    (e42_44 : original 42 ≠ original 44)
    (e42_60 : original 42 ≠ original 60)
    (e42_88 : original 42 ≠ original 88)
    (e44_50 : original 44 ≠ original 50)
    (e50_69 : original 50 ≠ original 69)
    (e50_89 : original 50 ≠ original 89)
    (e60_69 : original 60 ≠ original 69)
    (e69_83 : original 69 ≠ original 83)
    (e69_87 : original 69 ≠ original 87)
    (e83_88 : original 83 ≠ original 88)
    (e87_88 : original 87 ≠ original 88)
    (e87_89 : original 87 ≠ original 89)
    : False := by
  have anchors : original 15 ≠ original 17 := e15_17
  let col := fun v => relabel (original 15) (original 17) (original v)
  have edge1 : col 15 ≠ col 50 := separates _ _ anchors _ _ (e15_50)
  have edge2 : col 15 ≠ col 60 := separates _ _ anchors _ _ (e15_60)
  have edge3 : col 15 ≠ col 88 := separates _ _ anchors _ _ (e15_88)
  have edge4 : col 17 ≠ col 26 := separates _ _ anchors _ _ (e17_26)
  have edge5 : col 17 ≠ col 44 := separates _ _ anchors _ _ (e17_44)
  have edge6 : col 17 ≠ col 87 := separates _ _ anchors _ _ (e17_87)
  have edge7 : col 26 ≠ col 42 := separates _ _ anchors _ _ (e26_42)
  have edge8 : col 26 ≠ col 83 := separates _ _ anchors _ _ (e26_83)
  have edge9 : col 26 ≠ col 89 := separates _ _ anchors _ _ (e26_89)
  have edge10 : col 35 ≠ col 44 := separates _ _ anchors _ _ (e35_44)
  have edge11 : col 35 ≠ col 60 := separates _ _ anchors _ _ (e35_60)
  have edge12 : col 35 ≠ col 83 := separates _ _ anchors _ _ (e35_83)
  have edge13 : col 35 ≠ col 89 := separates _ _ anchors _ _ (e35_89)
  have edge14 : col 42 ≠ col 44 := separates _ _ anchors _ _ (e42_44)
  have edge15 : col 42 ≠ col 60 := separates _ _ anchors _ _ (e42_60)
  have edge16 : col 42 ≠ col 88 := separates _ _ anchors _ _ (e42_88)
  have edge17 : col 44 ≠ col 50 := separates _ _ anchors _ _ (e44_50)
  have edge18 : col 50 ≠ col 69 := separates _ _ anchors _ _ (e50_69)
  have edge19 : col 50 ≠ col 89 := separates _ _ anchors _ _ (e50_89)
  have edge20 : col 60 ≠ col 69 := separates _ _ anchors _ _ (e60_69)
  have edge21 : col 69 ≠ col 83 := separates _ _ anchors _ _ (e69_83)
  have edge22 : col 69 ≠ col 87 := separates _ _ anchors _ _ (e69_87)
  have edge23 : col 83 ≠ col 88 := separates _ _ anchors _ _ (e83_88)
  have edge24 : col 87 ≠ col 88 := separates _ _ anchors _ _ (e87_88)
  have edge25 : col 87 ≠ col 89 := separates _ _ anchors _ _ (e87_89)
  have clause27 : col 26 ≠ 0 → col 26 ≠ 1 → col 26 ≠ 2 → False := hasColor (col 26)
  have clause36 : col 35 ≠ 0 → col 35 ≠ 1 → col 35 ≠ 2 → False := hasColor (col 35)
  have clause43 : col 42 ≠ 0 → col 42 ≠ 1 → col 42 ≠ 2 → False := hasColor (col 42)
  have clause45 : col 44 ≠ 0 → col 44 ≠ 1 → col 44 ≠ 2 → False := hasColor (col 44)
  have clause51 : col 50 ≠ 0 → col 50 ≠ 1 → col 50 ≠ 2 → False := hasColor (col 50)
  have clause61 : col 60 ≠ 0 → col 60 ≠ 1 → col 60 ≠ 2 → False := hasColor (col 60)
  have clause70 : col 69 ≠ 0 → col 69 ≠ 1 → col 69 ≠ 2 → False := hasColor (col 69)
  have clause84 : col 83 ≠ 0 → col 83 ≠ 1 → col 83 ≠ 2 → False := hasColor (col 83)
  have clause88 : col 87 ≠ 0 → col 87 ≠ 1 → col 87 ≠ 2 → False := hasColor (col 87)
  have clause89 : col 88 ≠ 0 → col 88 ≠ 1 → col 88 ≠ 2 → False := hasColor (col 88)
  have clause90 : col 89 ≠ 0 → col 89 ≠ 1 → col 89 ≠ 2 → False := hasColor (col 89)
  have clause94 : col 15 = 0 → col 50 = 0 → False := fun h1 h2 => edge1 (h1.trans h2.symm)
  have clause97 : col 15 = 0 → col 60 = 0 → False := fun h1 h2 => edge2 (h1.trans h2.symm)
  have clause100 : col 15 = 0 → col 88 = 0 → False := fun h1 h2 => edge3 (h1.trans h2.symm)
  have clause104 : col 17 = 1 → col 26 = 1 → False := fun h1 h2 => edge4 (h1.trans h2.symm)
  have clause107 : col 17 = 1 → col 44 = 1 → False := fun h1 h2 => edge5 (h1.trans h2.symm)
  have clause110 : col 17 = 1 → col 87 = 1 → False := fun h1 h2 => edge6 (h1.trans h2.symm)
  have clause112 : col 26 = 0 → col 42 = 0 → False := fun h1 h2 => edge7 (h1.trans h2.symm)
  have clause114 : col 26 = 2 → col 42 = 2 → False := fun h1 h2 => edge7 (h1.trans h2.symm)
  have clause115 : col 26 = 0 → col 83 = 0 → False := fun h1 h2 => edge8 (h1.trans h2.symm)
  have clause117 : col 26 = 2 → col 83 = 2 → False := fun h1 h2 => edge8 (h1.trans h2.symm)
  have clause118 : col 26 = 0 → col 89 = 0 → False := fun h1 h2 => edge9 (h1.trans h2.symm)
  have clause120 : col 26 = 2 → col 89 = 2 → False := fun h1 h2 => edge9 (h1.trans h2.symm)
  have clause121 : col 35 = 0 → col 44 = 0 → False := fun h1 h2 => edge10 (h1.trans h2.symm)
  have clause126 : col 35 = 2 → col 60 = 2 → False := fun h1 h2 => edge11 (h1.trans h2.symm)
  have clause129 : col 35 = 2 → col 83 = 2 → False := fun h1 h2 => edge12 (h1.trans h2.symm)
  have clause131 : col 35 = 1 → col 89 = 1 → False := fun h1 h2 => edge13 (h1.trans h2.symm)
  have clause133 : col 42 = 0 → col 44 = 0 → False := fun h1 h2 => edge14 (h1.trans h2.symm)
  have clause137 : col 42 = 1 → col 60 = 1 → False := fun h1 h2 => edge15 (h1.trans h2.symm)
  have clause140 : col 42 = 1 → col 88 = 1 → False := fun h1 h2 => edge16 (h1.trans h2.symm)
  have clause141 : col 42 = 2 → col 88 = 2 → False := fun h1 h2 => edge16 (h1.trans h2.symm)
  have clause144 : col 44 = 2 → col 50 = 2 → False := fun h1 h2 => edge17 (h1.trans h2.symm)
  have clause146 : col 50 = 1 → col 69 = 1 → False := fun h1 h2 => edge18 (h1.trans h2.symm)
  have clause147 : col 50 = 2 → col 69 = 2 → False := fun h1 h2 => edge18 (h1.trans h2.symm)
  have clause149 : col 50 = 1 → col 89 = 1 → False := fun h1 h2 => edge19 (h1.trans h2.symm)
  have clause150 : col 50 = 2 → col 89 = 2 → False := fun h1 h2 => edge19 (h1.trans h2.symm)
  have clause152 : col 60 = 1 → col 69 = 1 → False := fun h1 h2 => edge20 (h1.trans h2.symm)
  have clause153 : col 60 = 2 → col 69 = 2 → False := fun h1 h2 => edge20 (h1.trans h2.symm)
  have clause154 : col 69 = 0 → col 83 = 0 → False := fun h1 h2 => edge21 (h1.trans h2.symm)
  have clause156 : col 69 = 2 → col 83 = 2 → False := fun h1 h2 => edge21 (h1.trans h2.symm)
  have clause157 : col 69 = 0 → col 87 = 0 → False := fun h1 h2 => edge22 (h1.trans h2.symm)
  have clause159 : col 69 = 2 → col 87 = 2 → False := fun h1 h2 => edge22 (h1.trans h2.symm)
  have clause161 : col 83 = 1 → col 88 = 1 → False := fun h1 h2 => edge23 (h1.trans h2.symm)
  have clause165 : col 87 = 2 → col 88 = 2 → False := fun h1 h2 => edge24 (h1.trans h2.symm)
  have clause166 : col 87 = 0 → col 89 = 0 → False := fun h1 h2 => edge25 (h1.trans h2.symm)
  have clause168 : col 87 = 2 → col 89 = 2 → False := fun h1 h2 => edge25 (h1.trans h2.symm)
  have clause169 : col 15 ≠ 0 → False := fun h => h (by simp [col, relabel])
  have clause170 : col 17 ≠ 1 → False := fun h => h (by simp [col, relabel, Ne.symm anchors])
  have clause172 : col 50 = 0 → False := by
    intro h0
    have v0 : col 15 = 0 := Classical.byContradiction (fun h => clause169 h)
    exact clause94 v0 h0
  have clause173 : col 60 = 0 → False := by
    intro h0
    have v0 : col 15 = 0 := Classical.byContradiction (fun h => clause169 h)
    exact clause97 v0 h0
  have clause174 : col 88 = 0 → False := by
    intro h0
    have v0 : col 15 = 0 := Classical.byContradiction (fun h => clause169 h)
    exact clause100 v0 h0
  have clause176 : col 26 = 1 → False := by
    intro h0
    have v0 : col 17 = 1 := Classical.byContradiction (fun h => clause170 h)
    exact clause104 v0 h0
  have clause177 : col 44 = 1 → False := by
    intro h0
    have v0 : col 17 = 1 := Classical.byContradiction (fun h => clause170 h)
    exact clause107 v0 h0
  have clause178 : col 87 = 1 → False := by
    intro h0
    have v0 : col 17 = 1 := Classical.byContradiction (fun h => clause170 h)
    exact clause110 v0 h0
  have clause179 : col 89 = 2 → False := by
    intro h0
    have v0 : col 26 ≠ 1 := fun h => clause176 h
    have v1 : col 50 ≠ 0 := fun h => clause172 h
    have v2 : col 87 ≠ 1 := fun h => clause178 h
    have v3 : col 60 ≠ 0 := fun h => clause173 h
    have v4 : col 88 ≠ 0 := fun h => clause174 h
    have v5 : col 26 ≠ 2 := fun h => clause120 h h0
    have v6 : col 50 ≠ 2 := fun h => clause150 h h0
    have v7 : col 87 ≠ 2 := fun h => clause168 h h0
    have v8 : col 26 = 0 := Classical.byContradiction (fun h => clause27 h v0 v5)
    have v9 : col 50 = 1 := Classical.byContradiction (fun h => clause51 v1 h v6)
    have v10 : col 87 = 0 := Classical.byContradiction (fun h => clause88 h v2 v7)
    have v11 : col 42 ≠ 0 := fun h => clause112 v8 h
    have v12 : col 83 ≠ 0 := fun h => clause115 v8 h
    have v13 : col 69 ≠ 1 := fun h => clause146 v9 h
    have v14 : col 69 ≠ 0 := fun h => clause157 h v10
    have v15 : col 69 = 2 := Classical.byContradiction (fun h => clause70 v14 v13 h)
    have v16 : col 60 ≠ 2 := fun h => clause153 h v15
    have v17 : col 83 ≠ 2 := fun h => clause156 v15 h
    have v18 : col 60 = 1 := Classical.byContradiction (fun h => clause61 v3 h v16)
    have v19 : col 83 = 1 := Classical.byContradiction (fun h => clause84 v12 h v17)
    have v20 : col 42 ≠ 1 := fun h => clause137 h v18
    have v21 : col 88 ≠ 1 := fun h => clause161 v19 h
    have v22 : col 42 = 2 := Classical.byContradiction (fun h => clause43 v11 v20 h)
    have v23 : col 88 = 2 := Classical.byContradiction (fun h => clause89 v4 v21 h)
    exact clause141 v22 v23
  have clause180 : col 89 = 0 → False := by
    intro h0
    have v0 : col 26 ≠ 1 := fun h => clause176 h
    have v1 : col 87 ≠ 1 := fun h => clause178 h
    have v2 : col 88 ≠ 0 := fun h => clause174 h
    have v3 : col 44 ≠ 1 := fun h => clause177 h
    have v4 : col 50 ≠ 0 := fun h => clause172 h
    have v5 : col 26 ≠ 0 := fun h => clause118 h h0
    have v6 : col 87 ≠ 0 := fun h => clause166 h h0
    have v7 : col 26 = 2 := Classical.byContradiction (fun h => clause27 v5 v0 h)
    have v8 : col 87 = 2 := Classical.byContradiction (fun h => clause88 v6 v1 h)
    have v9 : col 42 ≠ 2 := fun h => clause114 v7 h
    have v10 : col 83 ≠ 2 := fun h => clause117 v7 h
    have v11 : col 69 ≠ 2 := fun h => clause159 h v8
    have v12 : col 88 ≠ 2 := fun h => clause165 v8 h
    have v13 : col 88 = 1 := Classical.byContradiction (fun h => clause89 v2 h v12)
    have v14 : col 42 ≠ 1 := fun h => clause140 h v13
    have v15 : col 83 ≠ 1 := fun h => clause161 h v13
    have v16 : col 42 = 0 := Classical.byContradiction (fun h => clause43 h v14 v9)
    have v17 : col 83 = 0 := Classical.byContradiction (fun h => clause84 h v15 v10)
    have v18 : col 44 ≠ 0 := fun h => clause133 v16 h
    have v19 : col 69 ≠ 0 := fun h => clause154 h v17
    have v20 : col 44 = 2 := Classical.byContradiction (fun h => clause45 v18 v3 h)
    have v21 : col 69 = 1 := Classical.byContradiction (fun h => clause70 v19 h v11)
    have v22 : col 50 ≠ 2 := fun h => clause144 v20 h
    have v23 : col 50 ≠ 1 := fun h => clause146 h v21
    exact clause51 v4 v23 v22
  have clause181 : col 89 ≠ 1 → False := by
    intro h0
    have v0 : col 89 ≠ 0 := fun h => clause180 h
    have v1 : col 89 ≠ 2 := fun h => clause179 h
    exact clause90 v0 h0 v1
  have clause182 : col 35 = 1 → False := by
    intro h0
    have v0 : col 89 = 1 := Classical.byContradiction (fun h => clause181 h)
    exact clause131 h0 v0
  have clause183 : col 50 = 1 → False := by
    intro h0
    have v0 : col 89 = 1 := Classical.byContradiction (fun h => clause181 h)
    exact clause149 h0 v0
  have clause184 : col 50 ≠ 2 → False := by
    intro h0
    have v0 : col 50 ≠ 1 := fun h => clause183 h
    have v1 : col 50 ≠ 0 := fun h => clause172 h
    exact clause51 v1 v0 h0
  have clause186 : col 44 = 2 → False := by
    intro h0
    have v0 : col 50 = 2 := Classical.byContradiction (fun h => clause184 h)
    exact clause144 h0 v0
  have clause187 : col 69 = 2 → False := by
    intro h0
    have v0 : col 50 = 2 := Classical.byContradiction (fun h => clause184 h)
    exact clause147 v0 h0
  have clause188 : col 44 ≠ 0 → False := by
    intro h0
    have v0 : col 44 ≠ 2 := fun h => clause186 h
    have v1 : col 44 ≠ 1 := fun h => clause177 h
    exact clause45 h0 v1 v0
  have clause189 : col 35 = 0 → False := by
    intro h0
    have v0 : col 44 = 0 := Classical.byContradiction (fun h => clause188 h)
    exact clause121 h0 v0
  have clause190 : col 42 = 0 → False := by
    intro h0
    have v0 : col 44 = 0 := Classical.byContradiction (fun h => clause188 h)
    exact clause133 h0 v0
  have clause191 : col 35 ≠ 2 → False := by
    intro h0
    have v0 : col 35 ≠ 0 := fun h => clause189 h
    have v1 : col 35 ≠ 1 := fun h => clause182 h
    exact clause36 v0 v1 h0
  have clause192 : col 60 = 2 → False := by
    intro h0
    have v0 : col 35 = 2 := Classical.byContradiction (fun h => clause191 h)
    exact clause126 v0 h0
  have clause193 : col 83 = 2 → False := by
    intro h0
    have v0 : col 35 = 2 := Classical.byContradiction (fun h => clause191 h)
    exact clause129 v0 h0
  have clause194 : col 60 ≠ 1 → False := by
    intro h0
    have v0 : col 60 ≠ 2 := fun h => clause192 h
    have v1 : col 60 ≠ 0 := fun h => clause173 h
    exact clause61 v1 h0 v0
  have clause195 : col 42 = 1 → False := by
    intro h0
    have v0 : col 60 = 1 := Classical.byContradiction (fun h => clause194 h)
    exact clause137 h0 v0
  have clause196 : col 69 = 1 → False := by
    intro h0
    have v0 : col 60 = 1 := Classical.byContradiction (fun h => clause194 h)
    exact clause152 v0 h0
  have clause197 : col 42 ≠ 2 → False := by
    intro h0
    have v0 : col 42 ≠ 1 := fun h => clause195 h
    have v1 : col 42 ≠ 0 := fun h => clause190 h
    exact clause43 v1 v0 h0
  have clause198 : col 69 ≠ 0 → False := by
    intro h0
    have v0 : col 69 ≠ 1 := fun h => clause196 h
    have v1 : col 69 ≠ 2 := fun h => clause187 h
    exact clause70 h0 v0 v1
  have clause200 : col 88 = 2 → False := by
    intro h0
    have v0 : col 42 = 2 := Classical.byContradiction (fun h => clause197 h)
    exact clause141 v0 h0
  have clause201 : col 83 = 0 → False := by
    intro h0
    have v0 : col 69 = 0 := Classical.byContradiction (fun h => clause198 h)
    exact clause154 v0 h0
  have clause204 : col 88 ≠ 1 → False := by
    intro h0
    have v0 : col 88 ≠ 2 := fun h => clause200 h
    have v1 : col 88 ≠ 0 := fun h => clause174 h
    exact clause89 v1 h0 v0
  have clause205 : col 83 ≠ 1 → False := by
    intro h0
    have v0 : col 83 ≠ 0 := fun h => clause201 h
    have v1 : col 83 ≠ 2 := fun h => clause193 h
    exact clause84 v0 h0 v1
  have v0 : col 83 = 1 := Classical.byContradiction (fun h => clause205 h)
  have v1 : col 88 = 1 := Classical.byContradiction (fun h => clause204 h)
  exact clause161 v0 v1

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block111 (col : Nat → Fin 3)
    (e0_24 : col 0 ≠ col 24)
    (e0_33 : col 0 ≠ col 33)
    (e0_49 : col 0 ≠ col 49)
    (e0_86 : col 0 ≠ col 86)
    (e2_24 : col 2 ≠ col 24)
    (e2_37 : col 2 ≠ col 37)
    (e2_39 : col 2 ≠ col 39)
    (e2_54 : col 2 ≠ col 54)
    (e3_12 : col 3 ≠ col 12)
    (e3_24 : col 3 ≠ col 24)
    (e3_37 : col 3 ≠ col 37)
    (e3_86 : col 3 ≠ col 86)
    (e4_48 : col 4 ≠ col 48)
    (e4_62 : col 4 ≠ col 62)
    (e4_64 : col 4 ≠ col 64)
    (e7_33 : col 7 ≠ col 33)
    (e7_49 : col 7 ≠ col 49)
    (e7_64 : col 7 ≠ col 64)
    (e8_21 : col 8 ≠ col 21)
    (e8_40 : col 8 ≠ col 40)
    (e8_79 : col 8 ≠ col 79)
    (e8_94 : col 8 ≠ col 94)
    (e12_40 : col 12 ≠ col 40)
    (e12_57 : col 12 ≠ col 57)
    (e12_79 : col 12 ≠ col 79)
    (e13_18 : col 13 ≠ col 18)
    (e13_36 : col 13 ≠ col 36)
    (e13_66 : col 13 ≠ col 66)
    (e13_96 : col 13 ≠ col 96)
    (e14_70 : col 14 ≠ col 70)
    (e14_72 : col 14 ≠ col 72)
    (e14_94 : col 14 ≠ col 94)
    (e14_97 : col 14 ≠ col 97)
    (e18_64 : col 18 ≠ col 64)
    (e18_97 : col 18 ≠ col 97)
    (e20_21 : col 20 ≠ col 21)
    (e20_48 : col 20 ≠ col 48)
    (e20_54 : col 20 ≠ col 54)
    (e20_62 : col 20 ≠ col 62)
    (e21_41 : col 21 ≠ col 41)
    (e21_45 : col 21 ≠ col 45)
    (e22_33 : col 22 ≠ col 33)
    (e22_62 : col 22 ≠ col 62)
    (e22_64 : col 22 ≠ col 64)
    (e24_38 : col 24 ≠ col 38)
    (e30_39 : col 30 ≠ col 39)
    (e30_40 : col 30 ≠ col 40)
    (e30_57 : col 30 ≠ col 57)
    (e30_93 : col 30 ≠ col 93)
    (e32_48 : col 32 ≠ col 48)
    (e32_64 : col 32 ≠ col 64)
    (e32_70 : col 32 ≠ col 70)
    (e33_38 : col 33 ≠ col 38)
    (e36_49 : col 36 ≠ col 49)
    (e36_64 : col 36 ≠ col 64)
    (e37_78 : col 37 ≠ col 78)
    (e37_79 : col 37 ≠ col 79)
    (e38_54 : col 38 ≠ col 54)
    (e38_62 : col 38 ≠ col 62)
    (e39_41 : col 39 ≠ col 41)
    (e39_78 : col 39 ≠ col 78)
    (e40_41 : col 40 ≠ col 41)
    (e41_54 : col 41 ≠ col 54)
    (e44_64 : col 44 ≠ col 64)
    (e44_70 : col 44 ≠ col 70)
    (e44_97 : col 44 ≠ col 97)
    (e45_48 : col 45 ≠ col 48)
    (e45_70 : col 45 ≠ col 70)
    (e45_94 : col 45 ≠ col 94)
    (e49_96 : col 49 ≠ col 96)
    (e56_72 : col 56 ≠ col 72)
    (e56_78 : col 56 ≠ col 78)
    (e56_79 : col 56 ≠ col 79)
    (e56_94 : col 56 ≠ col 94)
    (e57_67 : col 57 ≠ col 67)
    (e57_86 : col 57 ≠ col 86)
    (e66_67 : col 66 ≠ col 67)
    (e66_72 : col 66 ≠ col 72)
    (e66_97 : col 66 ≠ col 97)
    (e67_93 : col 67 ≠ col 93)
    (e67_96 : col 67 ≠ col 96)
    (e72_93 : col 72 ≠ col 93)
    (e78_93 : col 78 ≠ col 93)
    (e86_96 : col 86 ≠ col 96)
    : False := by
  have s1_0 : (-step (col 12) (col 79)) + step (col 12) (col 40) = (-step (col 8) (col 79)) + step (col 8) (col 40) := by
    simpa only [reverseStep _ _ e12_79, reverseStep _ _ e8_79] using squareStep _ _ _ _ e12_79.symm e12_40 e8_79.symm e8_40
  have s1_2 : (-step (col 30) (col 40)) + step (col 30) (col 39) = step (col 40) (col 41) + (-step (col 39) (col 41)) := by
    simpa only [reverseStep _ _ e30_40, reverseStep _ _ e39_41] using squareStep _ _ _ _ e30_40.symm e30_39 e40_41 e39_41.symm
  have s1_4 : step (col 39) (col 78) + (-step (col 37) (col 78)) = (-step (col 2) (col 39)) + step (col 2) (col 37) := by
    simpa only [reverseStep _ _ e37_78, reverseStep _ _ e2_39] using squareStep _ _ _ _ e39_78 e37_78.symm e2_39.symm e2_37
  have s1_6 : step (col 37) (col 79) + (-step (col 12) (col 79)) = (-step (col 3) (col 37)) + step (col 3) (col 12) := by
    simpa only [reverseStep _ _ e12_79, reverseStep _ _ e3_37] using squareStep _ _ _ _ e37_79 e12_79.symm e3_37.symm e3_12
  have s1_8 : step (col 12) (col 40) + (-step (col 30) (col 40)) = step (col 12) (col 57) + (-step (col 30) (col 57)) := by
    simpa only [reverseStep _ _ e30_40, reverseStep _ _ e30_57] using squareStep _ _ _ _ e12_40 e30_40.symm e12_57 e30_57.symm
  have s1_10 : step (col 30) (col 39) + step (col 39) (col 78) = step (col 30) (col 93) + (-step (col 78) (col 93)) := by
    simpa only [reverseStep _ _ e78_93] using squareStep _ _ _ _ e30_39 e39_78 e30_93 e78_93.symm
  have s1_12 : (-step (col 37) (col 78)) + step (col 37) (col 79) = (-step (col 56) (col 78)) + step (col 56) (col 79) := by
    simpa only [reverseStep _ _ e37_78, reverseStep _ _ e56_78] using squareStep _ _ _ _ e37_78.symm e37_79 e56_78.symm e56_79
  have s2_1 : step (col 8) (col 40) + step (col 40) (col 41) = step (col 8) (col 21) + step (col 21) (col 41) := by
    exact squareStep _ _ _ _ e8_40 e40_41 e8_21 e21_41
  have s2_3 : (-step (col 39) (col 41)) + (-step (col 2) (col 39)) = step (col 41) (col 54) + (-step (col 2) (col 54)) := by
    simpa only [reverseStep _ _ e39_41, reverseStep _ _ e2_39, reverseStep _ _ e2_54] using squareStep _ _ _ _ e39_41.symm e2_39.symm e41_54 e2_54.symm
  have s2_5 : step (col 2) (col 37) + (-step (col 3) (col 37)) = step (col 2) (col 24) + (-step (col 3) (col 24)) := by
    simpa only [reverseStep _ _ e3_37, reverseStep _ _ e3_24] using squareStep _ _ _ _ e2_37 e3_37.symm e2_24 e3_24.symm
  have s2_7 : step (col 3) (col 12) + step (col 12) (col 57) = step (col 3) (col 86) + (-step (col 57) (col 86)) := by
    simpa only [reverseStep _ _ e57_86] using squareStep _ _ _ _ e3_12 e12_57 e3_86 e57_86.symm
  have s2_9 : (-step (col 30) (col 57)) + step (col 30) (col 93) = step (col 57) (col 67) + step (col 67) (col 93) := by
    simpa only [reverseStep _ _ e30_57] using squareStep _ _ _ _ e30_57.symm e30_93 e57_67 e67_93
  have s2_11 : (-step (col 78) (col 93)) + (-step (col 56) (col 78)) = (-step (col 72) (col 93)) + (-step (col 56) (col 72)) := by
    simpa only [reverseStep _ _ e78_93, reverseStep _ _ e56_78, reverseStep _ _ e72_93, reverseStep _ _ e56_72] using squareStep _ _ _ _ e78_93.symm e56_78.symm e72_93.symm e56_72.symm
  have s2_13 : step (col 56) (col 79) + (-step (col 8) (col 79)) = step (col 56) (col 94) + (-step (col 8) (col 94)) := by
    simpa only [reverseStep _ _ e8_79, reverseStep _ _ e8_94] using squareStep _ _ _ _ e56_79 e8_79.symm e56_94 e8_94.symm
  have s3_0 : (-step (col 8) (col 94)) + step (col 8) (col 21) = (-step (col 45) (col 94)) + (-step (col 21) (col 45)) := by
    simpa only [reverseStep _ _ e8_94, reverseStep _ _ e45_94, reverseStep _ _ e21_45] using squareStep _ _ _ _ e8_94.symm e8_21 e45_94.symm e21_45.symm
  have s3_2 : step (col 21) (col 41) + step (col 41) (col 54) = (-step (col 20) (col 21)) + step (col 20) (col 54) := by
    simpa only [reverseStep _ _ e20_21] using squareStep _ _ _ _ e21_41 e41_54 e20_21.symm e20_54
  have s3_4 : (-step (col 2) (col 54)) + step (col 2) (col 24) = (-step (col 38) (col 54)) + (-step (col 24) (col 38)) := by
    simpa only [reverseStep _ _ e2_54, reverseStep _ _ e38_54, reverseStep _ _ e24_38] using squareStep _ _ _ _ e2_54.symm e2_24 e38_54.symm e24_38.symm
  have s3_6 : (-step (col 3) (col 24)) + step (col 3) (col 86) = (-step (col 0) (col 24)) + step (col 0) (col 86) := by
    simpa only [reverseStep _ _ e3_24, reverseStep _ _ e0_24] using squareStep _ _ _ _ e3_24.symm e3_86 e0_24.symm e0_86
  have s3_8 : (-step (col 57) (col 86)) + step (col 57) (col 67) = step (col 86) (col 96) + (-step (col 67) (col 96)) := by
    simpa only [reverseStep _ _ e57_86, reverseStep _ _ e67_96] using squareStep _ _ _ _ e57_86.symm e57_67 e86_96 e67_96.symm
  have s3_10 : step (col 67) (col 93) + (-step (col 72) (col 93)) = (-step (col 66) (col 67)) + step (col 66) (col 72) := by
    simpa only [reverseStep _ _ e72_93, reverseStep _ _ e66_67] using squareStep _ _ _ _ e67_93 e72_93.symm e66_67.symm e66_72
  have s3_12 : (-step (col 56) (col 72)) + step (col 56) (col 94) = (-step (col 14) (col 72)) + step (col 14) (col 94) := by
    simpa only [reverseStep _ _ e56_72, reverseStep _ _ e14_72] using squareStep _ _ _ _ e56_72.symm e56_94 e14_72.symm e14_94
  have s4_1 : (-step (col 21) (col 45)) + (-step (col 20) (col 21)) = step (col 45) (col 48) + (-step (col 20) (col 48)) := by
    simpa only [reverseStep _ _ e21_45, reverseStep _ _ e20_21, reverseStep _ _ e20_48] using squareStep _ _ _ _ e21_45.symm e20_21.symm e45_48 e20_48.symm
  have s4_3 : step (col 20) (col 54) + (-step (col 38) (col 54)) = step (col 20) (col 62) + (-step (col 38) (col 62)) := by
    simpa only [reverseStep _ _ e38_54, reverseStep _ _ e38_62] using squareStep _ _ _ _ e20_54 e38_54.symm e20_62 e38_62.symm
  have s4_5 : (-step (col 24) (col 38)) + (-step (col 0) (col 24)) = (-step (col 33) (col 38)) + (-step (col 0) (col 33)) := by
    simpa only [reverseStep _ _ e24_38, reverseStep _ _ e0_24, reverseStep _ _ e33_38, reverseStep _ _ e0_33] using squareStep _ _ _ _ e24_38.symm e0_24.symm e33_38.symm e0_33.symm
  have s4_7 : step (col 0) (col 86) + step (col 86) (col 96) = step (col 0) (col 49) + step (col 49) (col 96) := by
    exact squareStep _ _ _ _ e0_86 e86_96 e0_49 e49_96
  have s4_9 : (-step (col 67) (col 96)) + (-step (col 66) (col 67)) = (-step (col 13) (col 96)) + step (col 13) (col 66) := by
    simpa only [reverseStep _ _ e67_96, reverseStep _ _ e66_67, reverseStep _ _ e13_96] using squareStep _ _ _ _ e67_96.symm e66_67.symm e13_96.symm e13_66
  have s4_11 : step (col 66) (col 72) + (-step (col 14) (col 72)) = step (col 66) (col 97) + (-step (col 14) (col 97)) := by
    simpa only [reverseStep _ _ e14_72, reverseStep _ _ e14_97] using squareStep _ _ _ _ e66_72 e14_72.symm e66_97 e14_97.symm
  have s4_13 : step (col 14) (col 94) + (-step (col 45) (col 94)) = step (col 14) (col 70) + (-step (col 45) (col 70)) := by
    simpa only [reverseStep _ _ e45_94, reverseStep _ _ e45_70] using squareStep _ _ _ _ e14_94 e45_94.symm e14_70 e45_70.symm
  have s5_0 : (-step (col 45) (col 70)) + step (col 45) (col 48) = (-step (col 32) (col 70)) + step (col 32) (col 48) := by
    simpa only [reverseStep _ _ e45_70, reverseStep _ _ e32_70] using squareStep _ _ _ _ e45_70.symm e45_48 e32_70.symm e32_48
  have s5_2 : (-step (col 20) (col 48)) + step (col 20) (col 62) = (-step (col 4) (col 48)) + step (col 4) (col 62) := by
    simpa only [reverseStep _ _ e20_48, reverseStep _ _ e4_48] using squareStep _ _ _ _ e20_48.symm e20_62 e4_48.symm e4_62
  have s5_4 : (-step (col 38) (col 62)) + (-step (col 33) (col 38)) = (-step (col 22) (col 62)) + step (col 22) (col 33) := by
    simpa only [reverseStep _ _ e38_62, reverseStep _ _ e33_38, reverseStep _ _ e22_62] using squareStep _ _ _ _ e38_62.symm e33_38.symm e22_62.symm e22_33
  have s5_6 : (-step (col 0) (col 33)) + step (col 0) (col 49) = (-step (col 7) (col 33)) + step (col 7) (col 49) := by
    simpa only [reverseStep _ _ e0_33, reverseStep _ _ e7_33] using squareStep _ _ _ _ e0_33.symm e0_49 e7_33.symm e7_49
  have s5_8 : step (col 49) (col 96) + (-step (col 13) (col 96)) = (-step (col 36) (col 49)) + (-step (col 13) (col 36)) := by
    simpa only [reverseStep _ _ e13_96, reverseStep _ _ e36_49, reverseStep _ _ e13_36] using squareStep _ _ _ _ e49_96 e13_96.symm e36_49.symm e13_36.symm
  have s5_10 : step (col 13) (col 66) + step (col 66) (col 97) = step (col 13) (col 18) + step (col 18) (col 97) := by
    exact squareStep _ _ _ _ e13_66 e66_97 e13_18 e18_97
  have s5_12 : (-step (col 14) (col 97)) + step (col 14) (col 70) = (-step (col 44) (col 97)) + step (col 44) (col 70) := by
    simpa only [reverseStep _ _ e14_97, reverseStep _ _ e44_97] using squareStep _ _ _ _ e14_97.symm e14_70 e44_97.symm e44_70
  have s6_1 : step (col 32) (col 48) + (-step (col 4) (col 48)) = step (col 32) (col 64) + (-step (col 4) (col 64)) := by
    simpa only [reverseStep _ _ e4_48, reverseStep _ _ e4_64] using squareStep _ _ _ _ e32_48 e4_48.symm e32_64 e4_64.symm
  have s6_3 : step (col 4) (col 62) + (-step (col 22) (col 62)) = step (col 4) (col 64) + (-step (col 22) (col 64)) := by
    simpa only [reverseStep _ _ e22_62, reverseStep _ _ e22_64] using squareStep _ _ _ _ e4_62 e22_62.symm e4_64 e22_64.symm
  have s6_5 : step (col 22) (col 33) + (-step (col 7) (col 33)) = step (col 22) (col 64) + (-step (col 7) (col 64)) := by
    simpa only [reverseStep _ _ e7_33, reverseStep _ _ e7_64] using squareStep _ _ _ _ e22_33 e7_33.symm e22_64 e7_64.symm
  have s6_7 : step (col 7) (col 49) + (-step (col 36) (col 49)) = step (col 7) (col 64) + (-step (col 36) (col 64)) := by
    simpa only [reverseStep _ _ e36_49, reverseStep _ _ e36_64] using squareStep _ _ _ _ e7_49 e36_49.symm e7_64 e36_64.symm
  have s6_9 : (-step (col 13) (col 36)) + step (col 13) (col 18) = step (col 36) (col 64) + (-step (col 18) (col 64)) := by
    simpa only [reverseStep _ _ e13_36, reverseStep _ _ e18_64] using squareStep _ _ _ _ e13_36.symm e13_18 e36_64 e18_64.symm
  have s6_11 : step (col 18) (col 97) + (-step (col 44) (col 97)) = step (col 18) (col 64) + (-step (col 44) (col 64)) := by
    simpa only [reverseStep _ _ e44_97, reverseStep _ _ e44_64] using squareStep _ _ _ _ e18_97 e44_97.symm e18_64 e44_64.symm
  have s6_13 : step (col 44) (col 70) + (-step (col 32) (col 70)) = step (col 44) (col 64) + (-step (col 32) (col 64)) := by
    simpa only [reverseStep _ _ e32_70, reverseStep _ _ e32_64] using squareStep _ _ _ _ e44_70 e32_70.symm e44_64 e32_64.symm
  have cancel : 2 * (step (col 12) (col 40) + (-step (col 30) (col 40)) + step (col 30) (col 39) + step (col 39) (col 78) + (-step (col 37) (col 78)) + step (col 37) (col 79) + (-step (col 12) (col 79))) = 0 := by
    linear_combination s1_0 + s1_2 + s1_4 + s1_6 + s1_8 + s1_10 + s1_12 + s2_1 + s2_3 + s2_5 + s2_7 + s2_9 + s2_11 + s2_13 + s3_0 + s3_2 + s3_4 + s3_6 + s3_8 + s3_10 + s3_12 + s4_1 + s4_3 + s4_5 + s4_7 + s4_9 + s4_11 + s4_13 + s5_0 + s5_2 + s5_4 + s5_6 + s5_8 + s5_10 + s5_12 + s6_1 + s6_3 + s6_5 + s6_7 + s6_9 + s6_11 + s6_13
  have odd0 := oddStep (col 12) (col 40)
  have odd1 := oddStep (col 30) (col 40)
  have odd2 := oddStep (col 30) (col 39)
  have odd3 := oddStep (col 39) (col 78)
  have odd4 := oddStep (col 37) (col 78)
  have odd5 := oddStep (col 37) (col 79)
  have odd6 := oddStep (col 12) (col 79)
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block11 (col : Nat → Fin 3)
    (e0_24 : col 0 ≠ col 24)
    (e0_33 : col 0 ≠ col 33)
    (e0_49 : col 0 ≠ col 49)
    (e0_86 : col 0 ≠ col 86)
    (e2_24 : col 2 ≠ col 24)
    (e2_37 : col 2 ≠ col 37)
    (e2_39 : col 2 ≠ col 39)
    (e2_54 : col 2 ≠ col 54)
    (e3_12 : col 3 ≠ col 12)
    (e3_24 : col 3 ≠ col 24)
    (e3_37 : col 3 ≠ col 37)
    (e3_86 : col 3 ≠ col 86)
    (e4_48 : col 4 ≠ col 48)
    (e4_62 : col 4 ≠ col 62)
    (e4_64 : col 4 ≠ col 64)
    (e7_33 : col 7 ≠ col 33)
    (e7_49 : col 7 ≠ col 49)
    (e7_64 : col 7 ≠ col 64)
    (e8_21 : col 8 ≠ col 21)
    (e8_40 : col 8 ≠ col 40)
    (e8_79 : col 8 ≠ col 79)
    (e8_94 : col 8 ≠ col 94)
    (e12_40 : col 12 ≠ col 40)
    (e12_57 : col 12 ≠ col 57)
    (e12_79 : col 12 ≠ col 79)
    (e13_18 : col 13 ≠ col 18)
    (e13_36 : col 13 ≠ col 36)
    (e13_66 : col 13 ≠ col 66)
    (e13_96 : col 13 ≠ col 96)
    (e14_70 : col 14 ≠ col 70)
    (e14_72 : col 14 ≠ col 72)
    (e14_94 : col 14 ≠ col 94)
    (e14_97 : col 14 ≠ col 97)
    (e15_17 : col 15 ≠ col 17)
    (e15_50 : col 15 ≠ col 50)
    (e15_60 : col 15 ≠ col 60)
    (e15_88 : col 15 ≠ col 88)
    (e17_26 : col 17 ≠ col 26)
    (e17_44 : col 17 ≠ col 44)
    (e17_87 : col 17 ≠ col 87)
    (e18_64 : col 18 ≠ col 64)
    (e18_97 : col 18 ≠ col 97)
    (e20_21 : col 20 ≠ col 21)
    (e20_48 : col 20 ≠ col 48)
    (e20_54 : col 20 ≠ col 54)
    (e20_62 : col 20 ≠ col 62)
    (e21_41 : col 21 ≠ col 41)
    (e21_45 : col 21 ≠ col 45)
    (e22_33 : col 22 ≠ col 33)
    (e22_62 : col 22 ≠ col 62)
    (e22_64 : col 22 ≠ col 64)
    (e24_38 : col 24 ≠ col 38)
    (e26_42 : col 26 ≠ col 42)
    (e26_83 : col 26 ≠ col 83)
    (e26_89 : col 26 ≠ col 89)
    (e30_39 : col 30 ≠ col 39)
    (e30_40 : col 30 ≠ col 40)
    (e30_57 : col 30 ≠ col 57)
    (e30_93 : col 30 ≠ col 93)
    (e32_48 : col 32 ≠ col 48)
    (e32_64 : col 32 ≠ col 64)
    (e32_70 : col 32 ≠ col 70)
    (e33_38 : col 33 ≠ col 38)
    (e35_44 : col 35 ≠ col 44)
    (e35_60 : col 35 ≠ col 60)
    (e35_83 : col 35 ≠ col 83)
    (e35_89 : col 35 ≠ col 89)
    (e36_49 : col 36 ≠ col 49)
    (e36_64 : col 36 ≠ col 64)
    (e37_78 : col 37 ≠ col 78)
    (e37_79 : col 37 ≠ col 79)
    (e38_54 : col 38 ≠ col 54)
    (e38_62 : col 38 ≠ col 62)
    (e39_41 : col 39 ≠ col 41)
    (e39_78 : col 39 ≠ col 78)
    (e40_41 : col 40 ≠ col 41)
    (e41_54 : col 41 ≠ col 54)
    (e42_60 : col 42 ≠ col 60)
    (e42_64 : col 42 ≠ col 64)
    (e42_88 : col 42 ≠ col 88)
    (e44_50 : col 44 ≠ col 50)
    (e44_70 : col 44 ≠ col 70)
    (e44_97 : col 44 ≠ col 97)
    (e45_48 : col 45 ≠ col 48)
    (e45_70 : col 45 ≠ col 70)
    (e45_94 : col 45 ≠ col 94)
    (e49_96 : col 49 ≠ col 96)
    (e50_69 : col 50 ≠ col 69)
    (e50_89 : col 50 ≠ col 89)
    (e56_72 : col 56 ≠ col 72)
    (e56_78 : col 56 ≠ col 78)
    (e56_79 : col 56 ≠ col 79)
    (e56_94 : col 56 ≠ col 94)
    (e57_67 : col 57 ≠ col 67)
    (e57_86 : col 57 ≠ col 86)
    (e60_69 : col 60 ≠ col 69)
    (e66_67 : col 66 ≠ col 67)
    (e66_72 : col 66 ≠ col 72)
    (e66_97 : col 66 ≠ col 97)
    (e67_93 : col 67 ≠ col 93)
    (e67_96 : col 67 ≠ col 96)
    (e69_83 : col 69 ≠ col 83)
    (e69_87 : col 69 ≠ col 87)
    (e72_93 : col 72 ≠ col 93)
    (e78_93 : col 78 ≠ col 93)
    (e83_88 : col 83 ≠ col 88)
    (e86_96 : col 86 ≠ col 96)
    (e87_88 : col 87 ≠ col 88)
    (e87_89 : col 87 ≠ col 89)
    : False := by
  have eq42 : col 42 = col 44 := by
    by_contra e42_44
    exact block110 col e15_17 e15_50 e15_60 e15_88 e17_26 e17_44 e17_87 e26_42 e26_83 e26_89 e35_44 e35_60 e35_83 e35_89 e42_44 e42_60 e42_88 e44_50 e50_69 e50_89 e60_69 e69_83 e69_87 e83_88 e87_88 e87_89
  have eq64 : col 44 = col 64 := by
    by_contra e44_64
    exact block111 col e0_24 e0_33 e0_49 e0_86 e2_24 e2_37 e2_39 e2_54 e3_12 e3_24 e3_37 e3_86 e4_48 e4_62 e4_64 e7_33 e7_49 e7_64 e8_21 e8_40 e8_79 e8_94 e12_40 e12_57 e12_79 e13_18 e13_36 e13_66 e13_96 e14_70 e14_72 e14_94 e14_97 e18_64 e18_97 e20_21 e20_48 e20_54 e20_62 e21_41 e21_45 e22_33 e22_62 e22_64 e24_38 e30_39 e30_40 e30_57 e30_93 e32_48 e32_64 e32_70 e33_38 e36_49 e36_64 e37_78 e37_79 e38_54 e38_62 e39_41 e39_78 e40_41 e41_54 e44_64 e44_70 e44_97 e45_48 e45_70 e45_94 e49_96 e56_72 e56_78 e56_79 e56_94 e57_67 e57_86 e66_67 e66_72 e66_97 e67_93 e67_96 e72_93 e78_93 e86_96
  exact e42_64 (eq42.trans eq64)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block1 (col : Nat → Fin 3)
    (e0_24 : col 0 ≠ col 24)
    (e0_33 : col 0 ≠ col 33)
    (e0_49 : col 0 ≠ col 49)
    (e0_86 : col 0 ≠ col 86)
    (e1_23 : col 1 ≠ col 23)
    (e1_52 : col 1 ≠ col 52)
    (e1_82 : col 1 ≠ col 82)
    (e1_98 : col 1 ≠ col 98)
    (e2_24 : col 2 ≠ col 24)
    (e2_37 : col 2 ≠ col 37)
    (e2_39 : col 2 ≠ col 39)
    (e2_54 : col 2 ≠ col 54)
    (e3_12 : col 3 ≠ col 12)
    (e3_24 : col 3 ≠ col 24)
    (e3_37 : col 3 ≠ col 37)
    (e3_86 : col 3 ≠ col 86)
    (e4_48 : col 4 ≠ col 48)
    (e4_62 : col 4 ≠ col 62)
    (e4_64 : col 4 ≠ col 64)
    (e5_51 : col 5 ≠ col 51)
    (e5_77 : col 5 ≠ col 77)
    (e5_90 : col 5 ≠ col 90)
    (e5_95 : col 5 ≠ col 95)
    (e6_10 : col 6 ≠ col 10)
    (e6_90 : col 6 ≠ col 90)
    (e6_91 : col 6 ≠ col 91)
    (e6_95 : col 6 ≠ col 95)
    (e7_33 : col 7 ≠ col 33)
    (e7_49 : col 7 ≠ col 49)
    (e7_64 : col 7 ≠ col 64)
    (e8_21 : col 8 ≠ col 21)
    (e8_40 : col 8 ≠ col 40)
    (e8_79 : col 8 ≠ col 79)
    (e8_94 : col 8 ≠ col 94)
    (e9_10 : col 9 ≠ col 10)
    (e9_25 : col 9 ≠ col 25)
    (e9_59 : col 9 ≠ col 59)
    (e9_91 : col 9 ≠ col 91)
    (e10_53 : col 10 ≠ col 53)
    (e11_17 : col 11 ≠ col 17)
    (e11_43 : col 11 ≠ col 43)
    (e11_68 : col 11 ≠ col 68)
    (e11_74 : col 11 ≠ col 74)
    (e12_40 : col 12 ≠ col 40)
    (e12_57 : col 12 ≠ col 57)
    (e12_79 : col 12 ≠ col 79)
    (e13_18 : col 13 ≠ col 18)
    (e13_36 : col 13 ≠ col 36)
    (e13_66 : col 13 ≠ col 66)
    (e13_96 : col 13 ≠ col 96)
    (e14_70 : col 14 ≠ col 70)
    (e14_72 : col 14 ≠ col 72)
    (e14_94 : col 14 ≠ col 94)
    (e14_97 : col 14 ≠ col 97)
    (e15_31 : col 15 ≠ col 31)
    (e15_50 : col 15 ≠ col 50)
    (e15_60 : col 15 ≠ col 60)
    (e15_63 : col 15 ≠ col 63)
    (e15_71 : col 15 ≠ col 71)
    (e15_88 : col 15 ≠ col 88)
    (e16_31 : col 16 ≠ col 31)
    (e16_73 : col 16 ≠ col 73)
    (e16_75 : col 16 ≠ col 75)
    (e16_84 : col 16 ≠ col 84)
    (e17_26 : col 17 ≠ col 26)
    (e17_44 : col 17 ≠ col 44)
    (e17_87 : col 17 ≠ col 87)
    (e18_64 : col 18 ≠ col 64)
    (e18_97 : col 18 ≠ col 97)
    (e19_27 : col 19 ≠ col 27)
    (e19_28 : col 19 ≠ col 28)
    (e19_63 : col 19 ≠ col 63)
    (e19_71 : col 19 ≠ col 71)
    (e20_21 : col 20 ≠ col 21)
    (e20_48 : col 20 ≠ col 48)
    (e20_54 : col 20 ≠ col 54)
    (e20_62 : col 20 ≠ col 62)
    (e21_41 : col 21 ≠ col 41)
    (e21_45 : col 21 ≠ col 45)
    (e22_33 : col 22 ≠ col 33)
    (e22_62 : col 22 ≠ col 62)
    (e22_64 : col 22 ≠ col 64)
    (e23_73 : col 23 ≠ col 73)
    (e23_80 : col 23 ≠ col 80)
    (e23_84 : col 23 ≠ col 84)
    (e24_38 : col 24 ≠ col 38)
    (e25_53 : col 25 ≠ col 53)
    (e25_75 : col 25 ≠ col 75)
    (e26_42 : col 26 ≠ col 42)
    (e26_83 : col 26 ≠ col 83)
    (e26_89 : col 26 ≠ col 89)
    (e27_58 : col 27 ≠ col 58)
    (e27_65 : col 27 ≠ col 65)
    (e27_85 : col 27 ≠ col 85)
    (e28_65 : col 28 ≠ col 65)
    (e28_90 : col 28 ≠ col 90)
    (e28_91 : col 28 ≠ col 91)
    (e29_53 : col 29 ≠ col 53)
    (e29_80 : col 29 ≠ col 80)
    (e29_85 : col 29 ≠ col 85)
    (e30_39 : col 30 ≠ col 39)
    (e30_40 : col 30 ≠ col 40)
    (e30_57 : col 30 ≠ col 57)
    (e30_93 : col 30 ≠ col 93)
    (e31_43 : col 31 ≠ col 43)
    (e31_59 : col 31 ≠ col 59)
    (e32_48 : col 32 ≠ col 48)
    (e32_64 : col 32 ≠ col 64)
    (e32_70 : col 32 ≠ col 70)
    (e33_38 : col 33 ≠ col 38)
    (e34_47 : col 34 ≠ col 47)
    (e34_51 : col 34 ≠ col 51)
    (e34_77 : col 34 ≠ col 77)
    (e34_81 : col 34 ≠ col 81)
    (e35_44 : col 35 ≠ col 44)
    (e35_60 : col 35 ≠ col 60)
    (e35_83 : col 35 ≠ col 83)
    (e35_89 : col 35 ≠ col 89)
    (e36_49 : col 36 ≠ col 49)
    (e36_64 : col 36 ≠ col 64)
    (e37_78 : col 37 ≠ col 78)
    (e37_79 : col 37 ≠ col 79)
    (e38_54 : col 38 ≠ col 54)
    (e38_62 : col 38 ≠ col 62)
    (e39_41 : col 39 ≠ col 41)
    (e39_78 : col 39 ≠ col 78)
    (e40_41 : col 40 ≠ col 41)
    (e41_54 : col 41 ≠ col 54)
    (e42_60 : col 42 ≠ col 60)
    (e42_64 : col 42 ≠ col 64)
    (e42_88 : col 42 ≠ col 88)
    (e43_47 : col 43 ≠ col 47)
    (e43_73 : col 43 ≠ col 73)
    (e44_50 : col 44 ≠ col 50)
    (e44_70 : col 44 ≠ col 70)
    (e44_97 : col 44 ≠ col 97)
    (e45_48 : col 45 ≠ col 48)
    (e45_70 : col 45 ≠ col 70)
    (e45_94 : col 45 ≠ col 94)
    (e46_53 : col 46 ≠ col 53)
    (e46_75 : col 46 ≠ col 75)
    (e46_84 : col 46 ≠ col 84)
    (e47_52 : col 47 ≠ col 52)
    (e47_74 : col 47 ≠ col 74)
    (e49_96 : col 49 ≠ col 96)
    (e50_69 : col 50 ≠ col 69)
    (e50_89 : col 50 ≠ col 89)
    (e51_52 : col 51 ≠ col 52)
    (e51_98 : col 51 ≠ col 98)
    (e52_73 : col 52 ≠ col 73)
    (e53_55 : col 53 ≠ col 55)
    (e53_61 : col 53 ≠ col 61)
    (e53_76 : col 53 ≠ col 76)
    (e53_77 : col 53 ≠ col 77)
    (e53_81 : col 53 ≠ col 81)
    (e53_92 : col 53 ≠ col 92)
    (e53_95 : col 53 ≠ col 95)
    (e55_58 : col 55 ≠ col 58)
    (e55_85 : col 55 ≠ col 85)
    (e56_72 : col 56 ≠ col 72)
    (e56_78 : col 56 ≠ col 78)
    (e56_79 : col 56 ≠ col 79)
    (e56_94 : col 56 ≠ col 94)
    (e57_67 : col 57 ≠ col 67)
    (e57_86 : col 57 ≠ col 86)
    (e58_63 : col 58 ≠ col 63)
    (e58_76 : col 58 ≠ col 76)
    (e59_71 : col 59 ≠ col 71)
    (e59_75 : col 59 ≠ col 75)
    (e60_69 : col 60 ≠ col 69)
    (e61_68 : col 61 ≠ col 68)
    (e61_74 : col 61 ≠ col 74)
    (e63_68 : col 63 ≠ col 68)
    (e65_82 : col 65 ≠ col 82)
    (e65_98 : col 65 ≠ col 98)
    (e66_67 : col 66 ≠ col 67)
    (e66_72 : col 66 ≠ col 72)
    (e66_97 : col 66 ≠ col 97)
    (e67_93 : col 67 ≠ col 93)
    (e67_96 : col 67 ≠ col 96)
    (e68_76 : col 68 ≠ col 76)
    (e69_83 : col 69 ≠ col 83)
    (e69_87 : col 69 ≠ col 87)
    (e71_91 : col 71 ≠ col 91)
    (e72_93 : col 72 ≠ col 93)
    (e74_81 : col 74 ≠ col 81)
    (e78_93 : col 78 ≠ col 93)
    (e80_82 : col 80 ≠ col 82)
    (e80_92 : col 80 ≠ col 92)
    (e82_85 : col 82 ≠ col 85)
    (e83_88 : col 83 ≠ col 88)
    (e84_92 : col 84 ≠ col 92)
    (e86_96 : col 86 ≠ col 96)
    (e87_88 : col 87 ≠ col 88)
    (e87_89 : col 87 ≠ col 89)
    (e90_98 : col 90 ≠ col 98)
    : False := by
  have eq11 : col 11 = col 15 := by
    by_contra e11_15
    exact block10 col e1_23 e1_52 e1_82 e1_98 e5_51 e5_77 e5_90 e5_95 e6_10 e6_90 e6_91 e6_95 e9_10 e9_25 e9_59 e9_91 e10_53 e11_15 e11_43 e11_68 e11_74 e15_31 e15_63 e15_71 e16_31 e16_73 e16_75 e16_84 e19_27 e19_28 e19_63 e19_71 e23_73 e23_80 e23_84 e25_53 e25_75 e27_58 e27_65 e27_85 e28_65 e28_90 e28_91 e29_53 e29_80 e29_85 e31_43 e31_59 e34_47 e34_51 e34_77 e34_81 e43_47 e43_73 e46_53 e46_75 e46_84 e47_52 e47_74 e51_52 e51_98 e52_73 e53_55 e53_61 e53_76 e53_77 e53_81 e53_92 e53_95 e55_58 e55_85 e58_63 e58_76 e59_71 e59_75 e61_68 e61_74 e63_68 e65_82 e65_98 e68_76 e71_91 e74_81 e80_82 e80_92 e82_85 e84_92 e90_98
  have eq17 : col 15 = col 17 := by
    by_contra e15_17
    exact block11 col e0_24 e0_33 e0_49 e0_86 e2_24 e2_37 e2_39 e2_54 e3_12 e3_24 e3_37 e3_86 e4_48 e4_62 e4_64 e7_33 e7_49 e7_64 e8_21 e8_40 e8_79 e8_94 e12_40 e12_57 e12_79 e13_18 e13_36 e13_66 e13_96 e14_70 e14_72 e14_94 e14_97 e15_17 e15_50 e15_60 e15_88 e17_26 e17_44 e17_87 e18_64 e18_97 e20_21 e20_48 e20_54 e20_62 e21_41 e21_45 e22_33 e22_62 e22_64 e24_38 e26_42 e26_83 e26_89 e30_39 e30_40 e30_57 e30_93 e32_48 e32_64 e32_70 e33_38 e35_44 e35_60 e35_83 e35_89 e36_49 e36_64 e37_78 e37_79 e38_54 e38_62 e39_41 e39_78 e40_41 e41_54 e42_60 e42_64 e42_88 e44_50 e44_70 e44_97 e45_48 e45_70 e45_94 e49_96 e50_69 e50_89 e56_72 e56_78 e56_79 e56_94 e57_67 e57_86 e60_69 e66_67 e66_72 e66_97 e67_93 e67_96 e69_83 e69_87 e72_93 e78_93 e83_88 e86_96 e87_88 e87_89
  exact e11_17 (eq11.trans eq17)

end PEqualNP.Outside.L_lib_28059_aux

open PEqualNP.Outside.L_lib_28059_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_28059 : (
∀ (E : List (ℕ × ℕ)),
  E = [(0, 24), (0, 33), (0, 49), (0, 86), (1, 23), (1, 52), (1, 82), (1, 98), (2, 24), (2, 37), (2, 39), (2, 54), (3, 12), (3, 24), (3, 37), (3, 86), (4, 48), (4, 62), (4, 64), (5, 51), (5, 77), (5, 90), (5, 95), (6, 10), (6, 90), (6, 91), (6, 95), (7, 33), (7, 49), (7, 64), (8, 21), (8, 40), (8, 79), (8, 94), (9, 10), (9, 25), (9, 59), (9, 91), (10, 53), (11, 17), (11, 43), (11, 68), (11, 74), (12, 40), (12, 57), (12, 79), (13, 18), (13, 36), (13, 66), (13, 96), (14, 70), (14, 72), (14, 94), (14, 97), (15, 31), (15, 50), (15, 60), (15, 63), (15, 71), (15, 88), (16, 31), (16, 73), (16, 75), (16, 84), (17, 26), (17, 44), (17, 87), (18, 64), (18, 97), (19, 27), (19, 28), (19, 63), (19, 71), (20, 21), (20, 48), (20, 54), (20, 62), (21, 41), (21, 45), (22, 33), (22, 62), (22, 64), (23, 73), (23, 80), (23, 84), (24, 38), (25, 53), (25, 75), (26, 42), (26, 83), (26, 89), (27, 58), (27, 65), (27, 85), (28, 65), (28, 90), (28, 91), (29, 53), (29, 80), (29, 85), (30, 39), (30, 40), (30, 57), (30, 93), (31, 43), (31, 59), (32, 48), (32, 64), (32, 70), (33, 38), (34, 47), (34, 51), (34, 77), (34, 81), (35, 44), (35, 60), (35, 83), (35, 89), (36, 49), (36, 64), (37, 78), (37, 79), (38, 54), (38, 62), (39, 41), (39, 78), (40, 41), (41, 54), (42, 60), (42, 64), (42, 88), (43, 47), (43, 73), (44, 50), (44, 70), (44, 97), (45, 48), (45, 70), (45, 94), (46, 53), (46, 75), (46, 84), (47, 52), (47, 74), (49, 96), (50, 69), (50, 89), (51, 52), (51, 98), (52, 73), (53, 55), (53, 61), (53, 76), (53, 77), (53, 81), (53, 92), (53, 95), (55, 58), (55, 85), (56, 72), (56, 78), (56, 79), (56, 94), (57, 67), (57, 86), (58, 63), (58, 76), (59, 71), (59, 75), (60, 69), (61, 68), (61, 74), (63, 68), (65, 82), (65, 98), (66, 67), (66, 72), (66, 97), (67, 93), (67, 96), (68, 76), (69, 83), (69, 87), (71, 91), (72, 93), (74, 81), (78, 93), (80, 82), (80, 92), (82, 85), (83, 88), (84, 92), (86, 96), (87, 88), (87, 89), (90, 98)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
) := by
  rintro E rfl ⟨col, proper⟩
  apply block1 col
  · exact proper (0, 24) (by decide +kernel)
  · exact proper (0, 33) (by decide +kernel)
  · exact proper (0, 49) (by decide +kernel)
  · exact proper (0, 86) (by decide +kernel)
  · exact proper (1, 23) (by decide +kernel)
  · exact proper (1, 52) (by decide +kernel)
  · exact proper (1, 82) (by decide +kernel)
  · exact proper (1, 98) (by decide +kernel)
  · exact proper (2, 24) (by decide +kernel)
  · exact proper (2, 37) (by decide +kernel)
  · exact proper (2, 39) (by decide +kernel)
  · exact proper (2, 54) (by decide +kernel)
  · exact proper (3, 12) (by decide +kernel)
  · exact proper (3, 24) (by decide +kernel)
  · exact proper (3, 37) (by decide +kernel)
  · exact proper (3, 86) (by decide +kernel)
  · exact proper (4, 48) (by decide +kernel)
  · exact proper (4, 62) (by decide +kernel)
  · exact proper (4, 64) (by decide +kernel)
  · exact proper (5, 51) (by decide +kernel)
  · exact proper (5, 77) (by decide +kernel)
  · exact proper (5, 90) (by decide +kernel)
  · exact proper (5, 95) (by decide +kernel)
  · exact proper (6, 10) (by decide +kernel)
  · exact proper (6, 90) (by decide +kernel)
  · exact proper (6, 91) (by decide +kernel)
  · exact proper (6, 95) (by decide +kernel)
  · exact proper (7, 33) (by decide +kernel)
  · exact proper (7, 49) (by decide +kernel)
  · exact proper (7, 64) (by decide +kernel)
  · exact proper (8, 21) (by decide +kernel)
  · exact proper (8, 40) (by decide +kernel)
  · exact proper (8, 79) (by decide +kernel)
  · exact proper (8, 94) (by decide +kernel)
  · exact proper (9, 10) (by decide +kernel)
  · exact proper (9, 25) (by decide +kernel)
  · exact proper (9, 59) (by decide +kernel)
  · exact proper (9, 91) (by decide +kernel)
  · exact proper (10, 53) (by decide +kernel)
  · exact proper (11, 17) (by decide +kernel)
  · exact proper (11, 43) (by decide +kernel)
  · exact proper (11, 68) (by decide +kernel)
  · exact proper (11, 74) (by decide +kernel)
  · exact proper (12, 40) (by decide +kernel)
  · exact proper (12, 57) (by decide +kernel)
  · exact proper (12, 79) (by decide +kernel)
  · exact proper (13, 18) (by decide +kernel)
  · exact proper (13, 36) (by decide +kernel)
  · exact proper (13, 66) (by decide +kernel)
  · exact proper (13, 96) (by decide +kernel)
  · exact proper (14, 70) (by decide +kernel)
  · exact proper (14, 72) (by decide +kernel)
  · exact proper (14, 94) (by decide +kernel)
  · exact proper (14, 97) (by decide +kernel)
  · exact proper (15, 31) (by decide +kernel)
  · exact proper (15, 50) (by decide +kernel)
  · exact proper (15, 60) (by decide +kernel)
  · exact proper (15, 63) (by decide +kernel)
  · exact proper (15, 71) (by decide +kernel)
  · exact proper (15, 88) (by decide +kernel)
  · exact proper (16, 31) (by decide +kernel)
  · exact proper (16, 73) (by decide +kernel)
  · exact proper (16, 75) (by decide +kernel)
  · exact proper (16, 84) (by decide +kernel)
  · exact proper (17, 26) (by decide +kernel)
  · exact proper (17, 44) (by decide +kernel)
  · exact proper (17, 87) (by decide +kernel)
  · exact proper (18, 64) (by decide +kernel)
  · exact proper (18, 97) (by decide +kernel)
  · exact proper (19, 27) (by decide +kernel)
  · exact proper (19, 28) (by decide +kernel)
  · exact proper (19, 63) (by decide +kernel)
  · exact proper (19, 71) (by decide +kernel)
  · exact proper (20, 21) (by decide +kernel)
  · exact proper (20, 48) (by decide +kernel)
  · exact proper (20, 54) (by decide +kernel)
  · exact proper (20, 62) (by decide +kernel)
  · exact proper (21, 41) (by decide +kernel)
  · exact proper (21, 45) (by decide +kernel)
  · exact proper (22, 33) (by decide +kernel)
  · exact proper (22, 62) (by decide +kernel)
  · exact proper (22, 64) (by decide +kernel)
  · exact proper (23, 73) (by decide +kernel)
  · exact proper (23, 80) (by decide +kernel)
  · exact proper (23, 84) (by decide +kernel)
  · exact proper (24, 38) (by decide +kernel)
  · exact proper (25, 53) (by decide +kernel)
  · exact proper (25, 75) (by decide +kernel)
  · exact proper (26, 42) (by decide +kernel)
  · exact proper (26, 83) (by decide +kernel)
  · exact proper (26, 89) (by decide +kernel)
  · exact proper (27, 58) (by decide +kernel)
  · exact proper (27, 65) (by decide +kernel)
  · exact proper (27, 85) (by decide +kernel)
  · exact proper (28, 65) (by decide +kernel)
  · exact proper (28, 90) (by decide +kernel)
  · exact proper (28, 91) (by decide +kernel)
  · exact proper (29, 53) (by decide +kernel)
  · exact proper (29, 80) (by decide +kernel)
  · exact proper (29, 85) (by decide +kernel)
  · exact proper (30, 39) (by decide +kernel)
  · exact proper (30, 40) (by decide +kernel)
  · exact proper (30, 57) (by decide +kernel)
  · exact proper (30, 93) (by decide +kernel)
  · exact proper (31, 43) (by decide +kernel)
  · exact proper (31, 59) (by decide +kernel)
  · exact proper (32, 48) (by decide +kernel)
  · exact proper (32, 64) (by decide +kernel)
  · exact proper (32, 70) (by decide +kernel)
  · exact proper (33, 38) (by decide +kernel)
  · exact proper (34, 47) (by decide +kernel)
  · exact proper (34, 51) (by decide +kernel)
  · exact proper (34, 77) (by decide +kernel)
  · exact proper (34, 81) (by decide +kernel)
  · exact proper (35, 44) (by decide +kernel)
  · exact proper (35, 60) (by decide +kernel)
  · exact proper (35, 83) (by decide +kernel)
  · exact proper (35, 89) (by decide +kernel)
  · exact proper (36, 49) (by decide +kernel)
  · exact proper (36, 64) (by decide +kernel)
  · exact proper (37, 78) (by decide +kernel)
  · exact proper (37, 79) (by decide +kernel)
  · exact proper (38, 54) (by decide +kernel)
  · exact proper (38, 62) (by decide +kernel)
  · exact proper (39, 41) (by decide +kernel)
  · exact proper (39, 78) (by decide +kernel)
  · exact proper (40, 41) (by decide +kernel)
  · exact proper (41, 54) (by decide +kernel)
  · exact proper (42, 60) (by decide +kernel)
  · exact proper (42, 64) (by decide +kernel)
  · exact proper (42, 88) (by decide +kernel)
  · exact proper (43, 47) (by decide +kernel)
  · exact proper (43, 73) (by decide +kernel)
  · exact proper (44, 50) (by decide +kernel)
  · exact proper (44, 70) (by decide +kernel)
  · exact proper (44, 97) (by decide +kernel)
  · exact proper (45, 48) (by decide +kernel)
  · exact proper (45, 70) (by decide +kernel)
  · exact proper (45, 94) (by decide +kernel)
  · exact proper (46, 53) (by decide +kernel)
  · exact proper (46, 75) (by decide +kernel)
  · exact proper (46, 84) (by decide +kernel)
  · exact proper (47, 52) (by decide +kernel)
  · exact proper (47, 74) (by decide +kernel)
  · exact proper (49, 96) (by decide +kernel)
  · exact proper (50, 69) (by decide +kernel)
  · exact proper (50, 89) (by decide +kernel)
  · exact proper (51, 52) (by decide +kernel)
  · exact proper (51, 98) (by decide +kernel)
  · exact proper (52, 73) (by decide +kernel)
  · exact proper (53, 55) (by decide +kernel)
  · exact proper (53, 61) (by decide +kernel)
  · exact proper (53, 76) (by decide +kernel)
  · exact proper (53, 77) (by decide +kernel)
  · exact proper (53, 81) (by decide +kernel)
  · exact proper (53, 92) (by decide +kernel)
  · exact proper (53, 95) (by decide +kernel)
  · exact proper (55, 58) (by decide +kernel)
  · exact proper (55, 85) (by decide +kernel)
  · exact proper (56, 72) (by decide +kernel)
  · exact proper (56, 78) (by decide +kernel)
  · exact proper (56, 79) (by decide +kernel)
  · exact proper (56, 94) (by decide +kernel)
  · exact proper (57, 67) (by decide +kernel)
  · exact proper (57, 86) (by decide +kernel)
  · exact proper (58, 63) (by decide +kernel)
  · exact proper (58, 76) (by decide +kernel)
  · exact proper (59, 71) (by decide +kernel)
  · exact proper (59, 75) (by decide +kernel)
  · exact proper (60, 69) (by decide +kernel)
  · exact proper (61, 68) (by decide +kernel)
  · exact proper (61, 74) (by decide +kernel)
  · exact proper (63, 68) (by decide +kernel)
  · exact proper (65, 82) (by decide +kernel)
  · exact proper (65, 98) (by decide +kernel)
  · exact proper (66, 67) (by decide +kernel)
  · exact proper (66, 72) (by decide +kernel)
  · exact proper (66, 97) (by decide +kernel)
  · exact proper (67, 93) (by decide +kernel)
  · exact proper (67, 96) (by decide +kernel)
  · exact proper (68, 76) (by decide +kernel)
  · exact proper (69, 83) (by decide +kernel)
  · exact proper (69, 87) (by decide +kernel)
  · exact proper (71, 91) (by decide +kernel)
  · exact proper (72, 93) (by decide +kernel)
  · exact proper (74, 81) (by decide +kernel)
  · exact proper (78, 93) (by decide +kernel)
  · exact proper (80, 82) (by decide +kernel)
  · exact proper (80, 92) (by decide +kernel)
  · exact proper (82, 85) (by decide +kernel)
  · exact proper (83, 88) (by decide +kernel)
  · exact proper (84, 92) (by decide +kernel)
  · exact proper (86, 96) (by decide +kernel)
  · exact proper (87, 88) (by decide +kernel)
  · exact proper (87, 89) (by decide +kernel)
  · exact proper (90, 98) (by decide +kernel)
