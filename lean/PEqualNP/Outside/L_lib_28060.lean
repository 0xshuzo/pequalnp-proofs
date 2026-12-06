import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Notation

namespace PEqualNP.Outside.L_lib_28060_aux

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
    (e0_28 : col 0 ≠ col 28)
    (e0_53 : col 0 ≠ col 53)
    (e0_64 : col 0 ≠ col 64)
    (e0_83 : col 0 ≠ col 83)
    (e1_35 : col 1 ≠ col 35)
    (e1_36 : col 1 ≠ col 36)
    (e1_37 : col 1 ≠ col 37)
    (e1_88 : col 1 ≠ col 88)
    (e2_20 : col 2 ≠ col 20)
    (e2_28 : col 2 ≠ col 28)
    (e2_62 : col 2 ≠ col 62)
    (e2_95 : col 2 ≠ col 95)
    (e4_13 : col 4 ≠ col 13)
    (e4_55 : col 4 ≠ col 55)
    (e4_60 : col 4 ≠ col 60)
    (e4_86 : col 4 ≠ col 86)
    (e5_19 : col 5 ≠ col 19)
    (e5_38 : col 5 ≠ col 38)
    (e5_71 : col 5 ≠ col 71)
    (e5_90 : col 5 ≠ col 90)
    (e6_24 : col 6 ≠ col 24)
    (e6_55 : col 6 ≠ col 55)
    (e6_96 : col 6 ≠ col 96)
    (e7_27 : col 7 ≠ col 27)
    (e7_31 : col 7 ≠ col 31)
    (e7_61 : col 7 ≠ col 61)
    (e7_62 : col 7 ≠ col 62)
    (e9_10 : col 9 ≠ col 10)
    (e9_24 : col 9 ≠ col 24)
    (e9_96 : col 9 ≠ col 96)
    (e10_23 : col 10 ≠ col 23)
    (e10_37 : col 10 ≠ col 37)
    (e10_75 : col 10 ≠ col 75)
    (e12_15 : col 12 ≠ col 15)
    (e12_33 : col 12 ≠ col 33)
    (e12_47 : col 12 ≠ col 47)
    (e12_57 : col 12 ≠ col 57)
    (e13_27 : col 13 ≠ col 27)
    (e13_44 : col 13 ≠ col 44)
    (e13_89 : col 13 ≠ col 89)
    (e15_20 : col 15 ≠ col 20)
    (e15_38 : col 15 ≠ col 38)
    (e15_81 : col 15 ≠ col 81)
    (e17_31 : col 17 ≠ col 31)
    (e17_47 : col 17 ≠ col 47)
    (e17_64 : col 17 ≠ col 64)
    (e17_82 : col 17 ≠ col 82)
    (e19_57 : col 19 ≠ col 57)
    (e19_72 : col 19 ≠ col 72)
    (e19_83 : col 19 ≠ col 83)
    (e20_33 : col 20 ≠ col 33)
    (e20_59 : col 20 ≠ col 59)
    (e23_24 : col 23 ≠ col 24)
    (e23_72 : col 23 ≠ col 72)
    (e24_44 : col 24 ≠ col 44)
    (e24_52 : col 24 ≠ col 52)
    (e24_71 : col 24 ≠ col 71)
    (e24_76 : col 24 ≠ col 76)
    (e24_89 : col 24 ≠ col 89)
    (e24_90 : col 24 ≠ col 90)
    (e27_60 : col 27 ≠ col 60)
    (e27_78 : col 27 ≠ col 78)
    (e28_35 : col 28 ≠ col 35)
    (e28_46 : col 28 ≠ col 46)
    (e31_46 : col 31 ≠ col 46)
    (e31_60 : col 31 ≠ col 60)
    (e33_73 : col 33 ≠ col 73)
    (e33_95 : col 33 ≠ col 95)
    (e35_53 : col 35 ≠ col 53)
    (e35_95 : col 35 ≠ col 95)
    (e36_55 : col 36 ≠ col 55)
    (e36_86 : col 36 ≠ col 86)
    (e36_96 : col 36 ≠ col 96)
    (e37_53 : col 37 ≠ col 53)
    (e37_96 : col 37 ≠ col 96)
    (e38_57 : col 38 ≠ col 57)
    (e38_92 : col 38 ≠ col 92)
    (e42_47 : col 42 ≠ col 47)
    (e42_57 : col 42 ≠ col 57)
    (e42_64 : col 42 ≠ col 64)
    (e42_83 : col 42 ≠ col 83)
    (e44_55 : col 44 ≠ col 55)
    (e46_62 : col 46 ≠ col 62)
    (e46_64 : col 46 ≠ col 64)
    (e47_73 : col 47 ≠ col 73)
    (e52_84 : col 52 ≠ col 84)
    (e52_92 : col 52 ≠ col 92)
    (e53_75 : col 53 ≠ col 75)
    (e59_61 : col 59 ≠ col 61)
    (e59_62 : col 59 ≠ col 62)
    (e59_81 : col 59 ≠ col 81)
    (e60_82 : col 60 ≠ col 82)
    (e61_78 : col 61 ≠ col 78)
    (e61_84 : col 61 ≠ col 84)
    (e71_92 : col 71 ≠ col 92)
    (e72_75 : col 72 ≠ col 75)
    (e72_90 : col 72 ≠ col 90)
    (e73_82 : col 73 ≠ col 82)
    (e73_88 : col 73 ≠ col 88)
    (e75_83 : col 75 ≠ col 83)
    (e76_78 : col 76 ≠ col 78)
    (e76_84 : col 76 ≠ col 84)
    (e78_89 : col 78 ≠ col 89)
    (e81_84 : col 81 ≠ col 84)
    (e81_92 : col 81 ≠ col 92)
    (e82_86 : col 82 ≠ col 86)
    (e86_88 : col 86 ≠ col 88)
    (e88_95 : col 88 ≠ col 95)
    : False := by
  have s1_0 : (-step (col 2) (col 95)) + step (col 2) (col 28) = (-step (col 35) (col 95)) + (-step (col 28) (col 35)) := by
    simpa only [reverseStep _ _ e2_95, reverseStep _ _ e35_95, reverseStep _ _ e28_35] using squareStep _ _ _ _ e2_95.symm e2_28 e35_95.symm e28_35.symm
  have s1_2 : step (col 28) (col 46) + step (col 46) (col 64) = (-step (col 0) (col 28)) + step (col 0) (col 64) := by
    simpa only [reverseStep _ _ e0_28] using squareStep _ _ _ _ e28_46 e46_64 e0_28.symm e0_64
  have s1_4 : (-step (col 17) (col 64)) + step (col 17) (col 47) = (-step (col 42) (col 64)) + step (col 42) (col 47) := by
    simpa only [reverseStep _ _ e17_64, reverseStep _ _ e42_64] using squareStep _ _ _ _ e17_64.symm e17_47 e42_64.symm e42_47
  have s1_6 : step (col 47) (col 73) + (-step (col 33) (col 73)) = (-step (col 12) (col 47)) + step (col 12) (col 33) := by
    simpa only [reverseStep _ _ e33_73, reverseStep _ _ e12_47] using squareStep _ _ _ _ e47_73 e33_73.symm e12_47.symm e12_33
  have s1_8 : step (col 33) (col 95) + (-step (col 2) (col 95)) = (-step (col 20) (col 33)) + (-step (col 2) (col 20)) := by
    simpa only [reverseStep _ _ e2_95, reverseStep _ _ e20_33, reverseStep _ _ e2_20] using squareStep _ _ _ _ e33_95 e2_95.symm e20_33.symm e2_20.symm
  have s1_10 : step (col 2) (col 28) + step (col 28) (col 46) = step (col 2) (col 62) + (-step (col 46) (col 62)) := by
    simpa only [reverseStep _ _ e46_62] using squareStep _ _ _ _ e2_28 e28_46 e2_62 e46_62.symm
  have s1_12 : step (col 46) (col 64) + (-step (col 17) (col 64)) = (-step (col 31) (col 46)) + (-step (col 17) (col 31)) := by
    simpa only [reverseStep _ _ e17_64, reverseStep _ _ e31_46, reverseStep _ _ e17_31] using squareStep _ _ _ _ e46_64 e17_64.symm e31_46.symm e17_31.symm
  have s1_14 : step (col 17) (col 47) + step (col 47) (col 73) = step (col 17) (col 82) + (-step (col 73) (col 82)) := by
    simpa only [reverseStep _ _ e73_82] using squareStep _ _ _ _ e17_47 e47_73 e17_82 e73_82.symm
  have s1_16 : (-step (col 33) (col 73)) + step (col 33) (col 95) = step (col 73) (col 88) + step (col 88) (col 95) := by
    simpa only [reverseStep _ _ e33_73] using squareStep _ _ _ _ e33_73.symm e33_95 e73_88 e88_95
  have s2_1 : (-step (col 28) (col 35)) + (-step (col 0) (col 28)) = step (col 35) (col 53) + (-step (col 0) (col 53)) := by
    simpa only [reverseStep _ _ e28_35, reverseStep _ _ e0_28, reverseStep _ _ e0_53] using squareStep _ _ _ _ e28_35.symm e0_28.symm e35_53 e0_53.symm
  have s2_3 : step (col 0) (col 64) + (-step (col 42) (col 64)) = step (col 0) (col 83) + (-step (col 42) (col 83)) := by
    simpa only [reverseStep _ _ e42_64, reverseStep _ _ e42_83] using squareStep _ _ _ _ e0_64 e42_64.symm e0_83 e42_83.symm
  have s2_5 : step (col 42) (col 47) + (-step (col 12) (col 47)) = step (col 42) (col 57) + (-step (col 12) (col 57)) := by
    simpa only [reverseStep _ _ e12_47, reverseStep _ _ e12_57] using squareStep _ _ _ _ e42_47 e12_47.symm e42_57 e12_57.symm
  have s2_7 : step (col 12) (col 33) + (-step (col 20) (col 33)) = step (col 12) (col 15) + step (col 15) (col 20) := by
    simpa only [reverseStep _ _ e20_33] using squareStep _ _ _ _ e12_33 e20_33.symm e12_15 e15_20
  have s2_9 : (-step (col 2) (col 20)) + step (col 2) (col 62) = step (col 20) (col 59) + step (col 59) (col 62) := by
    simpa only [reverseStep _ _ e2_20] using squareStep _ _ _ _ e2_20.symm e2_62 e20_59 e59_62
  have s2_11 : (-step (col 46) (col 62)) + (-step (col 31) (col 46)) = (-step (col 7) (col 62)) + step (col 7) (col 31) := by
    simpa only [reverseStep _ _ e46_62, reverseStep _ _ e31_46, reverseStep _ _ e7_62] using squareStep _ _ _ _ e46_62.symm e31_46.symm e7_62.symm e7_31
  have s2_13 : (-step (col 17) (col 31)) + step (col 17) (col 82) = step (col 31) (col 60) + step (col 60) (col 82) := by
    simpa only [reverseStep _ _ e17_31] using squareStep _ _ _ _ e17_31.symm e17_82 e31_60 e60_82
  have s2_15 : (-step (col 73) (col 82)) + step (col 73) (col 88) = step (col 82) (col 86) + step (col 86) (col 88) := by
    simpa only [reverseStep _ _ e73_82] using squareStep _ _ _ _ e73_82.symm e73_88 e82_86 e86_88
  have s2_17 : step (col 88) (col 95) + (-step (col 35) (col 95)) = (-step (col 1) (col 88)) + step (col 1) (col 35) := by
    simpa only [reverseStep _ _ e35_95, reverseStep _ _ e1_88] using squareStep _ _ _ _ e88_95 e35_95.symm e1_88.symm e1_35
  have s3_0 : step (col 1) (col 35) + step (col 35) (col 53) = step (col 1) (col 37) + step (col 37) (col 53) := by
    exact squareStep _ _ _ _ e1_35 e35_53 e1_37 e37_53
  have s3_2 : (-step (col 0) (col 53)) + step (col 0) (col 83) = step (col 53) (col 75) + step (col 75) (col 83) := by
    simpa only [reverseStep _ _ e0_53] using squareStep _ _ _ _ e0_53.symm e0_83 e53_75 e75_83
  have s3_4 : (-step (col 42) (col 83)) + step (col 42) (col 57) = (-step (col 19) (col 83)) + step (col 19) (col 57) := by
    simpa only [reverseStep _ _ e42_83, reverseStep _ _ e19_83] using squareStep _ _ _ _ e42_83.symm e42_57 e19_83.symm e19_57
  have s3_6 : (-step (col 12) (col 57)) + step (col 12) (col 15) = (-step (col 38) (col 57)) + (-step (col 15) (col 38)) := by
    simpa only [reverseStep _ _ e12_57, reverseStep _ _ e38_57, reverseStep _ _ e15_38] using squareStep _ _ _ _ e12_57.symm e12_15 e38_57.symm e15_38.symm
  have s3_8 : step (col 15) (col 20) + step (col 20) (col 59) = step (col 15) (col 81) + (-step (col 59) (col 81)) := by
    simpa only [reverseStep _ _ e59_81] using squareStep _ _ _ _ e15_20 e20_59 e15_81 e59_81.symm
  have s3_10 : step (col 59) (col 62) + (-step (col 7) (col 62)) = step (col 59) (col 61) + (-step (col 7) (col 61)) := by
    simpa only [reverseStep _ _ e7_62, reverseStep _ _ e7_61] using squareStep _ _ _ _ e59_62 e7_62.symm e59_61 e7_61.symm
  have s3_12 : step (col 7) (col 31) + step (col 31) (col 60) = step (col 7) (col 27) + step (col 27) (col 60) := by
    exact squareStep _ _ _ _ e7_31 e31_60 e7_27 e27_60
  have s3_14 : step (col 60) (col 82) + step (col 82) (col 86) = (-step (col 4) (col 60)) + step (col 4) (col 86) := by
    simpa only [reverseStep _ _ e4_60] using squareStep _ _ _ _ e60_82 e82_86 e4_60.symm e4_86
  have s3_16 : step (col 86) (col 88) + (-step (col 1) (col 88)) = (-step (col 36) (col 86)) + (-step (col 1) (col 36)) := by
    simpa only [reverseStep _ _ e1_88, reverseStep _ _ e36_86, reverseStep _ _ e1_36] using squareStep _ _ _ _ e86_88 e1_88.symm e36_86.symm e1_36.symm
  have s4_1 : step (col 37) (col 53) + step (col 53) (col 75) = (-step (col 10) (col 37)) + step (col 10) (col 75) := by
    simpa only [reverseStep _ _ e10_37] using squareStep _ _ _ _ e37_53 e53_75 e10_37.symm e10_75
  have s4_3 : step (col 75) (col 83) + (-step (col 19) (col 83)) = (-step (col 72) (col 75)) + (-step (col 19) (col 72)) := by
    simpa only [reverseStep _ _ e19_83, reverseStep _ _ e72_75, reverseStep _ _ e19_72] using squareStep _ _ _ _ e75_83 e19_83.symm e72_75.symm e19_72.symm
  have s4_5 : step (col 19) (col 57) + (-step (col 38) (col 57)) = (-step (col 5) (col 19)) + step (col 5) (col 38) := by
    simpa only [reverseStep _ _ e38_57, reverseStep _ _ e5_19] using squareStep _ _ _ _ e19_57 e38_57.symm e5_19.symm e5_38
  have s4_7 : (-step (col 15) (col 38)) + step (col 15) (col 81) = step (col 38) (col 92) + (-step (col 81) (col 92)) := by
    simpa only [reverseStep _ _ e15_38, reverseStep _ _ e81_92] using squareStep _ _ _ _ e15_38.symm e15_81 e38_92 e81_92.symm
  have s4_9 : (-step (col 59) (col 81)) + step (col 59) (col 61) = step (col 81) (col 84) + (-step (col 61) (col 84)) := by
    simpa only [reverseStep _ _ e59_81, reverseStep _ _ e61_84] using squareStep _ _ _ _ e59_81.symm e59_61 e81_84 e61_84.symm
  have s4_11 : (-step (col 7) (col 61)) + step (col 7) (col 27) = step (col 61) (col 78) + (-step (col 27) (col 78)) := by
    simpa only [reverseStep _ _ e7_61, reverseStep _ _ e27_78] using squareStep _ _ _ _ e7_61.symm e7_27 e61_78 e27_78.symm
  have s4_13 : step (col 27) (col 60) + (-step (col 4) (col 60)) = (-step (col 13) (col 27)) + (-step (col 4) (col 13)) := by
    simpa only [reverseStep _ _ e4_60, reverseStep _ _ e13_27, reverseStep _ _ e4_13] using squareStep _ _ _ _ e27_60 e4_60.symm e13_27.symm e4_13.symm
  have s4_15 : step (col 4) (col 86) + (-step (col 36) (col 86)) = step (col 4) (col 55) + (-step (col 36) (col 55)) := by
    simpa only [reverseStep _ _ e36_86, reverseStep _ _ e36_55] using squareStep _ _ _ _ e4_86 e36_86.symm e4_55 e36_55.symm
  have s4_17 : (-step (col 1) (col 36)) + step (col 1) (col 37) = step (col 36) (col 96) + (-step (col 37) (col 96)) := by
    simpa only [reverseStep _ _ e1_36, reverseStep _ _ e37_96] using squareStep _ _ _ _ e1_36.symm e1_37 e36_96 e37_96.symm
  have s5_0 : (-step (col 37) (col 96)) + (-step (col 10) (col 37)) = (-step (col 9) (col 96)) + step (col 9) (col 10) := by
    simpa only [reverseStep _ _ e37_96, reverseStep _ _ e10_37, reverseStep _ _ e9_96] using squareStep _ _ _ _ e37_96.symm e10_37.symm e9_96.symm e9_10
  have s5_2 : step (col 10) (col 75) + (-step (col 72) (col 75)) = step (col 10) (col 23) + step (col 23) (col 72) := by
    simpa only [reverseStep _ _ e72_75] using squareStep _ _ _ _ e10_75 e72_75.symm e10_23 e23_72
  have s5_4 : (-step (col 19) (col 72)) + (-step (col 5) (col 19)) = step (col 72) (col 90) + (-step (col 5) (col 90)) := by
    simpa only [reverseStep _ _ e19_72, reverseStep _ _ e5_19, reverseStep _ _ e5_90] using squareStep _ _ _ _ e19_72.symm e5_19.symm e72_90 e5_90.symm
  have s5_6 : step (col 5) (col 38) + step (col 38) (col 92) = step (col 5) (col 71) + step (col 71) (col 92) := by
    exact squareStep _ _ _ _ e5_38 e38_92 e5_71 e71_92
  have s5_8 : (-step (col 81) (col 92)) + step (col 81) (col 84) = (-step (col 52) (col 92)) + step (col 52) (col 84) := by
    simpa only [reverseStep _ _ e81_92, reverseStep _ _ e52_92] using squareStep _ _ _ _ e81_92.symm e81_84 e52_92.symm e52_84
  have s5_10 : (-step (col 61) (col 84)) + step (col 61) (col 78) = (-step (col 76) (col 84)) + step (col 76) (col 78) := by
    simpa only [reverseStep _ _ e61_84, reverseStep _ _ e76_84] using squareStep _ _ _ _ e61_84.symm e61_78 e76_84.symm e76_78
  have s5_12 : (-step (col 27) (col 78)) + (-step (col 13) (col 27)) = step (col 78) (col 89) + (-step (col 13) (col 89)) := by
    simpa only [reverseStep _ _ e27_78, reverseStep _ _ e13_27, reverseStep _ _ e13_89] using squareStep _ _ _ _ e27_78.symm e13_27.symm e78_89 e13_89.symm
  have s5_14 : (-step (col 4) (col 13)) + step (col 4) (col 55) = step (col 13) (col 44) + step (col 44) (col 55) := by
    simpa only [reverseStep _ _ e4_13] using squareStep _ _ _ _ e4_13.symm e4_55 e13_44 e44_55
  have s5_16 : (-step (col 36) (col 55)) + step (col 36) (col 96) = (-step (col 6) (col 55)) + step (col 6) (col 96) := by
    simpa only [reverseStep _ _ e36_55, reverseStep _ _ e6_55] using squareStep _ _ _ _ e36_55.symm e36_96 e6_55.symm e6_96
  have s6_1 : step (col 9) (col 10) + step (col 10) (col 23) = step (col 9) (col 24) + (-step (col 23) (col 24)) := by
    simpa only [reverseStep _ _ e23_24] using squareStep _ _ _ _ e9_10 e10_23 e9_24 e23_24.symm
  have s6_3 : step (col 23) (col 72) + step (col 72) (col 90) = step (col 23) (col 24) + step (col 24) (col 90) := by
    exact squareStep _ _ _ _ e23_72 e72_90 e23_24 e24_90
  have s6_5 : (-step (col 5) (col 90)) + step (col 5) (col 71) = (-step (col 24) (col 90)) + step (col 24) (col 71) := by
    simpa only [reverseStep _ _ e5_90, reverseStep _ _ e24_90] using squareStep _ _ _ _ e5_90.symm e5_71 e24_90.symm e24_71
  have s6_7 : step (col 71) (col 92) + (-step (col 52) (col 92)) = (-step (col 24) (col 71)) + step (col 24) (col 52) := by
    simpa only [reverseStep _ _ e52_92, reverseStep _ _ e24_71] using squareStep _ _ _ _ e71_92 e52_92.symm e24_71.symm e24_52
  have s6_9 : step (col 52) (col 84) + (-step (col 76) (col 84)) = (-step (col 24) (col 52)) + step (col 24) (col 76) := by
    simpa only [reverseStep _ _ e76_84, reverseStep _ _ e24_52] using squareStep _ _ _ _ e52_84 e76_84.symm e24_52.symm e24_76
  have s6_11 : step (col 76) (col 78) + step (col 78) (col 89) = (-step (col 24) (col 76)) + step (col 24) (col 89) := by
    simpa only [reverseStep _ _ e24_76] using squareStep _ _ _ _ e76_78 e78_89 e24_76.symm e24_89
  have s6_13 : (-step (col 13) (col 89)) + step (col 13) (col 44) = (-step (col 24) (col 89)) + step (col 24) (col 44) := by
    simpa only [reverseStep _ _ e13_89, reverseStep _ _ e24_89] using squareStep _ _ _ _ e13_89.symm e13_44 e24_89.symm e24_44
  have s6_15 : step (col 44) (col 55) + (-step (col 6) (col 55)) = (-step (col 24) (col 44)) + (-step (col 6) (col 24)) := by
    simpa only [reverseStep _ _ e6_55, reverseStep _ _ e24_44, reverseStep _ _ e6_24] using squareStep _ _ _ _ e44_55 e6_55.symm e24_44.symm e6_24.symm
  have s6_17 : step (col 6) (col 96) + (-step (col 9) (col 96)) = step (col 6) (col 24) + (-step (col 9) (col 24)) := by
    simpa only [reverseStep _ _ e9_96, reverseStep _ _ e9_24] using squareStep _ _ _ _ e6_96 e9_96.symm e6_24 e9_24.symm
  have cancel : 2 * (step (col 2) (col 28) + step (col 28) (col 46) + step (col 46) (col 64) + (-step (col 17) (col 64)) + step (col 17) (col 47) + step (col 47) (col 73) + (-step (col 33) (col 73)) + step (col 33) (col 95) + (-step (col 2) (col 95))) = 0 := by
    linear_combination s1_0 + s1_2 + s1_4 + s1_6 + s1_8 + s1_10 + s1_12 + s1_14 + s1_16 + s2_1 + s2_3 + s2_5 + s2_7 + s2_9 + s2_11 + s2_13 + s2_15 + s2_17 + s3_0 + s3_2 + s3_4 + s3_6 + s3_8 + s3_10 + s3_12 + s3_14 + s3_16 + s4_1 + s4_3 + s4_5 + s4_7 + s4_9 + s4_11 + s4_13 + s4_15 + s4_17 + s5_0 + s5_2 + s5_4 + s5_6 + s5_8 + s5_10 + s5_12 + s5_14 + s5_16 + s6_1 + s6_3 + s6_5 + s6_7 + s6_9 + s6_11 + s6_13 + s6_15 + s6_17
  have odd0 := oddStep (col 2) (col 28)
  have odd1 := oddStep (col 28) (col 46)
  have odd2 := oddStep (col 46) (col 64)
  have odd3 := oddStep (col 17) (col 64)
  have odd4 := oddStep (col 17) (col 47)
  have odd5 := oddStep (col 47) (col 73)
  have odd6 := oddStep (col 33) (col 73)
  have odd7 := oddStep (col 33) (col 95)
  have odd8 := oddStep (col 2) (col 95)
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block11 (col : Nat → Fin 3)
    (e3_16 : col 3 ≠ col 16)
    (e3_41 : col 3 ≠ col 41)
    (e3_74 : col 3 ≠ col 74)
    (e8_32 : col 8 ≠ col 32)
    (e8_58 : col 8 ≠ col 58)
    (e8_69 : col 8 ≠ col 69)
    (e8_85 : col 8 ≠ col 85)
    (e11_21 : col 11 ≠ col 21)
    (e11_29 : col 11 ≠ col 29)
    (e11_41 : col 11 ≠ col 41)
    (e14_21 : col 14 ≠ col 21)
    (e14_25 : col 14 ≠ col 25)
    (e14_70 : col 14 ≠ col 70)
    (e14_93 : col 14 ≠ col 93)
    (e16_22 : col 16 ≠ col 22)
    (e16_50 : col 16 ≠ col 50)
    (e16_67 : col 16 ≠ col 67)
    (e18_48 : col 18 ≠ col 48)
    (e18_50 : col 18 ≠ col 50)
    (e18_56 : col 18 ≠ col 56)
    (e18_79 : col 18 ≠ col 79)
    (e19_32 : col 19 ≠ col 32)
    (e19_41 : col 19 ≠ col 41)
    (e19_85 : col 19 ≠ col 85)
    (e21_34 : col 21 ≠ col 34)
    (e21_39 : col 21 ≠ col 39)
    (e22_41 : col 22 ≠ col 41)
    (e22_91 : col 22 ≠ col 91)
    (e25_34 : col 25 ≠ col 34)
    (e25_68 : col 25 ≠ col 68)
    (e25_80 : col 25 ≠ col 80)
    (e26_30 : col 26 ≠ col 30)
    (e26_41 : col 26 ≠ col 41)
    (e26_87 : col 26 ≠ col 87)
    (e29_39 : col 29 ≠ col 39)
    (e29_45 : col 29 ≠ col 45)
    (e29_66 : col 29 ≠ col 66)
    (e30_68 : col 30 ≠ col 68)
    (e30_80 : col 30 ≠ col 80)
    (e30_97 : col 30 ≠ col 97)
    (e32_49 : col 32 ≠ col 49)
    (e32_51 : col 32 ≠ col 51)
    (e34_41 : col 34 ≠ col 41)
    (e39_56 : col 39 ≠ col 56)
    (e39_93 : col 39 ≠ col 93)
    (e40_41 : col 40 ≠ col 41)
    (e40_77 : col 40 ≠ col 77)
    (e40_85 : col 40 ≠ col 85)
    (e41_45 : col 41 ≠ col 45)
    (e41_49 : col 41 ≠ col 49)
    (e41_54 : col 41 ≠ col 54)
    (e41_80 : col 41 ≠ col 80)
    (e43_48 : col 43 ≠ col 48)
    (e43_58 : col 43 ≠ col 58)
    (e43_79 : col 43 ≠ col 79)
    (e43_97 : col 43 ≠ col 97)
    (e45_77 : col 45 ≠ col 77)
    (e48_63 : col 48 ≠ col 63)
    (e48_66 : col 48 ≠ col 66)
    (e49_74 : col 49 ≠ col 74)
    (e50_91 : col 50 ≠ col 91)
    (e50_94 : col 50 ≠ col 94)
    (e51_69 : col 51 ≠ col 69)
    (e51_74 : col 51 ≠ col 74)
    (e51_98 : col 51 ≠ col 98)
    (e54_87 : col 54 ≠ col 87)
    (e54_91 : col 54 ≠ col 91)
    (e56_66 : col 56 ≠ col 66)
    (e56_94 : col 56 ≠ col 94)
    (e58_63 : col 58 ≠ col 63)
    (e58_65 : col 58 ≠ col 65)
    (e63_77 : col 63 ≠ col 77)
    (e63_85 : col 63 ≠ col 85)
    (e65_68 : col 65 ≠ col 68)
    (e65_69 : col 65 ≠ col 69)
    (e65_97 : col 65 ≠ col 97)
    (e66_77 : col 66 ≠ col 77)
    (e67_74 : col 67 ≠ col 74)
    (e67_94 : col 67 ≠ col 94)
    (e67_98 : col 67 ≠ col 98)
    (e68_70 : col 68 ≠ col 70)
    (e69_70 : col 69 ≠ col 70)
    (e70_98 : col 70 ≠ col 98)
    (e79_87 : col 79 ≠ col 87)
    (e79_91 : col 79 ≠ col 91)
    (e87_97 : col 87 ≠ col 97)
    (e93_94 : col 93 ≠ col 94)
    (e93_98 : col 93 ≠ col 98)
    : False := by
  have s1_0 : (-step (col 18) (col 56)) + step (col 18) (col 48) = step (col 56) (col 66) + (-step (col 48) (col 66)) := by
    simpa only [reverseStep _ _ e18_56, reverseStep _ _ e48_66] using squareStep _ _ _ _ e18_56.symm e18_48 e56_66 e48_66.symm
  have s1_2 : (-step (col 43) (col 48)) + step (col 43) (col 58) = step (col 48) (col 63) + (-step (col 58) (col 63)) := by
    simpa only [reverseStep _ _ e43_48, reverseStep _ _ e58_63] using squareStep _ _ _ _ e43_48.symm e43_58 e48_63 e58_63.symm
  have s1_4 : step (col 58) (col 65) + step (col 65) (col 69) = (-step (col 8) (col 58)) + step (col 8) (col 69) := by
    simpa only [reverseStep _ _ e8_58] using squareStep _ _ _ _ e58_65 e65_69 e8_58.symm e8_69
  have s1_6 : step (col 69) (col 70) + step (col 70) (col 98) = (-step (col 51) (col 69)) + step (col 51) (col 98) := by
    simpa only [reverseStep _ _ e51_69] using squareStep _ _ _ _ e69_70 e70_98 e51_69.symm e51_98
  have s1_8 : (-step (col 93) (col 98)) + step (col 93) (col 94) = (-step (col 67) (col 98)) + step (col 67) (col 94) := by
    simpa only [reverseStep _ _ e93_98, reverseStep _ _ e67_98] using squareStep _ _ _ _ e93_98.symm e93_94 e67_98.symm e67_94
  have s1_10 : (-step (col 56) (col 94)) + (-step (col 18) (col 56)) = (-step (col 50) (col 94)) + (-step (col 18) (col 50)) := by
    simpa only [reverseStep _ _ e56_94, reverseStep _ _ e18_56, reverseStep _ _ e50_94, reverseStep _ _ e18_50] using squareStep _ _ _ _ e56_94.symm e18_56.symm e50_94.symm e18_50.symm
  have s1_12 : step (col 18) (col 48) + (-step (col 43) (col 48)) = step (col 18) (col 79) + (-step (col 43) (col 79)) := by
    simpa only [reverseStep _ _ e43_48, reverseStep _ _ e43_79] using squareStep _ _ _ _ e18_48 e43_48.symm e18_79 e43_79.symm
  have s1_14 : step (col 43) (col 58) + step (col 58) (col 65) = step (col 43) (col 97) + (-step (col 65) (col 97)) := by
    simpa only [reverseStep _ _ e65_97] using squareStep _ _ _ _ e43_58 e58_65 e43_97 e65_97.symm
  have s1_16 : step (col 65) (col 69) + step (col 69) (col 70) = step (col 65) (col 68) + step (col 68) (col 70) := by
    exact squareStep _ _ _ _ e65_69 e69_70 e65_68 e68_70
  have s1_18 : step (col 70) (col 98) + (-step (col 93) (col 98)) = (-step (col 14) (col 70)) + step (col 14) (col 93) := by
    simpa only [reverseStep _ _ e93_98, reverseStep _ _ e14_70] using squareStep _ _ _ _ e70_98 e93_98.symm e14_70.symm e14_93
  have s1_20 : step (col 93) (col 94) + (-step (col 56) (col 94)) = (-step (col 39) (col 93)) + step (col 39) (col 56) := by
    simpa only [reverseStep _ _ e56_94, reverseStep _ _ e39_93] using squareStep _ _ _ _ e93_94 e56_94.symm e39_93.symm e39_56
  have s2_1 : (-step (col 48) (col 66)) + step (col 48) (col 63) = step (col 66) (col 77) + (-step (col 63) (col 77)) := by
    simpa only [reverseStep _ _ e48_66, reverseStep _ _ e63_77] using squareStep _ _ _ _ e48_66.symm e48_63 e66_77 e63_77.symm
  have s2_3 : (-step (col 58) (col 63)) + (-step (col 8) (col 58)) = step (col 63) (col 85) + (-step (col 8) (col 85)) := by
    simpa only [reverseStep _ _ e58_63, reverseStep _ _ e8_58, reverseStep _ _ e8_85] using squareStep _ _ _ _ e58_63.symm e8_58.symm e63_85 e8_85.symm
  have s2_5 : step (col 8) (col 69) + (-step (col 51) (col 69)) = step (col 8) (col 32) + step (col 32) (col 51) := by
    simpa only [reverseStep _ _ e51_69] using squareStep _ _ _ _ e8_69 e51_69.symm e8_32 e32_51
  have s2_7 : step (col 51) (col 98) + (-step (col 67) (col 98)) = step (col 51) (col 74) + (-step (col 67) (col 74)) := by
    simpa only [reverseStep _ _ e67_98, reverseStep _ _ e67_74] using squareStep _ _ _ _ e51_98 e67_98.symm e51_74 e67_74.symm
  have s2_9 : step (col 67) (col 94) + (-step (col 50) (col 94)) = (-step (col 16) (col 67)) + step (col 16) (col 50) := by
    simpa only [reverseStep _ _ e50_94, reverseStep _ _ e16_67] using squareStep _ _ _ _ e67_94 e50_94.symm e16_67.symm e16_50
  have s2_11 : (-step (col 18) (col 50)) + step (col 18) (col 79) = step (col 50) (col 91) + (-step (col 79) (col 91)) := by
    simpa only [reverseStep _ _ e18_50, reverseStep _ _ e79_91] using squareStep _ _ _ _ e18_50.symm e18_79 e50_91 e79_91.symm
  have s2_13 : (-step (col 43) (col 79)) + step (col 43) (col 97) = step (col 79) (col 87) + step (col 87) (col 97) := by
    simpa only [reverseStep _ _ e43_79] using squareStep _ _ _ _ e43_79.symm e43_97 e79_87 e87_97
  have s2_15 : (-step (col 65) (col 97)) + step (col 65) (col 68) = (-step (col 30) (col 97)) + step (col 30) (col 68) := by
    simpa only [reverseStep _ _ e65_97, reverseStep _ _ e30_97] using squareStep _ _ _ _ e65_97.symm e65_68 e30_97.symm e30_68
  have s2_17 : step (col 68) (col 70) + (-step (col 14) (col 70)) = (-step (col 25) (col 68)) + (-step (col 14) (col 25)) := by
    simpa only [reverseStep _ _ e14_70, reverseStep _ _ e25_68, reverseStep _ _ e14_25] using squareStep _ _ _ _ e68_70 e14_70.symm e25_68.symm e14_25.symm
  have s2_19 : step (col 14) (col 93) + (-step (col 39) (col 93)) = step (col 14) (col 21) + step (col 21) (col 39) := by
    simpa only [reverseStep _ _ e39_93] using squareStep _ _ _ _ e14_93 e39_93.symm e14_21 e21_39
  have s2_21 : step (col 39) (col 56) + step (col 56) (col 66) = (-step (col 29) (col 39)) + step (col 29) (col 66) := by
    simpa only [reverseStep _ _ e29_39] using squareStep _ _ _ _ e39_56 e56_66 e29_39.symm e29_66
  have s3_0 : step (col 29) (col 66) + step (col 66) (col 77) = step (col 29) (col 45) + step (col 45) (col 77) := by
    exact squareStep _ _ _ _ e29_66 e66_77 e29_45 e45_77
  have s3_2 : (-step (col 63) (col 77)) + step (col 63) (col 85) = (-step (col 40) (col 77)) + step (col 40) (col 85) := by
    simpa only [reverseStep _ _ e63_77, reverseStep _ _ e40_77] using squareStep _ _ _ _ e63_77.symm e63_85 e40_77.symm e40_85
  have s3_4 : (-step (col 8) (col 85)) + step (col 8) (col 32) = (-step (col 19) (col 85)) + step (col 19) (col 32) := by
    simpa only [reverseStep _ _ e8_85, reverseStep _ _ e19_85] using squareStep _ _ _ _ e8_85.symm e8_32 e19_85.symm e19_32
  have s3_6 : step (col 32) (col 51) + step (col 51) (col 74) = step (col 32) (col 49) + step (col 49) (col 74) := by
    exact squareStep _ _ _ _ e32_51 e51_74 e32_49 e49_74
  have s3_8 : (-step (col 67) (col 74)) + (-step (col 16) (col 67)) = (-step (col 3) (col 74)) + step (col 3) (col 16) := by
    simpa only [reverseStep _ _ e67_74, reverseStep _ _ e16_67, reverseStep _ _ e3_74] using squareStep _ _ _ _ e67_74.symm e16_67.symm e3_74.symm e3_16
  have s3_10 : step (col 16) (col 50) + step (col 50) (col 91) = step (col 16) (col 22) + step (col 22) (col 91) := by
    exact squareStep _ _ _ _ e16_50 e50_91 e16_22 e22_91
  have s3_12 : (-step (col 79) (col 91)) + step (col 79) (col 87) = (-step (col 54) (col 91)) + step (col 54) (col 87) := by
    simpa only [reverseStep _ _ e79_91, reverseStep _ _ e54_91] using squareStep _ _ _ _ e79_91.symm e79_87 e54_91.symm e54_87
  have s3_14 : step (col 87) (col 97) + (-step (col 30) (col 97)) = (-step (col 26) (col 87)) + step (col 26) (col 30) := by
    simpa only [reverseStep _ _ e30_97, reverseStep _ _ e26_87] using squareStep _ _ _ _ e87_97 e30_97.symm e26_87.symm e26_30
  have s3_16 : step (col 30) (col 68) + (-step (col 25) (col 68)) = step (col 30) (col 80) + (-step (col 25) (col 80)) := by
    simpa only [reverseStep _ _ e25_68, reverseStep _ _ e25_80] using squareStep _ _ _ _ e30_68 e25_68.symm e30_80 e25_80.symm
  have s3_18 : (-step (col 14) (col 25)) + step (col 14) (col 21) = step (col 25) (col 34) + (-step (col 21) (col 34)) := by
    simpa only [reverseStep _ _ e14_25, reverseStep _ _ e21_34] using squareStep _ _ _ _ e14_25.symm e14_21 e25_34 e21_34.symm
  have s3_20 : step (col 21) (col 39) + (-step (col 29) (col 39)) = (-step (col 11) (col 21)) + step (col 11) (col 29) := by
    simpa only [reverseStep _ _ e29_39, reverseStep _ _ e11_21] using squareStep _ _ _ _ e21_39 e29_39.symm e11_21.symm e11_29
  have s4_1 : step (col 45) (col 77) + (-step (col 40) (col 77)) = (-step (col 41) (col 45)) + (-step (col 40) (col 41)) := by
    simpa only [reverseStep _ _ e40_77, reverseStep _ _ e41_45, reverseStep _ _ e40_41] using squareStep _ _ _ _ e45_77 e40_77.symm e41_45.symm e40_41.symm
  have s4_3 : step (col 40) (col 85) + (-step (col 19) (col 85)) = step (col 40) (col 41) + (-step (col 19) (col 41)) := by
    simpa only [reverseStep _ _ e19_85, reverseStep _ _ e19_41] using squareStep _ _ _ _ e40_85 e19_85.symm e40_41 e19_41.symm
  have s4_5 : step (col 19) (col 32) + step (col 32) (col 49) = step (col 19) (col 41) + step (col 41) (col 49) := by
    exact squareStep _ _ _ _ e19_32 e32_49 e19_41 e41_49
  have s4_7 : step (col 49) (col 74) + (-step (col 3) (col 74)) = (-step (col 41) (col 49)) + (-step (col 3) (col 41)) := by
    simpa only [reverseStep _ _ e3_74, reverseStep _ _ e41_49, reverseStep _ _ e3_41] using squareStep _ _ _ _ e49_74 e3_74.symm e41_49.symm e3_41.symm
  have s4_9 : step (col 3) (col 16) + step (col 16) (col 22) = step (col 3) (col 41) + (-step (col 22) (col 41)) := by
    simpa only [reverseStep _ _ e22_41] using squareStep _ _ _ _ e3_16 e16_22 e3_41 e22_41.symm
  have s4_11 : step (col 22) (col 91) + (-step (col 54) (col 91)) = step (col 22) (col 41) + step (col 41) (col 54) := by
    simpa only [reverseStep _ _ e54_91] using squareStep _ _ _ _ e22_91 e54_91.symm e22_41 e41_54
  have s4_13 : step (col 54) (col 87) + (-step (col 26) (col 87)) = (-step (col 41) (col 54)) + (-step (col 26) (col 41)) := by
    simpa only [reverseStep _ _ e26_87, reverseStep _ _ e41_54, reverseStep _ _ e26_41] using squareStep _ _ _ _ e54_87 e26_87.symm e41_54.symm e26_41.symm
  have s4_15 : step (col 26) (col 30) + step (col 30) (col 80) = step (col 26) (col 41) + step (col 41) (col 80) := by
    exact squareStep _ _ _ _ e26_30 e30_80 e26_41 e41_80
  have s4_17 : (-step (col 25) (col 80)) + step (col 25) (col 34) = (-step (col 41) (col 80)) + (-step (col 34) (col 41)) := by
    simpa only [reverseStep _ _ e25_80, reverseStep _ _ e41_80, reverseStep _ _ e34_41] using squareStep _ _ _ _ e25_80.symm e25_34 e41_80.symm e34_41.symm
  have s4_19 : (-step (col 21) (col 34)) + (-step (col 11) (col 21)) = step (col 34) (col 41) + (-step (col 11) (col 41)) := by
    simpa only [reverseStep _ _ e21_34, reverseStep _ _ e11_21, reverseStep _ _ e11_41] using squareStep _ _ _ _ e21_34.symm e11_21.symm e34_41 e11_41.symm
  have s4_21 : step (col 11) (col 29) + step (col 29) (col 45) = step (col 11) (col 41) + step (col 41) (col 45) := by
    exact squareStep _ _ _ _ e11_29 e29_45 e11_41 e41_45
  have cancel : 2 * (step (col 18) (col 48) + (-step (col 43) (col 48)) + step (col 43) (col 58) + step (col 58) (col 65) + step (col 65) (col 69) + step (col 69) (col 70) + step (col 70) (col 98) + (-step (col 93) (col 98)) + step (col 93) (col 94) + (-step (col 56) (col 94)) + (-step (col 18) (col 56))) = 0 := by
    linear_combination s1_0 + s1_2 + s1_4 + s1_6 + s1_8 + s1_10 + s1_12 + s1_14 + s1_16 + s1_18 + s1_20 + s2_1 + s2_3 + s2_5 + s2_7 + s2_9 + s2_11 + s2_13 + s2_15 + s2_17 + s2_19 + s2_21 + s3_0 + s3_2 + s3_4 + s3_6 + s3_8 + s3_10 + s3_12 + s3_14 + s3_16 + s3_18 + s3_20 + s4_1 + s4_3 + s4_5 + s4_7 + s4_9 + s4_11 + s4_13 + s4_15 + s4_17 + s4_19 + s4_21
  have odd0 := oddStep (col 18) (col 48)
  have odd1 := oddStep (col 43) (col 48)
  have odd2 := oddStep (col 43) (col 58)
  have odd3 := oddStep (col 58) (col 65)
  have odd4 := oddStep (col 65) (col 69)
  have odd5 := oddStep (col 69) (col 70)
  have odd6 := oddStep (col 70) (col 98)
  have odd7 := oddStep (col 93) (col 98)
  have odd8 := oddStep (col 93) (col 94)
  have odd9 := oddStep (col 56) (col 94)
  have odd10 := oddStep (col 18) (col 56)
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block1 (col : Nat → Fin 3)
    (e0_28 : col 0 ≠ col 28)
    (e0_53 : col 0 ≠ col 53)
    (e0_64 : col 0 ≠ col 64)
    (e0_83 : col 0 ≠ col 83)
    (e1_35 : col 1 ≠ col 35)
    (e1_36 : col 1 ≠ col 36)
    (e1_37 : col 1 ≠ col 37)
    (e1_88 : col 1 ≠ col 88)
    (e2_20 : col 2 ≠ col 20)
    (e2_28 : col 2 ≠ col 28)
    (e2_62 : col 2 ≠ col 62)
    (e2_95 : col 2 ≠ col 95)
    (e3_16 : col 3 ≠ col 16)
    (e3_41 : col 3 ≠ col 41)
    (e3_74 : col 3 ≠ col 74)
    (e4_13 : col 4 ≠ col 13)
    (e4_55 : col 4 ≠ col 55)
    (e4_60 : col 4 ≠ col 60)
    (e4_86 : col 4 ≠ col 86)
    (e5_38 : col 5 ≠ col 38)
    (e5_41 : col 5 ≠ col 41)
    (e5_71 : col 5 ≠ col 71)
    (e5_90 : col 5 ≠ col 90)
    (e6_24 : col 6 ≠ col 24)
    (e6_55 : col 6 ≠ col 55)
    (e6_96 : col 6 ≠ col 96)
    (e7_27 : col 7 ≠ col 27)
    (e7_31 : col 7 ≠ col 31)
    (e7_61 : col 7 ≠ col 61)
    (e7_62 : col 7 ≠ col 62)
    (e8_32 : col 8 ≠ col 32)
    (e8_58 : col 8 ≠ col 58)
    (e8_69 : col 8 ≠ col 69)
    (e8_85 : col 8 ≠ col 85)
    (e9_10 : col 9 ≠ col 10)
    (e9_24 : col 9 ≠ col 24)
    (e9_96 : col 9 ≠ col 96)
    (e10_23 : col 10 ≠ col 23)
    (e10_37 : col 10 ≠ col 37)
    (e10_75 : col 10 ≠ col 75)
    (e11_21 : col 11 ≠ col 21)
    (e11_29 : col 11 ≠ col 29)
    (e11_41 : col 11 ≠ col 41)
    (e12_15 : col 12 ≠ col 15)
    (e12_33 : col 12 ≠ col 33)
    (e12_47 : col 12 ≠ col 47)
    (e12_57 : col 12 ≠ col 57)
    (e13_27 : col 13 ≠ col 27)
    (e13_44 : col 13 ≠ col 44)
    (e13_89 : col 13 ≠ col 89)
    (e14_21 : col 14 ≠ col 21)
    (e14_25 : col 14 ≠ col 25)
    (e14_70 : col 14 ≠ col 70)
    (e14_93 : col 14 ≠ col 93)
    (e15_20 : col 15 ≠ col 20)
    (e15_38 : col 15 ≠ col 38)
    (e15_81 : col 15 ≠ col 81)
    (e16_22 : col 16 ≠ col 22)
    (e16_50 : col 16 ≠ col 50)
    (e16_67 : col 16 ≠ col 67)
    (e17_31 : col 17 ≠ col 31)
    (e17_47 : col 17 ≠ col 47)
    (e17_64 : col 17 ≠ col 64)
    (e17_82 : col 17 ≠ col 82)
    (e18_48 : col 18 ≠ col 48)
    (e18_50 : col 18 ≠ col 50)
    (e18_56 : col 18 ≠ col 56)
    (e18_79 : col 18 ≠ col 79)
    (e19_32 : col 19 ≠ col 32)
    (e19_57 : col 19 ≠ col 57)
    (e19_72 : col 19 ≠ col 72)
    (e19_83 : col 19 ≠ col 83)
    (e19_85 : col 19 ≠ col 85)
    (e20_33 : col 20 ≠ col 33)
    (e20_59 : col 20 ≠ col 59)
    (e21_34 : col 21 ≠ col 34)
    (e21_39 : col 21 ≠ col 39)
    (e22_41 : col 22 ≠ col 41)
    (e22_91 : col 22 ≠ col 91)
    (e23_24 : col 23 ≠ col 24)
    (e23_72 : col 23 ≠ col 72)
    (e24_44 : col 24 ≠ col 44)
    (e24_52 : col 24 ≠ col 52)
    (e24_71 : col 24 ≠ col 71)
    (e24_76 : col 24 ≠ col 76)
    (e24_89 : col 24 ≠ col 89)
    (e24_90 : col 24 ≠ col 90)
    (e25_34 : col 25 ≠ col 34)
    (e25_68 : col 25 ≠ col 68)
    (e25_80 : col 25 ≠ col 80)
    (e26_30 : col 26 ≠ col 30)
    (e26_41 : col 26 ≠ col 41)
    (e26_87 : col 26 ≠ col 87)
    (e27_60 : col 27 ≠ col 60)
    (e27_78 : col 27 ≠ col 78)
    (e28_35 : col 28 ≠ col 35)
    (e28_46 : col 28 ≠ col 46)
    (e29_39 : col 29 ≠ col 39)
    (e29_45 : col 29 ≠ col 45)
    (e29_66 : col 29 ≠ col 66)
    (e30_68 : col 30 ≠ col 68)
    (e30_80 : col 30 ≠ col 80)
    (e30_97 : col 30 ≠ col 97)
    (e31_46 : col 31 ≠ col 46)
    (e31_60 : col 31 ≠ col 60)
    (e32_49 : col 32 ≠ col 49)
    (e32_51 : col 32 ≠ col 51)
    (e33_73 : col 33 ≠ col 73)
    (e33_95 : col 33 ≠ col 95)
    (e34_41 : col 34 ≠ col 41)
    (e35_53 : col 35 ≠ col 53)
    (e35_95 : col 35 ≠ col 95)
    (e36_55 : col 36 ≠ col 55)
    (e36_86 : col 36 ≠ col 86)
    (e36_96 : col 36 ≠ col 96)
    (e37_53 : col 37 ≠ col 53)
    (e37_96 : col 37 ≠ col 96)
    (e38_57 : col 38 ≠ col 57)
    (e38_92 : col 38 ≠ col 92)
    (e39_56 : col 39 ≠ col 56)
    (e39_93 : col 39 ≠ col 93)
    (e40_41 : col 40 ≠ col 41)
    (e40_77 : col 40 ≠ col 77)
    (e40_85 : col 40 ≠ col 85)
    (e41_45 : col 41 ≠ col 45)
    (e41_49 : col 41 ≠ col 49)
    (e41_54 : col 41 ≠ col 54)
    (e41_80 : col 41 ≠ col 80)
    (e42_47 : col 42 ≠ col 47)
    (e42_57 : col 42 ≠ col 57)
    (e42_64 : col 42 ≠ col 64)
    (e42_83 : col 42 ≠ col 83)
    (e43_48 : col 43 ≠ col 48)
    (e43_58 : col 43 ≠ col 58)
    (e43_79 : col 43 ≠ col 79)
    (e43_97 : col 43 ≠ col 97)
    (e44_55 : col 44 ≠ col 55)
    (e45_77 : col 45 ≠ col 77)
    (e46_62 : col 46 ≠ col 62)
    (e46_64 : col 46 ≠ col 64)
    (e47_73 : col 47 ≠ col 73)
    (e48_63 : col 48 ≠ col 63)
    (e48_66 : col 48 ≠ col 66)
    (e49_74 : col 49 ≠ col 74)
    (e50_91 : col 50 ≠ col 91)
    (e50_94 : col 50 ≠ col 94)
    (e51_69 : col 51 ≠ col 69)
    (e51_74 : col 51 ≠ col 74)
    (e51_98 : col 51 ≠ col 98)
    (e52_84 : col 52 ≠ col 84)
    (e52_92 : col 52 ≠ col 92)
    (e53_75 : col 53 ≠ col 75)
    (e54_87 : col 54 ≠ col 87)
    (e54_91 : col 54 ≠ col 91)
    (e56_66 : col 56 ≠ col 66)
    (e56_94 : col 56 ≠ col 94)
    (e58_63 : col 58 ≠ col 63)
    (e58_65 : col 58 ≠ col 65)
    (e59_61 : col 59 ≠ col 61)
    (e59_62 : col 59 ≠ col 62)
    (e59_81 : col 59 ≠ col 81)
    (e60_82 : col 60 ≠ col 82)
    (e61_78 : col 61 ≠ col 78)
    (e61_84 : col 61 ≠ col 84)
    (e63_77 : col 63 ≠ col 77)
    (e63_85 : col 63 ≠ col 85)
    (e65_68 : col 65 ≠ col 68)
    (e65_69 : col 65 ≠ col 69)
    (e65_97 : col 65 ≠ col 97)
    (e66_77 : col 66 ≠ col 77)
    (e67_74 : col 67 ≠ col 74)
    (e67_94 : col 67 ≠ col 94)
    (e67_98 : col 67 ≠ col 98)
    (e68_70 : col 68 ≠ col 70)
    (e69_70 : col 69 ≠ col 70)
    (e70_98 : col 70 ≠ col 98)
    (e71_92 : col 71 ≠ col 92)
    (e72_75 : col 72 ≠ col 75)
    (e72_90 : col 72 ≠ col 90)
    (e73_82 : col 73 ≠ col 82)
    (e73_88 : col 73 ≠ col 88)
    (e75_83 : col 75 ≠ col 83)
    (e76_78 : col 76 ≠ col 78)
    (e76_84 : col 76 ≠ col 84)
    (e78_89 : col 78 ≠ col 89)
    (e79_87 : col 79 ≠ col 87)
    (e79_91 : col 79 ≠ col 91)
    (e81_84 : col 81 ≠ col 84)
    (e81_92 : col 81 ≠ col 92)
    (e82_86 : col 82 ≠ col 86)
    (e86_88 : col 86 ≠ col 88)
    (e87_97 : col 87 ≠ col 97)
    (e88_95 : col 88 ≠ col 95)
    (e93_94 : col 93 ≠ col 94)
    (e93_98 : col 93 ≠ col 98)
    : False := by
  have eq5 : col 5 = col 19 := by
    by_contra e5_19
    exact block10 col e0_28 e0_53 e0_64 e0_83 e1_35 e1_36 e1_37 e1_88 e2_20 e2_28 e2_62 e2_95 e4_13 e4_55 e4_60 e4_86 e5_19 e5_38 e5_71 e5_90 e6_24 e6_55 e6_96 e7_27 e7_31 e7_61 e7_62 e9_10 e9_24 e9_96 e10_23 e10_37 e10_75 e12_15 e12_33 e12_47 e12_57 e13_27 e13_44 e13_89 e15_20 e15_38 e15_81 e17_31 e17_47 e17_64 e17_82 e19_57 e19_72 e19_83 e20_33 e20_59 e23_24 e23_72 e24_44 e24_52 e24_71 e24_76 e24_89 e24_90 e27_60 e27_78 e28_35 e28_46 e31_46 e31_60 e33_73 e33_95 e35_53 e35_95 e36_55 e36_86 e36_96 e37_53 e37_96 e38_57 e38_92 e42_47 e42_57 e42_64 e42_83 e44_55 e46_62 e46_64 e47_73 e52_84 e52_92 e53_75 e59_61 e59_62 e59_81 e60_82 e61_78 e61_84 e71_92 e72_75 e72_90 e73_82 e73_88 e75_83 e76_78 e76_84 e78_89 e81_84 e81_92 e82_86 e86_88 e88_95
  have eq41 : col 19 = col 41 := by
    by_contra e19_41
    exact block11 col e3_16 e3_41 e3_74 e8_32 e8_58 e8_69 e8_85 e11_21 e11_29 e11_41 e14_21 e14_25 e14_70 e14_93 e16_22 e16_50 e16_67 e18_48 e18_50 e18_56 e18_79 e19_32 e19_41 e19_85 e21_34 e21_39 e22_41 e22_91 e25_34 e25_68 e25_80 e26_30 e26_41 e26_87 e29_39 e29_45 e29_66 e30_68 e30_80 e30_97 e32_49 e32_51 e34_41 e39_56 e39_93 e40_41 e40_77 e40_85 e41_45 e41_49 e41_54 e41_80 e43_48 e43_58 e43_79 e43_97 e45_77 e48_63 e48_66 e49_74 e50_91 e50_94 e51_69 e51_74 e51_98 e54_87 e54_91 e56_66 e56_94 e58_63 e58_65 e63_77 e63_85 e65_68 e65_69 e65_97 e66_77 e67_74 e67_94 e67_98 e68_70 e69_70 e70_98 e79_87 e79_91 e87_97 e93_94 e93_98
  exact e5_41 (eq5.trans eq41)

end PEqualNP.Outside.L_lib_28060_aux

open PEqualNP.Outside.L_lib_28060_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_28060 : (
∀ (E : List (ℕ × ℕ)),
  E = [(0, 28), (0, 53), (0, 64), (0, 83), (1, 35), (1, 36), (1, 37), (1, 88), (2, 20), (2, 28), (2, 62), (2, 95), (3, 16), (3, 41), (3, 74), (4, 13), (4, 55), (4, 60), (4, 86), (5, 38), (5, 41), (5, 71), (5, 90), (6, 24), (6, 55), (6, 77), (6, 96), (7, 27), (7, 31), (7, 61), (7, 62), (8, 32), (8, 58), (8, 69), (8, 85), (9, 10), (9, 24), (9, 96), (10, 23), (10, 37), (10, 75), (11, 21), (11, 29), (11, 41), (12, 15), (12, 33), (12, 47), (12, 57), (13, 27), (13, 44), (13, 89), (14, 21), (14, 25), (14, 70), (14, 93), (15, 20), (15, 38), (15, 70), (15, 81), (16, 22), (16, 50), (16, 67), (17, 31), (17, 47), (17, 64), (17, 82), (18, 48), (18, 50), (18, 56), (18, 79), (19, 32), (19, 57), (19, 72), (19, 83), (19, 85), (20, 33), (20, 59), (20, 77), (21, 34), (21, 39), (22, 41), (22, 91), (23, 24), (23, 72), (24, 44), (24, 52), (24, 71), (24, 76), (24, 89), (24, 90), (25, 34), (25, 68), (25, 80), (26, 30), (26, 41), (26, 87), (27, 60), (27, 78), (28, 35), (28, 46), (29, 39), (29, 45), (29, 66), (30, 68), (30, 80), (30, 97), (31, 46), (31, 60), (32, 49), (32, 51), (33, 73), (33, 95), (34, 41), (35, 53), (35, 95), (36, 55), (36, 86), (36, 96), (37, 53), (37, 96), (38, 57), (38, 92), (39, 56), (39, 93), (40, 41), (40, 77), (40, 85), (41, 45), (41, 49), (41, 54), (41, 67), (41, 80), (41, 84), (42, 47), (42, 57), (42, 64), (42, 83), (43, 48), (43, 58), (43, 79), (43, 97), (44, 55), (45, 77), (46, 62), (46, 64), (47, 73), (48, 63), (48, 66), (49, 74), (50, 91), (50, 94), (51, 69), (51, 74), (51, 98), (52, 84), (52, 92), (53, 75), (54, 87), (54, 91), (56, 66), (56, 94), (58, 63), (58, 65), (58, 95), (59, 61), (59, 62), (59, 81), (60, 82), (61, 78), (61, 84), (63, 77), (63, 85), (65, 68), (65, 69), (65, 97), (66, 77), (67, 74), (67, 94), (67, 98), (68, 70), (69, 70), (70, 98), (71, 92), (72, 75), (72, 90), (73, 82), (73, 88), (75, 83), (76, 78), (76, 84), (78, 89), (79, 87), (79, 91), (81, 84), (81, 92), (82, 86), (86, 88), (87, 97), (88, 95), (93, 94), (93, 98)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
) := by
  rintro E rfl ⟨col, proper⟩
  apply block1 col
  · exact proper (0, 28) (by decide +kernel)
  · exact proper (0, 53) (by decide +kernel)
  · exact proper (0, 64) (by decide +kernel)
  · exact proper (0, 83) (by decide +kernel)
  · exact proper (1, 35) (by decide +kernel)
  · exact proper (1, 36) (by decide +kernel)
  · exact proper (1, 37) (by decide +kernel)
  · exact proper (1, 88) (by decide +kernel)
  · exact proper (2, 20) (by decide +kernel)
  · exact proper (2, 28) (by decide +kernel)
  · exact proper (2, 62) (by decide +kernel)
  · exact proper (2, 95) (by decide +kernel)
  · exact proper (3, 16) (by decide +kernel)
  · exact proper (3, 41) (by decide +kernel)
  · exact proper (3, 74) (by decide +kernel)
  · exact proper (4, 13) (by decide +kernel)
  · exact proper (4, 55) (by decide +kernel)
  · exact proper (4, 60) (by decide +kernel)
  · exact proper (4, 86) (by decide +kernel)
  · exact proper (5, 38) (by decide +kernel)
  · exact proper (5, 41) (by decide +kernel)
  · exact proper (5, 71) (by decide +kernel)
  · exact proper (5, 90) (by decide +kernel)
  · exact proper (6, 24) (by decide +kernel)
  · exact proper (6, 55) (by decide +kernel)
  · exact proper (6, 96) (by decide +kernel)
  · exact proper (7, 27) (by decide +kernel)
  · exact proper (7, 31) (by decide +kernel)
  · exact proper (7, 61) (by decide +kernel)
  · exact proper (7, 62) (by decide +kernel)
  · exact proper (8, 32) (by decide +kernel)
  · exact proper (8, 58) (by decide +kernel)
  · exact proper (8, 69) (by decide +kernel)
  · exact proper (8, 85) (by decide +kernel)
  · exact proper (9, 10) (by decide +kernel)
  · exact proper (9, 24) (by decide +kernel)
  · exact proper (9, 96) (by decide +kernel)
  · exact proper (10, 23) (by decide +kernel)
  · exact proper (10, 37) (by decide +kernel)
  · exact proper (10, 75) (by decide +kernel)
  · exact proper (11, 21) (by decide +kernel)
  · exact proper (11, 29) (by decide +kernel)
  · exact proper (11, 41) (by decide +kernel)
  · exact proper (12, 15) (by decide +kernel)
  · exact proper (12, 33) (by decide +kernel)
  · exact proper (12, 47) (by decide +kernel)
  · exact proper (12, 57) (by decide +kernel)
  · exact proper (13, 27) (by decide +kernel)
  · exact proper (13, 44) (by decide +kernel)
  · exact proper (13, 89) (by decide +kernel)
  · exact proper (14, 21) (by decide +kernel)
  · exact proper (14, 25) (by decide +kernel)
  · exact proper (14, 70) (by decide +kernel)
  · exact proper (14, 93) (by decide +kernel)
  · exact proper (15, 20) (by decide +kernel)
  · exact proper (15, 38) (by decide +kernel)
  · exact proper (15, 81) (by decide +kernel)
  · exact proper (16, 22) (by decide +kernel)
  · exact proper (16, 50) (by decide +kernel)
  · exact proper (16, 67) (by decide +kernel)
  · exact proper (17, 31) (by decide +kernel)
  · exact proper (17, 47) (by decide +kernel)
  · exact proper (17, 64) (by decide +kernel)
  · exact proper (17, 82) (by decide +kernel)
  · exact proper (18, 48) (by decide +kernel)
  · exact proper (18, 50) (by decide +kernel)
  · exact proper (18, 56) (by decide +kernel)
  · exact proper (18, 79) (by decide +kernel)
  · exact proper (19, 32) (by decide +kernel)
  · exact proper (19, 57) (by decide +kernel)
  · exact proper (19, 72) (by decide +kernel)
  · exact proper (19, 83) (by decide +kernel)
  · exact proper (19, 85) (by decide +kernel)
  · exact proper (20, 33) (by decide +kernel)
  · exact proper (20, 59) (by decide +kernel)
  · exact proper (21, 34) (by decide +kernel)
  · exact proper (21, 39) (by decide +kernel)
  · exact proper (22, 41) (by decide +kernel)
  · exact proper (22, 91) (by decide +kernel)
  · exact proper (23, 24) (by decide +kernel)
  · exact proper (23, 72) (by decide +kernel)
  · exact proper (24, 44) (by decide +kernel)
  · exact proper (24, 52) (by decide +kernel)
  · exact proper (24, 71) (by decide +kernel)
  · exact proper (24, 76) (by decide +kernel)
  · exact proper (24, 89) (by decide +kernel)
  · exact proper (24, 90) (by decide +kernel)
  · exact proper (25, 34) (by decide +kernel)
  · exact proper (25, 68) (by decide +kernel)
  · exact proper (25, 80) (by decide +kernel)
  · exact proper (26, 30) (by decide +kernel)
  · exact proper (26, 41) (by decide +kernel)
  · exact proper (26, 87) (by decide +kernel)
  · exact proper (27, 60) (by decide +kernel)
  · exact proper (27, 78) (by decide +kernel)
  · exact proper (28, 35) (by decide +kernel)
  · exact proper (28, 46) (by decide +kernel)
  · exact proper (29, 39) (by decide +kernel)
  · exact proper (29, 45) (by decide +kernel)
  · exact proper (29, 66) (by decide +kernel)
  · exact proper (30, 68) (by decide +kernel)
  · exact proper (30, 80) (by decide +kernel)
  · exact proper (30, 97) (by decide +kernel)
  · exact proper (31, 46) (by decide +kernel)
  · exact proper (31, 60) (by decide +kernel)
  · exact proper (32, 49) (by decide +kernel)
  · exact proper (32, 51) (by decide +kernel)
  · exact proper (33, 73) (by decide +kernel)
  · exact proper (33, 95) (by decide +kernel)
  · exact proper (34, 41) (by decide +kernel)
  · exact proper (35, 53) (by decide +kernel)
  · exact proper (35, 95) (by decide +kernel)
  · exact proper (36, 55) (by decide +kernel)
  · exact proper (36, 86) (by decide +kernel)
  · exact proper (36, 96) (by decide +kernel)
  · exact proper (37, 53) (by decide +kernel)
  · exact proper (37, 96) (by decide +kernel)
  · exact proper (38, 57) (by decide +kernel)
  · exact proper (38, 92) (by decide +kernel)
  · exact proper (39, 56) (by decide +kernel)
  · exact proper (39, 93) (by decide +kernel)
  · exact proper (40, 41) (by decide +kernel)
  · exact proper (40, 77) (by decide +kernel)
  · exact proper (40, 85) (by decide +kernel)
  · exact proper (41, 45) (by decide +kernel)
  · exact proper (41, 49) (by decide +kernel)
  · exact proper (41, 54) (by decide +kernel)
  · exact proper (41, 80) (by decide +kernel)
  · exact proper (42, 47) (by decide +kernel)
  · exact proper (42, 57) (by decide +kernel)
  · exact proper (42, 64) (by decide +kernel)
  · exact proper (42, 83) (by decide +kernel)
  · exact proper (43, 48) (by decide +kernel)
  · exact proper (43, 58) (by decide +kernel)
  · exact proper (43, 79) (by decide +kernel)
  · exact proper (43, 97) (by decide +kernel)
  · exact proper (44, 55) (by decide +kernel)
  · exact proper (45, 77) (by decide +kernel)
  · exact proper (46, 62) (by decide +kernel)
  · exact proper (46, 64) (by decide +kernel)
  · exact proper (47, 73) (by decide +kernel)
  · exact proper (48, 63) (by decide +kernel)
  · exact proper (48, 66) (by decide +kernel)
  · exact proper (49, 74) (by decide +kernel)
  · exact proper (50, 91) (by decide +kernel)
  · exact proper (50, 94) (by decide +kernel)
  · exact proper (51, 69) (by decide +kernel)
  · exact proper (51, 74) (by decide +kernel)
  · exact proper (51, 98) (by decide +kernel)
  · exact proper (52, 84) (by decide +kernel)
  · exact proper (52, 92) (by decide +kernel)
  · exact proper (53, 75) (by decide +kernel)
  · exact proper (54, 87) (by decide +kernel)
  · exact proper (54, 91) (by decide +kernel)
  · exact proper (56, 66) (by decide +kernel)
  · exact proper (56, 94) (by decide +kernel)
  · exact proper (58, 63) (by decide +kernel)
  · exact proper (58, 65) (by decide +kernel)
  · exact proper (59, 61) (by decide +kernel)
  · exact proper (59, 62) (by decide +kernel)
  · exact proper (59, 81) (by decide +kernel)
  · exact proper (60, 82) (by decide +kernel)
  · exact proper (61, 78) (by decide +kernel)
  · exact proper (61, 84) (by decide +kernel)
  · exact proper (63, 77) (by decide +kernel)
  · exact proper (63, 85) (by decide +kernel)
  · exact proper (65, 68) (by decide +kernel)
  · exact proper (65, 69) (by decide +kernel)
  · exact proper (65, 97) (by decide +kernel)
  · exact proper (66, 77) (by decide +kernel)
  · exact proper (67, 74) (by decide +kernel)
  · exact proper (67, 94) (by decide +kernel)
  · exact proper (67, 98) (by decide +kernel)
  · exact proper (68, 70) (by decide +kernel)
  · exact proper (69, 70) (by decide +kernel)
  · exact proper (70, 98) (by decide +kernel)
  · exact proper (71, 92) (by decide +kernel)
  · exact proper (72, 75) (by decide +kernel)
  · exact proper (72, 90) (by decide +kernel)
  · exact proper (73, 82) (by decide +kernel)
  · exact proper (73, 88) (by decide +kernel)
  · exact proper (75, 83) (by decide +kernel)
  · exact proper (76, 78) (by decide +kernel)
  · exact proper (76, 84) (by decide +kernel)
  · exact proper (78, 89) (by decide +kernel)
  · exact proper (79, 87) (by decide +kernel)
  · exact proper (79, 91) (by decide +kernel)
  · exact proper (81, 84) (by decide +kernel)
  · exact proper (81, 92) (by decide +kernel)
  · exact proper (82, 86) (by decide +kernel)
  · exact proper (86, 88) (by decide +kernel)
  · exact proper (87, 97) (by decide +kernel)
  · exact proper (88, 95) (by decide +kernel)
  · exact proper (93, 94) (by decide +kernel)
  · exact proper (93, 98) (by decide +kernel)
