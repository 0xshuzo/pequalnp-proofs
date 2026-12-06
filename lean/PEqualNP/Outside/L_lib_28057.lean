import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Notation

namespace PEqualNP.Outside.L_lib_28057_aux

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
    (e3_17 : col 3 ≠ col 17)
    (e3_41 : col 3 ≠ col 41)
    (e3_89 : col 3 ≠ col 89)
    (e3_92 : col 3 ≠ col 92)
    (e13_22 : col 13 ≠ col 22)
    (e13_36 : col 13 ≠ col 36)
    (e13_68 : col 13 ≠ col 68)
    (e17_56 : col 17 ≠ col 56)
    (e17_63 : col 17 ≠ col 63)
    (e17_74 : col 17 ≠ col 74)
    (e22_41 : col 22 ≠ col 41)
    (e22_42 : col 22 ≠ col 42)
    (e22_84 : col 22 ≠ col 84)
    (e26_56 : col 26 ≠ col 56)
    (e26_68 : col 26 ≠ col 68)
    (e26_74 : col 26 ≠ col 74)
    (e28_68 : col 28 ≠ col 68)
    (e28_89 : col 28 ≠ col 89)
    (e28_92 : col 28 ≠ col 92)
    (e32_36 : col 32 ≠ col 36)
    (e32_68 : col 32 ≠ col 68)
    (e32_89 : col 32 ≠ col 89)
    (e34_52 : col 34 ≠ col 52)
    (e34_68 : col 34 ≠ col 68)
    (e34_74 : col 34 ≠ col 74)
    (e36_63 : col 36 ≠ col 63)
    (e36_84 : col 36 ≠ col 84)
    (e41_43 : col 41 ≠ col 43)
    (e41_56 : col 41 ≠ col 56)
    (e42_56 : col 42 ≠ col 56)
    (e42_68 : col 42 ≠ col 68)
    (e43_52 : col 43 ≠ col 52)
    (e43_84 : col 43 ≠ col 84)
    (e43_92 : col 43 ≠ col 92)
    (e52_62 : col 52 ≠ col 62)
    (e52_97 : col 52 ≠ col 97)
    (e62_63 : col 62 ≠ col 63)
    (e62_74 : col 62 ≠ col 74)
    (e62_84 : col 62 ≠ col 84)
    (e63_89 : col 63 ≠ col 89)
    (e68_97 : col 68 ≠ col 97)
    (e92_97 : col 92 ≠ col 97)
    : False := by
  have s1_0 : (-step (col 3) (col 41)) + step (col 3) (col 17) = step (col 41) (col 56) + (-step (col 17) (col 56)) := by
    simpa only [reverseStep _ _ e3_41, reverseStep _ _ e17_56] using squareStep _ _ _ _ e3_41.symm e3_17 e41_56 e17_56.symm
  have s1_2 : step (col 17) (col 63) + (-step (col 62) (col 63)) = step (col 17) (col 74) + (-step (col 62) (col 74)) := by
    simpa only [reverseStep _ _ e62_63, reverseStep _ _ e62_74] using squareStep _ _ _ _ e17_63 e62_63.symm e17_74 e62_74.symm
  have s1_4 : step (col 62) (col 84) + (-step (col 43) (col 84)) = (-step (col 52) (col 62)) + (-step (col 43) (col 52)) := by
    simpa only [reverseStep _ _ e43_84, reverseStep _ _ e52_62, reverseStep _ _ e43_52] using squareStep _ _ _ _ e62_84 e43_84.symm e52_62.symm e43_52.symm
  have s1_6 : (-step (col 41) (col 43)) + (-step (col 3) (col 41)) = step (col 43) (col 92) + (-step (col 3) (col 92)) := by
    simpa only [reverseStep _ _ e41_43, reverseStep _ _ e3_41, reverseStep _ _ e3_92] using squareStep _ _ _ _ e41_43.symm e3_41.symm e43_92 e3_92.symm
  have s1_8 : step (col 3) (col 17) + step (col 17) (col 63) = step (col 3) (col 89) + (-step (col 63) (col 89)) := by
    simpa only [reverseStep _ _ e63_89] using squareStep _ _ _ _ e3_17 e17_63 e3_89 e63_89.symm
  have s1_10 : (-step (col 62) (col 63)) + step (col 62) (col 84) = (-step (col 36) (col 63)) + step (col 36) (col 84) := by
    simpa only [reverseStep _ _ e62_63, reverseStep _ _ e36_63] using squareStep _ _ _ _ e62_63.symm e62_84 e36_63.symm e36_84
  have s1_12 : (-step (col 43) (col 84)) + (-step (col 41) (col 43)) = (-step (col 22) (col 84)) + step (col 22) (col 41) := by
    simpa only [reverseStep _ _ e43_84, reverseStep _ _ e41_43, reverseStep _ _ e22_84] using squareStep _ _ _ _ e43_84.symm e41_43.symm e22_84.symm e22_41
  have s2_1 : (-step (col 17) (col 56)) + step (col 17) (col 74) = (-step (col 26) (col 56)) + step (col 26) (col 74) := by
    simpa only [reverseStep _ _ e17_56, reverseStep _ _ e26_56] using squareStep _ _ _ _ e17_56.symm e17_74 e26_56.symm e26_74
  have s2_3 : (-step (col 62) (col 74)) + (-step (col 52) (col 62)) = (-step (col 34) (col 74)) + step (col 34) (col 52) := by
    simpa only [reverseStep _ _ e62_74, reverseStep _ _ e52_62, reverseStep _ _ e34_74] using squareStep _ _ _ _ e62_74.symm e52_62.symm e34_74.symm e34_52
  have s2_5 : (-step (col 43) (col 52)) + step (col 43) (col 92) = step (col 52) (col 97) + (-step (col 92) (col 97)) := by
    simpa only [reverseStep _ _ e43_52, reverseStep _ _ e92_97] using squareStep _ _ _ _ e43_52.symm e43_92 e52_97 e92_97.symm
  have s2_7 : (-step (col 3) (col 92)) + step (col 3) (col 89) = (-step (col 28) (col 92)) + step (col 28) (col 89) := by
    simpa only [reverseStep _ _ e3_92, reverseStep _ _ e28_92] using squareStep _ _ _ _ e3_92.symm e3_89 e28_92.symm e28_89
  have s2_9 : (-step (col 63) (col 89)) + (-step (col 36) (col 63)) = (-step (col 32) (col 89)) + step (col 32) (col 36) := by
    simpa only [reverseStep _ _ e63_89, reverseStep _ _ e36_63, reverseStep _ _ e32_89] using squareStep _ _ _ _ e63_89.symm e36_63.symm e32_89.symm e32_36
  have s2_11 : step (col 36) (col 84) + (-step (col 22) (col 84)) = (-step (col 13) (col 36)) + step (col 13) (col 22) := by
    simpa only [reverseStep _ _ e22_84, reverseStep _ _ e13_36] using squareStep _ _ _ _ e36_84 e22_84.symm e13_36.symm e13_22
  have s2_13 : step (col 22) (col 41) + step (col 41) (col 56) = step (col 22) (col 42) + step (col 42) (col 56) := by
    exact squareStep _ _ _ _ e22_41 e41_56 e22_42 e42_56
  have s3_0 : step (col 42) (col 56) + (-step (col 26) (col 56)) = step (col 42) (col 68) + (-step (col 26) (col 68)) := by
    simpa only [reverseStep _ _ e26_56, reverseStep _ _ e26_68] using squareStep _ _ _ _ e42_56 e26_56.symm e42_68 e26_68.symm
  have s3_2 : step (col 26) (col 74) + (-step (col 34) (col 74)) = step (col 26) (col 68) + (-step (col 34) (col 68)) := by
    simpa only [reverseStep _ _ e34_74, reverseStep _ _ e34_68] using squareStep _ _ _ _ e26_74 e34_74.symm e26_68 e34_68.symm
  have s3_4 : step (col 34) (col 52) + step (col 52) (col 97) = step (col 34) (col 68) + step (col 68) (col 97) := by
    exact squareStep _ _ _ _ e34_52 e52_97 e34_68 e68_97
  have s3_6 : (-step (col 92) (col 97)) + (-step (col 28) (col 92)) = (-step (col 68) (col 97)) + (-step (col 28) (col 68)) := by
    simpa only [reverseStep _ _ e92_97, reverseStep _ _ e28_92, reverseStep _ _ e68_97, reverseStep _ _ e28_68] using squareStep _ _ _ _ e92_97.symm e28_92.symm e68_97.symm e28_68.symm
  have s3_8 : step (col 28) (col 89) + (-step (col 32) (col 89)) = step (col 28) (col 68) + (-step (col 32) (col 68)) := by
    simpa only [reverseStep _ _ e32_89, reverseStep _ _ e32_68] using squareStep _ _ _ _ e28_89 e32_89.symm e28_68 e32_68.symm
  have s3_10 : step (col 32) (col 36) + (-step (col 13) (col 36)) = step (col 32) (col 68) + (-step (col 13) (col 68)) := by
    simpa only [reverseStep _ _ e13_36, reverseStep _ _ e13_68] using squareStep _ _ _ _ e32_36 e13_36.symm e32_68 e13_68.symm
  have s3_12 : step (col 13) (col 22) + step (col 22) (col 42) = step (col 13) (col 68) + (-step (col 42) (col 68)) := by
    simpa only [reverseStep _ _ e42_68] using squareStep _ _ _ _ e13_22 e22_42 e13_68 e42_68.symm
  have cancel : 2 * (step (col 3) (col 17) + step (col 17) (col 63) + (-step (col 62) (col 63)) + step (col 62) (col 84) + (-step (col 43) (col 84)) + (-step (col 41) (col 43)) + (-step (col 3) (col 41))) = 0 := by
    linear_combination s1_0 + s1_2 + s1_4 + s1_6 + s1_8 + s1_10 + s1_12 + s2_1 + s2_3 + s2_5 + s2_7 + s2_9 + s2_11 + s2_13 + s3_0 + s3_2 + s3_4 + s3_6 + s3_8 + s3_10 + s3_12
  have odd0 := oddStep (col 3) (col 17)
  have odd1 := oddStep (col 17) (col 63)
  have odd2 := oddStep (col 62) (col 63)
  have odd3 := oddStep (col 62) (col 84)
  have odd4 := oddStep (col 43) (col 84)
  have odd5 := oddStep (col 41) (col 43)
  have odd6 := oddStep (col 3) (col 41)
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block110 (col : Nat → Fin 3)
    (e0_38 : col 0 ≠ col 38)
    (e0_64 : col 0 ≠ col 64)
    (e0_93 : col 0 ≠ col 93)
    (e2_23 : col 2 ≠ col 23)
    (e2_67 : col 2 ≠ col 67)
    (e2_69 : col 2 ≠ col 69)
    (e2_79 : col 2 ≠ col 79)
    (e5_19 : col 5 ≠ col 19)
    (e5_37 : col 5 ≠ col 37)
    (e5_67 : col 5 ≠ col 67)
    (e5_79 : col 5 ≠ col 79)
    (e9_18 : col 9 ≠ col 18)
    (e9_29 : col 9 ≠ col 29)
    (e9_38 : col 9 ≠ col 38)
    (e11_27 : col 11 ≠ col 27)
    (e11_37 : col 11 ≠ col 37)
    (e11_79 : col 11 ≠ col 79)
    (e11_96 : col 11 ≠ col 96)
    (e12_38 : col 12 ≠ col 38)
    (e12_55 : col 12 ≠ col 55)
    (e12_93 : col 12 ≠ col 93)
    (e14_29 : col 14 ≠ col 29)
    (e14_38 : col 14 ≠ col 38)
    (e14_53 : col 14 ≠ col 53)
    (e18_27 : col 18 ≠ col 27)
    (e18_73 : col 18 ≠ col 73)
    (e18_77 : col 18 ≠ col 77)
    (e19_59 : col 19 ≠ col 59)
    (e19_64 : col 19 ≠ col 64)
    (e19_93 : col 19 ≠ col 93)
    (e21_38 : col 21 ≠ col 38)
    (e21_64 : col 21 ≠ col 64)
    (e21_66 : col 21 ≠ col 66)
    (e23_57 : col 23 ≠ col 57)
    (e23_73 : col 23 ≠ col 73)
    (e23_83 : col 23 ≠ col 83)
    (e25_43 : col 25 ≠ col 43)
    (e25_75 : col 25 ≠ col 75)
    (e25_78 : col 25 ≠ col 78)
    (e25_95 : col 25 ≠ col 95)
    (e27_66 : col 27 ≠ col 66)
    (e27_72 : col 27 ≠ col 72)
    (e29_57 : col 29 ≠ col 57)
    (e29_73 : col 29 ≠ col 73)
    (e37_64 : col 37 ≠ col 64)
    (e37_66 : col 37 ≠ col 66)
    (e38_70 : col 38 ≠ col 70)
    (e38_77 : col 38 ≠ col 77)
    (e43_69 : col 43 ≠ col 69)
    (e43_79 : col 43 ≠ col 79)
    (e43_96 : col 43 ≠ col 96)
    (e53_57 : col 53 ≠ col 57)
    (e53_70 : col 53 ≠ col 70)
    (e53_75 : col 53 ≠ col 75)
    (e55_70 : col 55 ≠ col 70)
    (e55_75 : col 55 ≠ col 75)
    (e55_95 : col 55 ≠ col 95)
    (e57_69 : col 57 ≠ col 69)
    (e59_67 : col 59 ≠ col 67)
    (e59_78 : col 59 ≠ col 78)
    (e59_95 : col 59 ≠ col 95)
    (e66_77 : col 66 ≠ col 77)
    (e67_83 : col 67 ≠ col 83)
    (e69_75 : col 69 ≠ col 75)
    (e72_73 : col 72 ≠ col 73)
    (e72_83 : col 72 ≠ col 83)
    (e72_96 : col 72 ≠ col 96)
    (e78_83 : col 78 ≠ col 83)
    (e78_96 : col 78 ≠ col 96)
    (e93_95 : col 93 ≠ col 95)
    : False := by
  have s1_0 : (-step (col 2) (col 79)) + step (col 2) (col 67) = (-step (col 5) (col 79)) + step (col 5) (col 67) := by
    simpa only [reverseStep _ _ e2_79, reverseStep _ _ e5_79] using squareStep _ _ _ _ e2_79.symm e2_67 e5_79.symm e5_67
  have s1_2 : step (col 67) (col 83) + (-step (col 78) (col 83)) = (-step (col 59) (col 67)) + step (col 59) (col 78) := by
    simpa only [reverseStep _ _ e78_83, reverseStep _ _ e59_67] using squareStep _ _ _ _ e67_83 e78_83.symm e59_67.symm e59_78
  have s1_4 : step (col 78) (col 96) + (-step (col 43) (col 96)) = (-step (col 25) (col 78)) + step (col 25) (col 43) := by
    simpa only [reverseStep _ _ e43_96, reverseStep _ _ e25_78] using squareStep _ _ _ _ e78_96 e43_96.symm e25_78.symm e25_43
  have s1_6 : step (col 43) (col 79) + (-step (col 2) (col 79)) = step (col 43) (col 69) + (-step (col 2) (col 69)) := by
    simpa only [reverseStep _ _ e2_79, reverseStep _ _ e2_69] using squareStep _ _ _ _ e43_79 e2_79.symm e43_69 e2_69.symm
  have s1_8 : step (col 2) (col 67) + step (col 67) (col 83) = step (col 2) (col 23) + step (col 23) (col 83) := by
    exact squareStep _ _ _ _ e2_67 e67_83 e2_23 e23_83
  have s1_10 : (-step (col 78) (col 83)) + step (col 78) (col 96) = (-step (col 72) (col 83)) + step (col 72) (col 96) := by
    simpa only [reverseStep _ _ e78_83, reverseStep _ _ e72_83] using squareStep _ _ _ _ e78_83.symm e78_96 e72_83.symm e72_96
  have s1_12 : (-step (col 43) (col 96)) + step (col 43) (col 79) = (-step (col 11) (col 96)) + step (col 11) (col 79) := by
    simpa only [reverseStep _ _ e43_96, reverseStep _ _ e11_96] using squareStep _ _ _ _ e43_96.symm e43_79 e11_96.symm e11_79
  have s2_1 : step (col 5) (col 67) + (-step (col 59) (col 67)) = step (col 5) (col 19) + step (col 19) (col 59) := by
    simpa only [reverseStep _ _ e59_67] using squareStep _ _ _ _ e5_67 e59_67.symm e5_19 e19_59
  have s2_3 : step (col 59) (col 78) + (-step (col 25) (col 78)) = step (col 59) (col 95) + (-step (col 25) (col 95)) := by
    simpa only [reverseStep _ _ e25_78, reverseStep _ _ e25_95] using squareStep _ _ _ _ e59_78 e25_78.symm e59_95 e25_95.symm
  have s2_5 : step (col 25) (col 43) + step (col 43) (col 69) = step (col 25) (col 75) + (-step (col 69) (col 75)) := by
    simpa only [reverseStep _ _ e69_75] using squareStep _ _ _ _ e25_43 e43_69 e25_75 e69_75.symm
  have s2_7 : (-step (col 2) (col 69)) + step (col 2) (col 23) = (-step (col 57) (col 69)) + (-step (col 23) (col 57)) := by
    simpa only [reverseStep _ _ e2_69, reverseStep _ _ e57_69, reverseStep _ _ e23_57] using squareStep _ _ _ _ e2_69.symm e2_23 e57_69.symm e23_57.symm
  have s2_9 : step (col 23) (col 83) + (-step (col 72) (col 83)) = step (col 23) (col 73) + (-step (col 72) (col 73)) := by
    simpa only [reverseStep _ _ e72_83, reverseStep _ _ e72_73] using squareStep _ _ _ _ e23_83 e72_83.symm e23_73 e72_73.symm
  have s2_11 : step (col 72) (col 96) + (-step (col 11) (col 96)) = (-step (col 27) (col 72)) + (-step (col 11) (col 27)) := by
    simpa only [reverseStep _ _ e11_96, reverseStep _ _ e27_72, reverseStep _ _ e11_27] using squareStep _ _ _ _ e72_96 e11_96.symm e27_72.symm e11_27.symm
  have s2_13 : step (col 11) (col 79) + (-step (col 5) (col 79)) = step (col 11) (col 37) + (-step (col 5) (col 37)) := by
    simpa only [reverseStep _ _ e5_79, reverseStep _ _ e5_37] using squareStep _ _ _ _ e11_79 e5_79.symm e11_37 e5_37.symm
  have s3_0 : (-step (col 5) (col 37)) + step (col 5) (col 19) = step (col 37) (col 64) + (-step (col 19) (col 64)) := by
    simpa only [reverseStep _ _ e5_37, reverseStep _ _ e19_64] using squareStep _ _ _ _ e5_37.symm e5_19 e37_64 e19_64.symm
  have s3_2 : step (col 19) (col 59) + step (col 59) (col 95) = step (col 19) (col 93) + step (col 93) (col 95) := by
    exact squareStep _ _ _ _ e19_59 e59_95 e19_93 e93_95
  have s3_4 : (-step (col 25) (col 95)) + step (col 25) (col 75) = (-step (col 55) (col 95)) + step (col 55) (col 75) := by
    simpa only [reverseStep _ _ e25_95, reverseStep _ _ e55_95] using squareStep _ _ _ _ e25_95.symm e25_75 e55_95.symm e55_75
  have s3_6 : (-step (col 69) (col 75)) + (-step (col 57) (col 69)) = (-step (col 53) (col 75)) + step (col 53) (col 57) := by
    simpa only [reverseStep _ _ e69_75, reverseStep _ _ e57_69, reverseStep _ _ e53_75] using squareStep _ _ _ _ e69_75.symm e57_69.symm e53_75.symm e53_57
  have s3_8 : (-step (col 23) (col 57)) + step (col 23) (col 73) = (-step (col 29) (col 57)) + step (col 29) (col 73) := by
    simpa only [reverseStep _ _ e23_57, reverseStep _ _ e29_57] using squareStep _ _ _ _ e23_57.symm e23_73 e29_57.symm e29_73
  have s3_10 : (-step (col 72) (col 73)) + (-step (col 27) (col 72)) = (-step (col 18) (col 73)) + step (col 18) (col 27) := by
    simpa only [reverseStep _ _ e72_73, reverseStep _ _ e27_72, reverseStep _ _ e18_73] using squareStep _ _ _ _ e72_73.symm e27_72.symm e18_73.symm e18_27
  have s3_12 : (-step (col 11) (col 27)) + step (col 11) (col 37) = step (col 27) (col 66) + (-step (col 37) (col 66)) := by
    simpa only [reverseStep _ _ e11_27, reverseStep _ _ e37_66] using squareStep _ _ _ _ e11_27.symm e11_37 e27_66 e37_66.symm
  have s4_1 : (-step (col 19) (col 64)) + step (col 19) (col 93) = (-step (col 0) (col 64)) + step (col 0) (col 93) := by
    simpa only [reverseStep _ _ e19_64, reverseStep _ _ e0_64] using squareStep _ _ _ _ e19_64.symm e19_93 e0_64.symm e0_93
  have s4_3 : step (col 93) (col 95) + (-step (col 55) (col 95)) = (-step (col 12) (col 93)) + step (col 12) (col 55) := by
    simpa only [reverseStep _ _ e55_95, reverseStep _ _ e12_93] using squareStep _ _ _ _ e93_95 e55_95.symm e12_93.symm e12_55
  have s4_5 : step (col 55) (col 75) + (-step (col 53) (col 75)) = step (col 55) (col 70) + (-step (col 53) (col 70)) := by
    simpa only [reverseStep _ _ e53_75, reverseStep _ _ e53_70] using squareStep _ _ _ _ e55_75 e53_75.symm e55_70 e53_70.symm
  have s4_7 : step (col 53) (col 57) + (-step (col 29) (col 57)) = (-step (col 14) (col 53)) + step (col 14) (col 29) := by
    simpa only [reverseStep _ _ e29_57, reverseStep _ _ e14_53] using squareStep _ _ _ _ e53_57 e29_57.symm e14_53.symm e14_29
  have s4_9 : step (col 29) (col 73) + (-step (col 18) (col 73)) = (-step (col 9) (col 29)) + step (col 9) (col 18) := by
    simpa only [reverseStep _ _ e18_73, reverseStep _ _ e9_29] using squareStep _ _ _ _ e29_73 e18_73.symm e9_29.symm e9_18
  have s4_11 : step (col 18) (col 27) + step (col 27) (col 66) = step (col 18) (col 77) + (-step (col 66) (col 77)) := by
    simpa only [reverseStep _ _ e66_77] using squareStep _ _ _ _ e18_27 e27_66 e18_77 e66_77.symm
  have s4_13 : (-step (col 37) (col 66)) + step (col 37) (col 64) = (-step (col 21) (col 66)) + step (col 21) (col 64) := by
    simpa only [reverseStep _ _ e37_66, reverseStep _ _ e21_66] using squareStep _ _ _ _ e37_66.symm e37_64 e21_66.symm e21_64
  have s5_0 : step (col 21) (col 64) + (-step (col 0) (col 64)) = step (col 21) (col 38) + (-step (col 0) (col 38)) := by
    simpa only [reverseStep _ _ e0_64, reverseStep _ _ e0_38] using squareStep _ _ _ _ e21_64 e0_64.symm e21_38 e0_38.symm
  have s5_2 : step (col 0) (col 93) + (-step (col 12) (col 93)) = step (col 0) (col 38) + (-step (col 12) (col 38)) := by
    simpa only [reverseStep _ _ e12_93, reverseStep _ _ e12_38] using squareStep _ _ _ _ e0_93 e12_93.symm e0_38 e12_38.symm
  have s5_4 : step (col 12) (col 55) + step (col 55) (col 70) = step (col 12) (col 38) + step (col 38) (col 70) := by
    exact squareStep _ _ _ _ e12_55 e55_70 e12_38 e38_70
  have s5_6 : (-step (col 53) (col 70)) + (-step (col 14) (col 53)) = (-step (col 38) (col 70)) + (-step (col 14) (col 38)) := by
    simpa only [reverseStep _ _ e53_70, reverseStep _ _ e14_53, reverseStep _ _ e38_70, reverseStep _ _ e14_38] using squareStep _ _ _ _ e53_70.symm e14_53.symm e38_70.symm e14_38.symm
  have s5_8 : step (col 14) (col 29) + (-step (col 9) (col 29)) = step (col 14) (col 38) + (-step (col 9) (col 38)) := by
    simpa only [reverseStep _ _ e9_29, reverseStep _ _ e9_38] using squareStep _ _ _ _ e14_29 e9_29.symm e14_38 e9_38.symm
  have s5_10 : step (col 9) (col 18) + step (col 18) (col 77) = step (col 9) (col 38) + step (col 38) (col 77) := by
    exact squareStep _ _ _ _ e9_18 e18_77 e9_38 e38_77
  have s5_12 : (-step (col 66) (col 77)) + (-step (col 21) (col 66)) = (-step (col 38) (col 77)) + (-step (col 21) (col 38)) := by
    simpa only [reverseStep _ _ e66_77, reverseStep _ _ e21_66, reverseStep _ _ e38_77, reverseStep _ _ e21_38] using squareStep _ _ _ _ e66_77.symm e21_66.symm e38_77.symm e21_38.symm
  have cancel : 2 * (step (col 2) (col 67) + step (col 67) (col 83) + (-step (col 78) (col 83)) + step (col 78) (col 96) + (-step (col 43) (col 96)) + step (col 43) (col 79) + (-step (col 2) (col 79))) = 0 := by
    linear_combination s1_0 + s1_2 + s1_4 + s1_6 + s1_8 + s1_10 + s1_12 + s2_1 + s2_3 + s2_5 + s2_7 + s2_9 + s2_11 + s2_13 + s3_0 + s3_2 + s3_4 + s3_6 + s3_8 + s3_10 + s3_12 + s4_1 + s4_3 + s4_5 + s4_7 + s4_9 + s4_11 + s4_13 + s5_0 + s5_2 + s5_4 + s5_6 + s5_8 + s5_10 + s5_12
  have odd0 := oddStep (col 2) (col 67)
  have odd1 := oddStep (col 67) (col 83)
  have odd2 := oddStep (col 78) (col 83)
  have odd3 := oddStep (col 78) (col 96)
  have odd4 := oddStep (col 43) (col 96)
  have odd5 := oddStep (col 43) (col 79)
  have odd6 := oddStep (col 2) (col 79)
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block111 (col : Nat → Fin 3)
    (e1_54 : col 1 ≠ col 54)
    (e1_76 : col 1 ≠ col 76)
    (e1_83 : col 1 ≠ col 83)
    (e4_6 : col 4 ≠ col 6)
    (e4_51 : col 4 ≠ col 51)
    (e4_65 : col 4 ≠ col 65)
    (e4_85 : col 4 ≠ col 85)
    (e6_24 : col 6 ≠ col 24)
    (e6_58 : col 6 ≠ col 58)
    (e6_86 : col 6 ≠ col 86)
    (e7_10 : col 7 ≠ col 10)
    (e7_47 : col 7 ≠ col 47)
    (e7_51 : col 7 ≠ col 51)
    (e7_85 : col 7 ≠ col 85)
    (e8_54 : col 8 ≠ col 54)
    (e8_71 : col 8 ≠ col 71)
    (e8_76 : col 8 ≠ col 76)
    (e8_94 : col 8 ≠ col 94)
    (e10_54 : col 10 ≠ col 54)
    (e10_91 : col 10 ≠ col 91)
    (e10_94 : col 10 ≠ col 94)
    (e15_31 : col 15 ≠ col 31)
    (e15_80 : col 15 ≠ col 80)
    (e15_83 : col 15 ≠ col 83)
    (e16_20 : col 16 ≠ col 20)
    (e16_31 : col 16 ≠ col 31)
    (e16_35 : col 16 ≠ col 35)
    (e16_61 : col 16 ≠ col 61)
    (e20_48 : col 20 ≠ col 48)
    (e20_49 : col 20 ≠ col 49)
    (e20_58 : col 20 ≠ col 58)
    (e24_40 : col 24 ≠ col 40)
    (e24_50 : col 24 ≠ col 50)
    (e24_51 : col 24 ≠ col 51)
    (e30_35 : col 30 ≠ col 35)
    (e30_61 : col 30 ≠ col 61)
    (e30_71 : col 30 ≠ col 71)
    (e30_76 : col 30 ≠ col 76)
    (e31_48 : col 31 ≠ col 48)
    (e31_60 : col 31 ≠ col 60)
    (e33_44 : col 33 ≠ col 44)
    (e33_80 : col 33 ≠ col 80)
    (e33_83 : col 33 ≠ col 83)
    (e35_60 : col 35 ≠ col 60)
    (e35_90 : col 35 ≠ col 90)
    (e39_40 : col 39 ≠ col 40)
    (e39_49 : col 39 ≠ col 49)
    (e39_50 : col 39 ≠ col 50)
    (e39_82 : col 39 ≠ col 82)
    (e40_45 : col 40 ≠ col 45)
    (e40_88 : col 40 ≠ col 88)
    (e44_47 : col 44 ≠ col 47)
    (e44_87 : col 44 ≠ col 87)
    (e44_98 : col 44 ≠ col 98)
    (e45_48 : col 45 ≠ col 48)
    (e45_49 : col 45 ≠ col 49)
    (e45_98 : col 45 ≠ col 98)
    (e46_54 : col 46 ≠ col 54)
    (e46_83 : col 46 ≠ col 83)
    (e46_91 : col 46 ≠ col 91)
    (e47_88 : col 47 ≠ col 88)
    (e47_91 : col 47 ≠ col 91)
    (e48_80 : col 48 ≠ col 80)
    (e49_65 : col 49 ≠ col 65)
    (e50_81 : col 50 ≠ col 81)
    (e50_86 : col 50 ≠ col 86)
    (e51_88 : col 51 ≠ col 88)
    (e58_61 : col 58 ≠ col 61)
    (e58_65 : col 58 ≠ col 65)
    (e60_83 : col 60 ≠ col 83)
    (e61_86 : col 61 ≠ col 86)
    (e65_82 : col 65 ≠ col 82)
    (e71_81 : col 71 ≠ col 81)
    (e71_86 : col 71 ≠ col 86)
    (e76_90 : col 76 ≠ col 90)
    (e80_98 : col 80 ≠ col 98)
    (e81_82 : col 81 ≠ col 82)
    (e81_94 : col 81 ≠ col 94)
    (e82_85 : col 82 ≠ col 85)
    (e83_87 : col 83 ≠ col 87)
    (e83_90 : col 83 ≠ col 90)
    (e85_94 : col 85 ≠ col 94)
    (e87_91 : col 87 ≠ col 91)
    (e88_98 : col 88 ≠ col 98)
    : False := by
  have s1_0 : (-step (col 4) (col 65)) + step (col 4) (col 6) = (-step (col 58) (col 65)) + (-step (col 6) (col 58)) := by
    simpa only [reverseStep _ _ e4_65, reverseStep _ _ e58_65, reverseStep _ _ e6_58] using squareStep _ _ _ _ e4_65.symm e4_6 e58_65.symm e6_58.symm
  have s1_2 : step (col 6) (col 24) + step (col 24) (col 50) = step (col 6) (col 86) + (-step (col 50) (col 86)) := by
    simpa only [reverseStep _ _ e50_86] using squareStep _ _ _ _ e6_24 e24_50 e6_86 e50_86.symm
  have s1_4 : (-step (col 39) (col 50)) + step (col 39) (col 82) = step (col 50) (col 81) + step (col 81) (col 82) := by
    simpa only [reverseStep _ _ e39_50] using squareStep _ _ _ _ e39_50.symm e39_82 e50_81 e81_82
  have s1_6 : (-step (col 65) (col 82)) + (-step (col 4) (col 65)) = step (col 82) (col 85) + (-step (col 4) (col 85)) := by
    simpa only [reverseStep _ _ e65_82, reverseStep _ _ e4_65, reverseStep _ _ e4_85] using squareStep _ _ _ _ e65_82.symm e4_65.symm e82_85 e4_85.symm
  have s1_8 : step (col 4) (col 6) + step (col 6) (col 24) = step (col 4) (col 51) + (-step (col 24) (col 51)) := by
    simpa only [reverseStep _ _ e24_51] using squareStep _ _ _ _ e4_6 e6_24 e4_51 e24_51.symm
  have s1_10 : step (col 24) (col 50) + (-step (col 39) (col 50)) = step (col 24) (col 40) + (-step (col 39) (col 40)) := by
    simpa only [reverseStep _ _ e39_50, reverseStep _ _ e39_40] using squareStep _ _ _ _ e24_50 e39_50.symm e24_40 e39_40.symm
  have s1_12 : step (col 39) (col 82) + (-step (col 65) (col 82)) = step (col 39) (col 49) + step (col 49) (col 65) := by
    simpa only [reverseStep _ _ e65_82] using squareStep _ _ _ _ e39_82 e65_82.symm e39_49 e49_65
  have s2_1 : (-step (col 6) (col 58)) + step (col 6) (col 86) = step (col 58) (col 61) + step (col 61) (col 86) := by
    simpa only [reverseStep _ _ e6_58] using squareStep _ _ _ _ e6_58.symm e6_86 e58_61 e61_86
  have s2_3 : (-step (col 50) (col 86)) + step (col 50) (col 81) = (-step (col 71) (col 86)) + step (col 71) (col 81) := by
    simpa only [reverseStep _ _ e50_86, reverseStep _ _ e71_86] using squareStep _ _ _ _ e50_86.symm e50_81 e71_86.symm e71_81
  have s2_5 : step (col 81) (col 82) + step (col 82) (col 85) = step (col 81) (col 94) + (-step (col 85) (col 94)) := by
    simpa only [reverseStep _ _ e85_94] using squareStep _ _ _ _ e81_82 e82_85 e81_94 e85_94.symm
  have s2_7 : (-step (col 4) (col 85)) + step (col 4) (col 51) = (-step (col 7) (col 85)) + step (col 7) (col 51) := by
    simpa only [reverseStep _ _ e4_85, reverseStep _ _ e7_85] using squareStep _ _ _ _ e4_85.symm e4_51 e7_85.symm e7_51
  have s2_9 : (-step (col 24) (col 51)) + step (col 24) (col 40) = step (col 51) (col 88) + (-step (col 40) (col 88)) := by
    simpa only [reverseStep _ _ e24_51, reverseStep _ _ e40_88] using squareStep _ _ _ _ e24_51.symm e24_40 e51_88 e40_88.symm
  have s2_11 : (-step (col 39) (col 40)) + step (col 39) (col 49) = step (col 40) (col 45) + step (col 45) (col 49) := by
    simpa only [reverseStep _ _ e39_40] using squareStep _ _ _ _ e39_40.symm e39_49 e40_45 e45_49
  have s2_13 : step (col 49) (col 65) + (-step (col 58) (col 65)) = (-step (col 20) (col 49)) + step (col 20) (col 58) := by
    simpa only [reverseStep _ _ e58_65, reverseStep _ _ e20_49] using squareStep _ _ _ _ e49_65 e58_65.symm e20_49.symm e20_58
  have s3_0 : step (col 20) (col 58) + step (col 58) (col 61) = (-step (col 16) (col 20)) + step (col 16) (col 61) := by
    simpa only [reverseStep _ _ e16_20] using squareStep _ _ _ _ e20_58 e58_61 e16_20.symm e16_61
  have s3_2 : step (col 61) (col 86) + (-step (col 71) (col 86)) = (-step (col 30) (col 61)) + step (col 30) (col 71) := by
    simpa only [reverseStep _ _ e71_86, reverseStep _ _ e30_61] using squareStep _ _ _ _ e61_86 e71_86.symm e30_61.symm e30_71
  have s3_4 : step (col 71) (col 81) + step (col 81) (col 94) = (-step (col 8) (col 71)) + step (col 8) (col 94) := by
    simpa only [reverseStep _ _ e8_71] using squareStep _ _ _ _ e71_81 e81_94 e8_71.symm e8_94
  have s3_6 : (-step (col 85) (col 94)) + (-step (col 7) (col 85)) = (-step (col 10) (col 94)) + (-step (col 7) (col 10)) := by
    simpa only [reverseStep _ _ e85_94, reverseStep _ _ e7_85, reverseStep _ _ e10_94, reverseStep _ _ e7_10] using squareStep _ _ _ _ e85_94.symm e7_85.symm e10_94.symm e7_10.symm
  have s3_8 : step (col 7) (col 51) + step (col 51) (col 88) = step (col 7) (col 47) + step (col 47) (col 88) := by
    exact squareStep _ _ _ _ e7_51 e51_88 e7_47 e47_88
  have s3_10 : (-step (col 40) (col 88)) + step (col 40) (col 45) = step (col 88) (col 98) + (-step (col 45) (col 98)) := by
    simpa only [reverseStep _ _ e40_88, reverseStep _ _ e45_98] using squareStep _ _ _ _ e40_88.symm e40_45 e88_98 e45_98.symm
  have s3_12 : step (col 45) (col 49) + (-step (col 20) (col 49)) = step (col 45) (col 48) + (-step (col 20) (col 48)) := by
    simpa only [reverseStep _ _ e20_49, reverseStep _ _ e20_48] using squareStep _ _ _ _ e45_49 e20_49.symm e45_48 e20_48.symm
  have s4_1 : step (col 16) (col 61) + (-step (col 30) (col 61)) = step (col 16) (col 35) + (-step (col 30) (col 35)) := by
    simpa only [reverseStep _ _ e30_61, reverseStep _ _ e30_35] using squareStep _ _ _ _ e16_61 e30_61.symm e16_35 e30_35.symm
  have s4_3 : step (col 30) (col 71) + (-step (col 8) (col 71)) = step (col 30) (col 76) + (-step (col 8) (col 76)) := by
    simpa only [reverseStep _ _ e8_71, reverseStep _ _ e8_76] using squareStep _ _ _ _ e30_71 e8_71.symm e30_76 e8_76.symm
  have s4_5 : step (col 8) (col 94) + (-step (col 10) (col 94)) = step (col 8) (col 54) + (-step (col 10) (col 54)) := by
    simpa only [reverseStep _ _ e10_94, reverseStep _ _ e10_54] using squareStep _ _ _ _ e8_94 e10_94.symm e8_54 e10_54.symm
  have s4_7 : (-step (col 7) (col 10)) + step (col 7) (col 47) = step (col 10) (col 91) + (-step (col 47) (col 91)) := by
    simpa only [reverseStep _ _ e7_10, reverseStep _ _ e47_91] using squareStep _ _ _ _ e7_10.symm e7_47 e10_91 e47_91.symm
  have s4_9 : step (col 47) (col 88) + step (col 88) (col 98) = (-step (col 44) (col 47)) + step (col 44) (col 98) := by
    simpa only [reverseStep _ _ e44_47] using squareStep _ _ _ _ e47_88 e88_98 e44_47.symm e44_98
  have s4_11 : (-step (col 45) (col 98)) + step (col 45) (col 48) = (-step (col 80) (col 98)) + (-step (col 48) (col 80)) := by
    simpa only [reverseStep _ _ e45_98, reverseStep _ _ e80_98, reverseStep _ _ e48_80] using squareStep _ _ _ _ e45_98.symm e45_48 e80_98.symm e48_80.symm
  have s4_13 : (-step (col 20) (col 48)) + (-step (col 16) (col 20)) = (-step (col 31) (col 48)) + (-step (col 16) (col 31)) := by
    simpa only [reverseStep _ _ e20_48, reverseStep _ _ e16_20, reverseStep _ _ e31_48, reverseStep _ _ e16_31] using squareStep _ _ _ _ e20_48.symm e16_20.symm e31_48.symm e16_31.symm
  have s5_0 : (-step (col 16) (col 31)) + step (col 16) (col 35) = step (col 31) (col 60) + (-step (col 35) (col 60)) := by
    simpa only [reverseStep _ _ e16_31, reverseStep _ _ e35_60] using squareStep _ _ _ _ e16_31.symm e16_35 e31_60 e35_60.symm
  have s5_2 : (-step (col 30) (col 35)) + step (col 30) (col 76) = step (col 35) (col 90) + (-step (col 76) (col 90)) := by
    simpa only [reverseStep _ _ e30_35, reverseStep _ _ e76_90] using squareStep _ _ _ _ e30_35.symm e30_76 e35_90 e76_90.symm
  have s5_4 : (-step (col 8) (col 76)) + step (col 8) (col 54) = (-step (col 1) (col 76)) + step (col 1) (col 54) := by
    simpa only [reverseStep _ _ e8_76, reverseStep _ _ e1_76] using squareStep _ _ _ _ e8_76.symm e8_54 e1_76.symm e1_54
  have s5_6 : (-step (col 10) (col 54)) + step (col 10) (col 91) = (-step (col 46) (col 54)) + step (col 46) (col 91) := by
    simpa only [reverseStep _ _ e10_54, reverseStep _ _ e46_54] using squareStep _ _ _ _ e10_54.symm e10_91 e46_54.symm e46_91
  have s5_8 : (-step (col 47) (col 91)) + (-step (col 44) (col 47)) = (-step (col 87) (col 91)) + (-step (col 44) (col 87)) := by
    simpa only [reverseStep _ _ e47_91, reverseStep _ _ e44_47, reverseStep _ _ e87_91, reverseStep _ _ e44_87] using squareStep _ _ _ _ e47_91.symm e44_47.symm e87_91.symm e44_87.symm
  have s5_10 : step (col 44) (col 98) + (-step (col 80) (col 98)) = (-step (col 33) (col 44)) + step (col 33) (col 80) := by
    simpa only [reverseStep _ _ e80_98, reverseStep _ _ e33_44] using squareStep _ _ _ _ e44_98 e80_98.symm e33_44.symm e33_80
  have s5_12 : (-step (col 48) (col 80)) + (-step (col 31) (col 48)) = (-step (col 15) (col 80)) + step (col 15) (col 31) := by
    simpa only [reverseStep _ _ e48_80, reverseStep _ _ e31_48, reverseStep _ _ e15_80] using squareStep _ _ _ _ e48_80.symm e31_48.symm e15_80.symm e15_31
  have s6_1 : (-step (col 35) (col 60)) + step (col 35) (col 90) = step (col 60) (col 83) + step (col 83) (col 90) := by
    simpa only [reverseStep _ _ e35_60] using squareStep _ _ _ _ e35_60.symm e35_90 e60_83 e83_90
  have s6_3 : (-step (col 76) (col 90)) + (-step (col 1) (col 76)) = (-step (col 83) (col 90)) + (-step (col 1) (col 83)) := by
    simpa only [reverseStep _ _ e76_90, reverseStep _ _ e1_76, reverseStep _ _ e83_90, reverseStep _ _ e1_83] using squareStep _ _ _ _ e76_90.symm e1_76.symm e83_90.symm e1_83.symm
  have s6_5 : step (col 1) (col 54) + (-step (col 46) (col 54)) = step (col 1) (col 83) + (-step (col 46) (col 83)) := by
    simpa only [reverseStep _ _ e46_54, reverseStep _ _ e46_83] using squareStep _ _ _ _ e1_54 e46_54.symm e1_83 e46_83.symm
  have s6_7 : step (col 46) (col 91) + (-step (col 87) (col 91)) = step (col 46) (col 83) + step (col 83) (col 87) := by
    simpa only [reverseStep _ _ e87_91] using squareStep _ _ _ _ e46_91 e87_91.symm e46_83 e83_87
  have s6_9 : (-step (col 44) (col 87)) + (-step (col 33) (col 44)) = (-step (col 83) (col 87)) + (-step (col 33) (col 83)) := by
    simpa only [reverseStep _ _ e44_87, reverseStep _ _ e33_44, reverseStep _ _ e83_87, reverseStep _ _ e33_83] using squareStep _ _ _ _ e44_87.symm e33_44.symm e83_87.symm e33_83.symm
  have s6_11 : step (col 33) (col 80) + (-step (col 15) (col 80)) = step (col 33) (col 83) + (-step (col 15) (col 83)) := by
    simpa only [reverseStep _ _ e15_80, reverseStep _ _ e15_83] using squareStep _ _ _ _ e33_80 e15_80.symm e33_83 e15_83.symm
  have s6_13 : step (col 15) (col 31) + step (col 31) (col 60) = step (col 15) (col 83) + (-step (col 60) (col 83)) := by
    simpa only [reverseStep _ _ e60_83] using squareStep _ _ _ _ e15_31 e31_60 e15_83 e60_83.symm
  have cancel : 2 * (step (col 4) (col 6) + step (col 6) (col 24) + step (col 24) (col 50) + (-step (col 39) (col 50)) + step (col 39) (col 82) + (-step (col 65) (col 82)) + (-step (col 4) (col 65))) = 0 := by
    linear_combination s1_0 + s1_2 + s1_4 + s1_6 + s1_8 + s1_10 + s1_12 + s2_1 + s2_3 + s2_5 + s2_7 + s2_9 + s2_11 + s2_13 + s3_0 + s3_2 + s3_4 + s3_6 + s3_8 + s3_10 + s3_12 + s4_1 + s4_3 + s4_5 + s4_7 + s4_9 + s4_11 + s4_13 + s5_0 + s5_2 + s5_4 + s5_6 + s5_8 + s5_10 + s5_12 + s6_1 + s6_3 + s6_5 + s6_7 + s6_9 + s6_11 + s6_13
  have odd0 := oddStep (col 4) (col 6)
  have odd1 := oddStep (col 6) (col 24)
  have odd2 := oddStep (col 24) (col 50)
  have odd3 := oddStep (col 39) (col 50)
  have odd4 := oddStep (col 39) (col 82)
  have odd5 := oddStep (col 65) (col 82)
  have odd6 := oddStep (col 4) (col 65)
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block11 (col : Nat → Fin 3)
    (e0_38 : col 0 ≠ col 38)
    (e0_64 : col 0 ≠ col 64)
    (e0_93 : col 0 ≠ col 93)
    (e1_54 : col 1 ≠ col 54)
    (e1_76 : col 1 ≠ col 76)
    (e1_83 : col 1 ≠ col 83)
    (e2_23 : col 2 ≠ col 23)
    (e2_67 : col 2 ≠ col 67)
    (e2_69 : col 2 ≠ col 69)
    (e2_79 : col 2 ≠ col 79)
    (e4_6 : col 4 ≠ col 6)
    (e4_51 : col 4 ≠ col 51)
    (e4_65 : col 4 ≠ col 65)
    (e4_85 : col 4 ≠ col 85)
    (e5_19 : col 5 ≠ col 19)
    (e5_37 : col 5 ≠ col 37)
    (e5_67 : col 5 ≠ col 67)
    (e5_79 : col 5 ≠ col 79)
    (e6_24 : col 6 ≠ col 24)
    (e6_58 : col 6 ≠ col 58)
    (e6_86 : col 6 ≠ col 86)
    (e7_10 : col 7 ≠ col 10)
    (e7_47 : col 7 ≠ col 47)
    (e7_51 : col 7 ≠ col 51)
    (e7_85 : col 7 ≠ col 85)
    (e8_54 : col 8 ≠ col 54)
    (e8_71 : col 8 ≠ col 71)
    (e8_76 : col 8 ≠ col 76)
    (e8_94 : col 8 ≠ col 94)
    (e9_18 : col 9 ≠ col 18)
    (e9_29 : col 9 ≠ col 29)
    (e9_38 : col 9 ≠ col 38)
    (e10_54 : col 10 ≠ col 54)
    (e10_91 : col 10 ≠ col 91)
    (e10_94 : col 10 ≠ col 94)
    (e11_27 : col 11 ≠ col 27)
    (e11_37 : col 11 ≠ col 37)
    (e11_79 : col 11 ≠ col 79)
    (e11_96 : col 11 ≠ col 96)
    (e12_38 : col 12 ≠ col 38)
    (e12_55 : col 12 ≠ col 55)
    (e12_93 : col 12 ≠ col 93)
    (e14_29 : col 14 ≠ col 29)
    (e14_38 : col 14 ≠ col 38)
    (e14_53 : col 14 ≠ col 53)
    (e15_31 : col 15 ≠ col 31)
    (e15_80 : col 15 ≠ col 80)
    (e15_83 : col 15 ≠ col 83)
    (e16_20 : col 16 ≠ col 20)
    (e16_31 : col 16 ≠ col 31)
    (e16_35 : col 16 ≠ col 35)
    (e16_61 : col 16 ≠ col 61)
    (e18_27 : col 18 ≠ col 27)
    (e18_73 : col 18 ≠ col 73)
    (e18_77 : col 18 ≠ col 77)
    (e19_59 : col 19 ≠ col 59)
    (e19_64 : col 19 ≠ col 64)
    (e19_93 : col 19 ≠ col 93)
    (e20_48 : col 20 ≠ col 48)
    (e20_49 : col 20 ≠ col 49)
    (e20_58 : col 20 ≠ col 58)
    (e21_38 : col 21 ≠ col 38)
    (e21_64 : col 21 ≠ col 64)
    (e21_66 : col 21 ≠ col 66)
    (e23_33 : col 23 ≠ col 33)
    (e23_57 : col 23 ≠ col 57)
    (e23_73 : col 23 ≠ col 73)
    (e24_40 : col 24 ≠ col 40)
    (e24_50 : col 24 ≠ col 50)
    (e24_51 : col 24 ≠ col 51)
    (e25_43 : col 25 ≠ col 43)
    (e25_75 : col 25 ≠ col 75)
    (e25_78 : col 25 ≠ col 78)
    (e25_95 : col 25 ≠ col 95)
    (e27_66 : col 27 ≠ col 66)
    (e27_72 : col 27 ≠ col 72)
    (e29_57 : col 29 ≠ col 57)
    (e29_73 : col 29 ≠ col 73)
    (e30_35 : col 30 ≠ col 35)
    (e30_61 : col 30 ≠ col 61)
    (e30_71 : col 30 ≠ col 71)
    (e30_76 : col 30 ≠ col 76)
    (e31_48 : col 31 ≠ col 48)
    (e31_60 : col 31 ≠ col 60)
    (e33_44 : col 33 ≠ col 44)
    (e33_80 : col 33 ≠ col 80)
    (e35_60 : col 35 ≠ col 60)
    (e35_90 : col 35 ≠ col 90)
    (e37_64 : col 37 ≠ col 64)
    (e37_66 : col 37 ≠ col 66)
    (e38_70 : col 38 ≠ col 70)
    (e38_77 : col 38 ≠ col 77)
    (e39_40 : col 39 ≠ col 40)
    (e39_49 : col 39 ≠ col 49)
    (e39_50 : col 39 ≠ col 50)
    (e39_82 : col 39 ≠ col 82)
    (e40_45 : col 40 ≠ col 45)
    (e40_88 : col 40 ≠ col 88)
    (e43_69 : col 43 ≠ col 69)
    (e43_79 : col 43 ≠ col 79)
    (e43_96 : col 43 ≠ col 96)
    (e44_47 : col 44 ≠ col 47)
    (e44_87 : col 44 ≠ col 87)
    (e44_98 : col 44 ≠ col 98)
    (e45_48 : col 45 ≠ col 48)
    (e45_49 : col 45 ≠ col 49)
    (e45_98 : col 45 ≠ col 98)
    (e46_54 : col 46 ≠ col 54)
    (e46_83 : col 46 ≠ col 83)
    (e46_91 : col 46 ≠ col 91)
    (e47_88 : col 47 ≠ col 88)
    (e47_91 : col 47 ≠ col 91)
    (e48_80 : col 48 ≠ col 80)
    (e49_65 : col 49 ≠ col 65)
    (e50_81 : col 50 ≠ col 81)
    (e50_86 : col 50 ≠ col 86)
    (e51_88 : col 51 ≠ col 88)
    (e53_57 : col 53 ≠ col 57)
    (e53_70 : col 53 ≠ col 70)
    (e53_75 : col 53 ≠ col 75)
    (e55_70 : col 55 ≠ col 70)
    (e55_75 : col 55 ≠ col 75)
    (e55_95 : col 55 ≠ col 95)
    (e57_69 : col 57 ≠ col 69)
    (e58_61 : col 58 ≠ col 61)
    (e58_65 : col 58 ≠ col 65)
    (e59_67 : col 59 ≠ col 67)
    (e59_78 : col 59 ≠ col 78)
    (e59_95 : col 59 ≠ col 95)
    (e60_83 : col 60 ≠ col 83)
    (e61_86 : col 61 ≠ col 86)
    (e65_82 : col 65 ≠ col 82)
    (e66_77 : col 66 ≠ col 77)
    (e67_83 : col 67 ≠ col 83)
    (e69_75 : col 69 ≠ col 75)
    (e71_81 : col 71 ≠ col 81)
    (e71_86 : col 71 ≠ col 86)
    (e72_73 : col 72 ≠ col 73)
    (e72_83 : col 72 ≠ col 83)
    (e72_96 : col 72 ≠ col 96)
    (e76_90 : col 76 ≠ col 90)
    (e78_83 : col 78 ≠ col 83)
    (e78_96 : col 78 ≠ col 96)
    (e80_98 : col 80 ≠ col 98)
    (e81_82 : col 81 ≠ col 82)
    (e81_94 : col 81 ≠ col 94)
    (e82_85 : col 82 ≠ col 85)
    (e83_87 : col 83 ≠ col 87)
    (e83_90 : col 83 ≠ col 90)
    (e85_94 : col 85 ≠ col 94)
    (e87_91 : col 87 ≠ col 91)
    (e88_98 : col 88 ≠ col 98)
    (e93_95 : col 93 ≠ col 95)
    : False := by
  have eq23 : col 23 = col 83 := by
    by_contra e23_83
    exact block110 col e0_38 e0_64 e0_93 e2_23 e2_67 e2_69 e2_79 e5_19 e5_37 e5_67 e5_79 e9_18 e9_29 e9_38 e11_27 e11_37 e11_79 e11_96 e12_38 e12_55 e12_93 e14_29 e14_38 e14_53 e18_27 e18_73 e18_77 e19_59 e19_64 e19_93 e21_38 e21_64 e21_66 e23_57 e23_73 e23_83 e25_43 e25_75 e25_78 e25_95 e27_66 e27_72 e29_57 e29_73 e37_64 e37_66 e38_70 e38_77 e43_69 e43_79 e43_96 e53_57 e53_70 e53_75 e55_70 e55_75 e55_95 e57_69 e59_67 e59_78 e59_95 e66_77 e67_83 e69_75 e72_73 e72_83 e72_96 e78_83 e78_96 e93_95
  have eq33 : col 33 = col 83 := by
    by_contra e33_83
    exact block111 col e1_54 e1_76 e1_83 e4_6 e4_51 e4_65 e4_85 e6_24 e6_58 e6_86 e7_10 e7_47 e7_51 e7_85 e8_54 e8_71 e8_76 e8_94 e10_54 e10_91 e10_94 e15_31 e15_80 e15_83 e16_20 e16_31 e16_35 e16_61 e20_48 e20_49 e20_58 e24_40 e24_50 e24_51 e30_35 e30_61 e30_71 e30_76 e31_48 e31_60 e33_44 e33_80 e33_83 e35_60 e35_90 e39_40 e39_49 e39_50 e39_82 e40_45 e40_88 e44_47 e44_87 e44_98 e45_48 e45_49 e45_98 e46_54 e46_83 e46_91 e47_88 e47_91 e48_80 e49_65 e50_81 e50_86 e51_88 e58_61 e58_65 e60_83 e61_86 e65_82 e71_81 e71_86 e76_90 e80_98 e81_82 e81_94 e82_85 e83_87 e83_90 e85_94 e87_91 e88_98
  exact e23_33 (eq23.trans eq33.symm)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private theorem block1 (col : Nat → Fin 3)
    (e0_38 : col 0 ≠ col 38)
    (e0_64 : col 0 ≠ col 64)
    (e0_93 : col 0 ≠ col 93)
    (e1_54 : col 1 ≠ col 54)
    (e1_76 : col 1 ≠ col 76)
    (e1_83 : col 1 ≠ col 83)
    (e2_23 : col 2 ≠ col 23)
    (e2_67 : col 2 ≠ col 67)
    (e2_69 : col 2 ≠ col 69)
    (e2_79 : col 2 ≠ col 79)
    (e3_17 : col 3 ≠ col 17)
    (e3_41 : col 3 ≠ col 41)
    (e3_89 : col 3 ≠ col 89)
    (e3_92 : col 3 ≠ col 92)
    (e4_6 : col 4 ≠ col 6)
    (e4_51 : col 4 ≠ col 51)
    (e4_65 : col 4 ≠ col 65)
    (e4_85 : col 4 ≠ col 85)
    (e5_19 : col 5 ≠ col 19)
    (e5_37 : col 5 ≠ col 37)
    (e5_67 : col 5 ≠ col 67)
    (e5_79 : col 5 ≠ col 79)
    (e6_24 : col 6 ≠ col 24)
    (e6_58 : col 6 ≠ col 58)
    (e6_86 : col 6 ≠ col 86)
    (e7_10 : col 7 ≠ col 10)
    (e7_47 : col 7 ≠ col 47)
    (e7_51 : col 7 ≠ col 51)
    (e7_85 : col 7 ≠ col 85)
    (e8_54 : col 8 ≠ col 54)
    (e8_71 : col 8 ≠ col 71)
    (e8_76 : col 8 ≠ col 76)
    (e8_94 : col 8 ≠ col 94)
    (e9_18 : col 9 ≠ col 18)
    (e9_29 : col 9 ≠ col 29)
    (e9_38 : col 9 ≠ col 38)
    (e10_54 : col 10 ≠ col 54)
    (e10_91 : col 10 ≠ col 91)
    (e10_94 : col 10 ≠ col 94)
    (e11_27 : col 11 ≠ col 27)
    (e11_37 : col 11 ≠ col 37)
    (e11_79 : col 11 ≠ col 79)
    (e11_96 : col 11 ≠ col 96)
    (e12_38 : col 12 ≠ col 38)
    (e12_55 : col 12 ≠ col 55)
    (e12_93 : col 12 ≠ col 93)
    (e13_22 : col 13 ≠ col 22)
    (e13_36 : col 13 ≠ col 36)
    (e13_68 : col 13 ≠ col 68)
    (e14_29 : col 14 ≠ col 29)
    (e14_38 : col 14 ≠ col 38)
    (e14_53 : col 14 ≠ col 53)
    (e15_31 : col 15 ≠ col 31)
    (e15_80 : col 15 ≠ col 80)
    (e15_83 : col 15 ≠ col 83)
    (e16_20 : col 16 ≠ col 20)
    (e16_31 : col 16 ≠ col 31)
    (e16_35 : col 16 ≠ col 35)
    (e16_61 : col 16 ≠ col 61)
    (e17_56 : col 17 ≠ col 56)
    (e17_63 : col 17 ≠ col 63)
    (e17_74 : col 17 ≠ col 74)
    (e18_27 : col 18 ≠ col 27)
    (e18_73 : col 18 ≠ col 73)
    (e18_77 : col 18 ≠ col 77)
    (e19_59 : col 19 ≠ col 59)
    (e19_64 : col 19 ≠ col 64)
    (e19_93 : col 19 ≠ col 93)
    (e20_48 : col 20 ≠ col 48)
    (e20_49 : col 20 ≠ col 49)
    (e20_58 : col 20 ≠ col 58)
    (e21_38 : col 21 ≠ col 38)
    (e21_64 : col 21 ≠ col 64)
    (e21_66 : col 21 ≠ col 66)
    (e22_41 : col 22 ≠ col 41)
    (e22_42 : col 22 ≠ col 42)
    (e22_84 : col 22 ≠ col 84)
    (e23_33 : col 23 ≠ col 33)
    (e23_57 : col 23 ≠ col 57)
    (e23_73 : col 23 ≠ col 73)
    (e24_40 : col 24 ≠ col 40)
    (e24_50 : col 24 ≠ col 50)
    (e24_51 : col 24 ≠ col 51)
    (e25_43 : col 25 ≠ col 43)
    (e25_75 : col 25 ≠ col 75)
    (e25_78 : col 25 ≠ col 78)
    (e25_95 : col 25 ≠ col 95)
    (e26_56 : col 26 ≠ col 56)
    (e26_68 : col 26 ≠ col 68)
    (e26_74 : col 26 ≠ col 74)
    (e27_66 : col 27 ≠ col 66)
    (e27_72 : col 27 ≠ col 72)
    (e28_68 : col 28 ≠ col 68)
    (e28_89 : col 28 ≠ col 89)
    (e28_92 : col 28 ≠ col 92)
    (e29_57 : col 29 ≠ col 57)
    (e29_73 : col 29 ≠ col 73)
    (e30_35 : col 30 ≠ col 35)
    (e30_61 : col 30 ≠ col 61)
    (e30_71 : col 30 ≠ col 71)
    (e30_76 : col 30 ≠ col 76)
    (e31_48 : col 31 ≠ col 48)
    (e31_60 : col 31 ≠ col 60)
    (e32_36 : col 32 ≠ col 36)
    (e32_68 : col 32 ≠ col 68)
    (e32_89 : col 32 ≠ col 89)
    (e33_44 : col 33 ≠ col 44)
    (e33_80 : col 33 ≠ col 80)
    (e34_52 : col 34 ≠ col 52)
    (e34_68 : col 34 ≠ col 68)
    (e34_74 : col 34 ≠ col 74)
    (e35_60 : col 35 ≠ col 60)
    (e35_90 : col 35 ≠ col 90)
    (e36_63 : col 36 ≠ col 63)
    (e36_84 : col 36 ≠ col 84)
    (e37_64 : col 37 ≠ col 64)
    (e37_66 : col 37 ≠ col 66)
    (e38_70 : col 38 ≠ col 70)
    (e38_77 : col 38 ≠ col 77)
    (e39_40 : col 39 ≠ col 40)
    (e39_49 : col 39 ≠ col 49)
    (e39_50 : col 39 ≠ col 50)
    (e39_82 : col 39 ≠ col 82)
    (e40_45 : col 40 ≠ col 45)
    (e40_88 : col 40 ≠ col 88)
    (e41_43 : col 41 ≠ col 43)
    (e41_56 : col 41 ≠ col 56)
    (e42_56 : col 42 ≠ col 56)
    (e42_68 : col 42 ≠ col 68)
    (e43_69 : col 43 ≠ col 69)
    (e43_84 : col 43 ≠ col 84)
    (e43_92 : col 43 ≠ col 92)
    (e43_96 : col 43 ≠ col 96)
    (e44_47 : col 44 ≠ col 47)
    (e44_87 : col 44 ≠ col 87)
    (e44_98 : col 44 ≠ col 98)
    (e45_48 : col 45 ≠ col 48)
    (e45_49 : col 45 ≠ col 49)
    (e45_98 : col 45 ≠ col 98)
    (e46_54 : col 46 ≠ col 54)
    (e46_83 : col 46 ≠ col 83)
    (e46_91 : col 46 ≠ col 91)
    (e47_88 : col 47 ≠ col 88)
    (e47_91 : col 47 ≠ col 91)
    (e48_80 : col 48 ≠ col 80)
    (e49_65 : col 49 ≠ col 65)
    (e50_81 : col 50 ≠ col 81)
    (e50_86 : col 50 ≠ col 86)
    (e51_88 : col 51 ≠ col 88)
    (e52_62 : col 52 ≠ col 62)
    (e52_79 : col 52 ≠ col 79)
    (e52_97 : col 52 ≠ col 97)
    (e53_57 : col 53 ≠ col 57)
    (e53_70 : col 53 ≠ col 70)
    (e53_75 : col 53 ≠ col 75)
    (e55_70 : col 55 ≠ col 70)
    (e55_75 : col 55 ≠ col 75)
    (e55_95 : col 55 ≠ col 95)
    (e57_69 : col 57 ≠ col 69)
    (e58_61 : col 58 ≠ col 61)
    (e58_65 : col 58 ≠ col 65)
    (e59_67 : col 59 ≠ col 67)
    (e59_78 : col 59 ≠ col 78)
    (e59_95 : col 59 ≠ col 95)
    (e60_83 : col 60 ≠ col 83)
    (e61_86 : col 61 ≠ col 86)
    (e62_63 : col 62 ≠ col 63)
    (e62_74 : col 62 ≠ col 74)
    (e62_84 : col 62 ≠ col 84)
    (e63_89 : col 63 ≠ col 89)
    (e65_82 : col 65 ≠ col 82)
    (e66_77 : col 66 ≠ col 77)
    (e67_83 : col 67 ≠ col 83)
    (e68_97 : col 68 ≠ col 97)
    (e69_75 : col 69 ≠ col 75)
    (e71_81 : col 71 ≠ col 81)
    (e71_86 : col 71 ≠ col 86)
    (e72_73 : col 72 ≠ col 73)
    (e72_83 : col 72 ≠ col 83)
    (e72_96 : col 72 ≠ col 96)
    (e76_90 : col 76 ≠ col 90)
    (e78_83 : col 78 ≠ col 83)
    (e78_96 : col 78 ≠ col 96)
    (e80_98 : col 80 ≠ col 98)
    (e81_82 : col 81 ≠ col 82)
    (e81_94 : col 81 ≠ col 94)
    (e82_85 : col 82 ≠ col 85)
    (e83_87 : col 83 ≠ col 87)
    (e83_90 : col 83 ≠ col 90)
    (e85_94 : col 85 ≠ col 94)
    (e87_91 : col 87 ≠ col 91)
    (e88_98 : col 88 ≠ col 98)
    (e92_97 : col 92 ≠ col 97)
    (e93_95 : col 93 ≠ col 95)
    : False := by
  have eq52 : col 43 = col 52 := by
    by_contra e43_52
    exact block10 col e3_17 e3_41 e3_89 e3_92 e13_22 e13_36 e13_68 e17_56 e17_63 e17_74 e22_41 e22_42 e22_84 e26_56 e26_68 e26_74 e28_68 e28_89 e28_92 e32_36 e32_68 e32_89 e34_52 e34_68 e34_74 e36_63 e36_84 e41_43 e41_56 e42_56 e42_68 e43_52 e43_84 e43_92 e52_62 e52_97 e62_63 e62_74 e62_84 e63_89 e68_97 e92_97
  have eq79 : col 43 = col 79 := by
    by_contra e43_79
    exact block11 col e0_38 e0_64 e0_93 e1_54 e1_76 e1_83 e2_23 e2_67 e2_69 e2_79 e4_6 e4_51 e4_65 e4_85 e5_19 e5_37 e5_67 e5_79 e6_24 e6_58 e6_86 e7_10 e7_47 e7_51 e7_85 e8_54 e8_71 e8_76 e8_94 e9_18 e9_29 e9_38 e10_54 e10_91 e10_94 e11_27 e11_37 e11_79 e11_96 e12_38 e12_55 e12_93 e14_29 e14_38 e14_53 e15_31 e15_80 e15_83 e16_20 e16_31 e16_35 e16_61 e18_27 e18_73 e18_77 e19_59 e19_64 e19_93 e20_48 e20_49 e20_58 e21_38 e21_64 e21_66 e23_33 e23_57 e23_73 e24_40 e24_50 e24_51 e25_43 e25_75 e25_78 e25_95 e27_66 e27_72 e29_57 e29_73 e30_35 e30_61 e30_71 e30_76 e31_48 e31_60 e33_44 e33_80 e35_60 e35_90 e37_64 e37_66 e38_70 e38_77 e39_40 e39_49 e39_50 e39_82 e40_45 e40_88 e43_69 e43_79 e43_96 e44_47 e44_87 e44_98 e45_48 e45_49 e45_98 e46_54 e46_83 e46_91 e47_88 e47_91 e48_80 e49_65 e50_81 e50_86 e51_88 e53_57 e53_70 e53_75 e55_70 e55_75 e55_95 e57_69 e58_61 e58_65 e59_67 e59_78 e59_95 e60_83 e61_86 e65_82 e66_77 e67_83 e69_75 e71_81 e71_86 e72_73 e72_83 e72_96 e76_90 e78_83 e78_96 e80_98 e81_82 e81_94 e82_85 e83_87 e83_90 e85_94 e87_91 e88_98 e93_95
  exact e52_79 (eq52.symm.trans eq79)

end PEqualNP.Outside.L_lib_28057_aux

open PEqualNP.Outside.L_lib_28057_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_28057 : (
∀ (E : List (ℕ × ℕ)),
  E = [(0, 38), (0, 64), (0, 93), (1, 54), (1, 76), (1, 83), (2, 23), (2, 67), (2, 69), (2, 79), (3, 17), (3, 41), (3, 89), (3, 92), (4, 6), (4, 51), (4, 65), (4, 85), (5, 19), (5, 37), (5, 67), (5, 79), (6, 24), (6, 58), (6, 86), (7, 10), (7, 47), (7, 51), (7, 85), (8, 54), (8, 71), (8, 76), (8, 94), (9, 18), (9, 29), (9, 38), (10, 54), (10, 91), (10, 94), (11, 27), (11, 37), (11, 79), (11, 96), (12, 38), (12, 55), (12, 93), (13, 22), (13, 36), (13, 68), (14, 29), (14, 38), (14, 53), (15, 31), (15, 80), (15, 83), (16, 20), (16, 31), (16, 35), (16, 61), (17, 56), (17, 63), (17, 74), (18, 27), (18, 73), (18, 77), (19, 59), (19, 64), (19, 93), (20, 48), (20, 49), (20, 58), (21, 38), (21, 64), (21, 66), (22, 41), (22, 42), (22, 84), (23, 33), (23, 57), (23, 73), (24, 40), (24, 50), (24, 51), (25, 43), (25, 75), (25, 78), (25, 95), (26, 56), (26, 68), (26, 74), (27, 66), (27, 72), (28, 68), (28, 89), (28, 92), (29, 57), (29, 73), (30, 35), (30, 61), (30, 71), (30, 76), (31, 48), (31, 60), (32, 36), (32, 68), (32, 89), (33, 44), (33, 80), (34, 52), (34, 68), (34, 74), (35, 60), (35, 90), (36, 63), (36, 84), (37, 64), (37, 66), (38, 70), (38, 77), (39, 40), (39, 49), (39, 50), (39, 82), (40, 45), (40, 88), (41, 43), (41, 56), (42, 56), (42, 68), (43, 69), (43, 84), (43, 92), (43, 96), (44, 47), (44, 87), (44, 98), (45, 48), (45, 49), (45, 98), (46, 54), (46, 83), (46, 91), (47, 88), (47, 91), (48, 80), (49, 65), (50, 81), (50, 86), (51, 88), (52, 62), (52, 79), (52, 97), (53, 57), (53, 70), (53, 75), (55, 70), (55, 75), (55, 95), (57, 69), (58, 61), (58, 65), (59, 67), (59, 78), (59, 95), (60, 83), (61, 86), (62, 63), (62, 74), (62, 84), (63, 89), (65, 82), (66, 77), (67, 83), (68, 97), (69, 75), (71, 81), (71, 86), (72, 73), (72, 83), (72, 96), (76, 90), (78, 83), (78, 96), (80, 98), (81, 82), (81, 94), (82, 85), (83, 87), (83, 90), (85, 94), (87, 91), (88, 98), (92, 97), (93, 95)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
) := by
  rintro E rfl ⟨col, proper⟩
  apply block1 col
  · exact proper (0, 38) (by decide +kernel)
  · exact proper (0, 64) (by decide +kernel)
  · exact proper (0, 93) (by decide +kernel)
  · exact proper (1, 54) (by decide +kernel)
  · exact proper (1, 76) (by decide +kernel)
  · exact proper (1, 83) (by decide +kernel)
  · exact proper (2, 23) (by decide +kernel)
  · exact proper (2, 67) (by decide +kernel)
  · exact proper (2, 69) (by decide +kernel)
  · exact proper (2, 79) (by decide +kernel)
  · exact proper (3, 17) (by decide +kernel)
  · exact proper (3, 41) (by decide +kernel)
  · exact proper (3, 89) (by decide +kernel)
  · exact proper (3, 92) (by decide +kernel)
  · exact proper (4, 6) (by decide +kernel)
  · exact proper (4, 51) (by decide +kernel)
  · exact proper (4, 65) (by decide +kernel)
  · exact proper (4, 85) (by decide +kernel)
  · exact proper (5, 19) (by decide +kernel)
  · exact proper (5, 37) (by decide +kernel)
  · exact proper (5, 67) (by decide +kernel)
  · exact proper (5, 79) (by decide +kernel)
  · exact proper (6, 24) (by decide +kernel)
  · exact proper (6, 58) (by decide +kernel)
  · exact proper (6, 86) (by decide +kernel)
  · exact proper (7, 10) (by decide +kernel)
  · exact proper (7, 47) (by decide +kernel)
  · exact proper (7, 51) (by decide +kernel)
  · exact proper (7, 85) (by decide +kernel)
  · exact proper (8, 54) (by decide +kernel)
  · exact proper (8, 71) (by decide +kernel)
  · exact proper (8, 76) (by decide +kernel)
  · exact proper (8, 94) (by decide +kernel)
  · exact proper (9, 18) (by decide +kernel)
  · exact proper (9, 29) (by decide +kernel)
  · exact proper (9, 38) (by decide +kernel)
  · exact proper (10, 54) (by decide +kernel)
  · exact proper (10, 91) (by decide +kernel)
  · exact proper (10, 94) (by decide +kernel)
  · exact proper (11, 27) (by decide +kernel)
  · exact proper (11, 37) (by decide +kernel)
  · exact proper (11, 79) (by decide +kernel)
  · exact proper (11, 96) (by decide +kernel)
  · exact proper (12, 38) (by decide +kernel)
  · exact proper (12, 55) (by decide +kernel)
  · exact proper (12, 93) (by decide +kernel)
  · exact proper (13, 22) (by decide +kernel)
  · exact proper (13, 36) (by decide +kernel)
  · exact proper (13, 68) (by decide +kernel)
  · exact proper (14, 29) (by decide +kernel)
  · exact proper (14, 38) (by decide +kernel)
  · exact proper (14, 53) (by decide +kernel)
  · exact proper (15, 31) (by decide +kernel)
  · exact proper (15, 80) (by decide +kernel)
  · exact proper (15, 83) (by decide +kernel)
  · exact proper (16, 20) (by decide +kernel)
  · exact proper (16, 31) (by decide +kernel)
  · exact proper (16, 35) (by decide +kernel)
  · exact proper (16, 61) (by decide +kernel)
  · exact proper (17, 56) (by decide +kernel)
  · exact proper (17, 63) (by decide +kernel)
  · exact proper (17, 74) (by decide +kernel)
  · exact proper (18, 27) (by decide +kernel)
  · exact proper (18, 73) (by decide +kernel)
  · exact proper (18, 77) (by decide +kernel)
  · exact proper (19, 59) (by decide +kernel)
  · exact proper (19, 64) (by decide +kernel)
  · exact proper (19, 93) (by decide +kernel)
  · exact proper (20, 48) (by decide +kernel)
  · exact proper (20, 49) (by decide +kernel)
  · exact proper (20, 58) (by decide +kernel)
  · exact proper (21, 38) (by decide +kernel)
  · exact proper (21, 64) (by decide +kernel)
  · exact proper (21, 66) (by decide +kernel)
  · exact proper (22, 41) (by decide +kernel)
  · exact proper (22, 42) (by decide +kernel)
  · exact proper (22, 84) (by decide +kernel)
  · exact proper (23, 33) (by decide +kernel)
  · exact proper (23, 57) (by decide +kernel)
  · exact proper (23, 73) (by decide +kernel)
  · exact proper (24, 40) (by decide +kernel)
  · exact proper (24, 50) (by decide +kernel)
  · exact proper (24, 51) (by decide +kernel)
  · exact proper (25, 43) (by decide +kernel)
  · exact proper (25, 75) (by decide +kernel)
  · exact proper (25, 78) (by decide +kernel)
  · exact proper (25, 95) (by decide +kernel)
  · exact proper (26, 56) (by decide +kernel)
  · exact proper (26, 68) (by decide +kernel)
  · exact proper (26, 74) (by decide +kernel)
  · exact proper (27, 66) (by decide +kernel)
  · exact proper (27, 72) (by decide +kernel)
  · exact proper (28, 68) (by decide +kernel)
  · exact proper (28, 89) (by decide +kernel)
  · exact proper (28, 92) (by decide +kernel)
  · exact proper (29, 57) (by decide +kernel)
  · exact proper (29, 73) (by decide +kernel)
  · exact proper (30, 35) (by decide +kernel)
  · exact proper (30, 61) (by decide +kernel)
  · exact proper (30, 71) (by decide +kernel)
  · exact proper (30, 76) (by decide +kernel)
  · exact proper (31, 48) (by decide +kernel)
  · exact proper (31, 60) (by decide +kernel)
  · exact proper (32, 36) (by decide +kernel)
  · exact proper (32, 68) (by decide +kernel)
  · exact proper (32, 89) (by decide +kernel)
  · exact proper (33, 44) (by decide +kernel)
  · exact proper (33, 80) (by decide +kernel)
  · exact proper (34, 52) (by decide +kernel)
  · exact proper (34, 68) (by decide +kernel)
  · exact proper (34, 74) (by decide +kernel)
  · exact proper (35, 60) (by decide +kernel)
  · exact proper (35, 90) (by decide +kernel)
  · exact proper (36, 63) (by decide +kernel)
  · exact proper (36, 84) (by decide +kernel)
  · exact proper (37, 64) (by decide +kernel)
  · exact proper (37, 66) (by decide +kernel)
  · exact proper (38, 70) (by decide +kernel)
  · exact proper (38, 77) (by decide +kernel)
  · exact proper (39, 40) (by decide +kernel)
  · exact proper (39, 49) (by decide +kernel)
  · exact proper (39, 50) (by decide +kernel)
  · exact proper (39, 82) (by decide +kernel)
  · exact proper (40, 45) (by decide +kernel)
  · exact proper (40, 88) (by decide +kernel)
  · exact proper (41, 43) (by decide +kernel)
  · exact proper (41, 56) (by decide +kernel)
  · exact proper (42, 56) (by decide +kernel)
  · exact proper (42, 68) (by decide +kernel)
  · exact proper (43, 69) (by decide +kernel)
  · exact proper (43, 84) (by decide +kernel)
  · exact proper (43, 92) (by decide +kernel)
  · exact proper (43, 96) (by decide +kernel)
  · exact proper (44, 47) (by decide +kernel)
  · exact proper (44, 87) (by decide +kernel)
  · exact proper (44, 98) (by decide +kernel)
  · exact proper (45, 48) (by decide +kernel)
  · exact proper (45, 49) (by decide +kernel)
  · exact proper (45, 98) (by decide +kernel)
  · exact proper (46, 54) (by decide +kernel)
  · exact proper (46, 83) (by decide +kernel)
  · exact proper (46, 91) (by decide +kernel)
  · exact proper (47, 88) (by decide +kernel)
  · exact proper (47, 91) (by decide +kernel)
  · exact proper (48, 80) (by decide +kernel)
  · exact proper (49, 65) (by decide +kernel)
  · exact proper (50, 81) (by decide +kernel)
  · exact proper (50, 86) (by decide +kernel)
  · exact proper (51, 88) (by decide +kernel)
  · exact proper (52, 62) (by decide +kernel)
  · exact proper (52, 79) (by decide +kernel)
  · exact proper (52, 97) (by decide +kernel)
  · exact proper (53, 57) (by decide +kernel)
  · exact proper (53, 70) (by decide +kernel)
  · exact proper (53, 75) (by decide +kernel)
  · exact proper (55, 70) (by decide +kernel)
  · exact proper (55, 75) (by decide +kernel)
  · exact proper (55, 95) (by decide +kernel)
  · exact proper (57, 69) (by decide +kernel)
  · exact proper (58, 61) (by decide +kernel)
  · exact proper (58, 65) (by decide +kernel)
  · exact proper (59, 67) (by decide +kernel)
  · exact proper (59, 78) (by decide +kernel)
  · exact proper (59, 95) (by decide +kernel)
  · exact proper (60, 83) (by decide +kernel)
  · exact proper (61, 86) (by decide +kernel)
  · exact proper (62, 63) (by decide +kernel)
  · exact proper (62, 74) (by decide +kernel)
  · exact proper (62, 84) (by decide +kernel)
  · exact proper (63, 89) (by decide +kernel)
  · exact proper (65, 82) (by decide +kernel)
  · exact proper (66, 77) (by decide +kernel)
  · exact proper (67, 83) (by decide +kernel)
  · exact proper (68, 97) (by decide +kernel)
  · exact proper (69, 75) (by decide +kernel)
  · exact proper (71, 81) (by decide +kernel)
  · exact proper (71, 86) (by decide +kernel)
  · exact proper (72, 73) (by decide +kernel)
  · exact proper (72, 83) (by decide +kernel)
  · exact proper (72, 96) (by decide +kernel)
  · exact proper (76, 90) (by decide +kernel)
  · exact proper (78, 83) (by decide +kernel)
  · exact proper (78, 96) (by decide +kernel)
  · exact proper (80, 98) (by decide +kernel)
  · exact proper (81, 82) (by decide +kernel)
  · exact proper (81, 94) (by decide +kernel)
  · exact proper (82, 85) (by decide +kernel)
  · exact proper (83, 87) (by decide +kernel)
  · exact proper (83, 90) (by decide +kernel)
  · exact proper (85, 94) (by decide +kernel)
  · exact proper (87, 91) (by decide +kernel)
  · exact proper (88, 98) (by decide +kernel)
  · exact proper (92, 97) (by decide +kernel)
  · exact proper (93, 95) (by decide +kernel)
