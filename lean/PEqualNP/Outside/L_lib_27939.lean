import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Notation

namespace PEqualNP.Outside.L_lib_27939_aux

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
    (e0_29 : col 0 ≠ col 29)
    (e0_43 : col 0 ≠ col 43)
    (e0_62 : col 0 ≠ col 62)
    (e0_64 : col 0 ≠ col 64)
    (e1_33 : col 1 ≠ col 33)
    (e1_46 : col 1 ≠ col 46)
    (e1_69 : col 1 ≠ col 69)
    (e1_78 : col 1 ≠ col 78)
    (e2_17 : col 2 ≠ col 17)
    (e2_29 : col 2 ≠ col 29)
    (e2_60 : col 2 ≠ col 60)
    (e2_62 : col 2 ≠ col 62)
    (e3_8 : col 3 ≠ col 8)
    (e3_47 : col 3 ≠ col 47)
    (e3_77 : col 3 ≠ col 77)
    (e4_10 : col 4 ≠ col 10)
    (e4_19 : col 4 ≠ col 19)
    (e4_53 : col 4 ≠ col 53)
    (e4_66 : col 4 ≠ col 66)
    (e5_18 : col 5 ≠ col 18)
    (e5_20 : col 5 ≠ col 20)
    (e5_49 : col 5 ≠ col 49)
    (e5_61 : col 5 ≠ col 61)
    (e6_18 : col 6 ≠ col 18)
    (e6_20 : col 6 ≠ col 20)
    (e6_22 : col 6 ≠ col 22)
    (e6_26 : col 6 ≠ col 26)
    (e7_27 : col 7 ≠ col 27)
    (e7_35 : col 7 ≠ col 35)
    (e7_42 : col 7 ≠ col 42)
    (e7_67 : col 7 ≠ col 67)
    (e8_23 : col 8 ≠ col 23)
    (e8_55 : col 8 ≠ col 55)
    (e8_58 : col 8 ≠ col 58)
    (e9_20 : col 9 ≠ col 20)
    (e9_46 : col 9 ≠ col 46)
    (e9_61 : col 9 ≠ col 61)
    (e9_63 : col 9 ≠ col 63)
    (e10_32 : col 10 ≠ col 32)
    (e10_59 : col 10 ≠ col 59)
    (e10_72 : col 10 ≠ col 72)
    (e11_18 : col 11 ≠ col 18)
    (e11_41 : col 11 ≠ col 41)
    (e11_48 : col 11 ≠ col 48)
    (e11_49 : col 11 ≠ col 49)
    (e12_25 : col 12 ≠ col 25)
    (e12_34 : col 12 ≠ col 34)
    (e12_56 : col 12 ≠ col 56)
    (e12_68 : col 12 ≠ col 68)
    (e13_53 : col 13 ≠ col 53)
    (e13_54 : col 13 ≠ col 54)
    (e13_58 : col 13 ≠ col 58)
    (e13_66 : col 13 ≠ col 66)
    (e14_49 : col 14 ≠ col 49)
    (e14_56 : col 14 ≠ col 56)
    (e14_61 : col 14 ≠ col 61)
    (e14_68 : col 14 ≠ col 68)
    (e15_24 : col 15 ≠ col 24)
    (e15_60 : col 15 ≠ col 60)
    (e15_62 : col 15 ≠ col 62)
    (e15_79 : col 15 ≠ col 79)
    (e16_23 : col 16 ≠ col 23)
    (e16_53 : col 16 ≠ col 53)
    (e16_58 : col 16 ≠ col 58)
    (e17_33 : col 17 ≠ col 33)
    (e17_51 : col 17 ≠ col 51)
    (e17_74 : col 17 ≠ col 74)
    (e18_37 : col 18 ≠ col 37)
    (e19_39 : col 19 ≠ col 39)
    (e19_47 : col 19 ≠ col 47)
    (e19_72 : col 19 ≠ col 72)
    (e20_50 : col 20 ≠ col 50)
    (e21_24 : col 21 ≠ col 24)
    (e21_26 : col 21 ≠ col 26)
    (e21_57 : col 21 ≠ col 57)
    (e21_76 : col 21 ≠ col 76)
    (e22_36 : col 22 ≠ col 36)
    (e22_50 : col 22 ≠ col 50)
    (e22_67 : col 22 ≠ col 67)
    (e23_30 : col 23 ≠ col 30)
    (e23_38 : col 23 ≠ col 38)
    (e23_39 : col 23 ≠ col 39)
    (e23_41 : col 23 ≠ col 41)
    (e23_47 : col 23 ≠ col 47)
    (e23_48 : col 23 ≠ col 48)
    (e23_57 : col 23 ≠ col 57)
    (e23_70 : col 23 ≠ col 70)
    (e23_73 : col 23 ≠ col 73)
    (e23_76 : col 23 ≠ col 76)
    (e23_77 : col 23 ≠ col 77)
    (e24_31 : col 24 ≠ col 31)
    (e24_36 : col 24 ≠ col 36)
    (e25_45 : col 25 ≠ col 45)
    (e25_55 : col 25 ≠ col 55)
    (e25_71 : col 25 ≠ col 71)
    (e26_36 : col 26 ≠ col 36)
    (e26_37 : col 26 ≠ col 37)
    (e27_40 : col 27 ≠ col 40)
    (e27_54 : col 27 ≠ col 54)
    (e27_66 : col 27 ≠ col 66)
    (e28_38 : col 28 ≠ col 38)
    (e28_41 : col 28 ≠ col 41)
    (e28_49 : col 28 ≠ col 49)
    (e28_68 : col 28 ≠ col 68)
    (e29_33 : col 29 ≠ col 33)
    (e29_69 : col 29 ≠ col 69)
    (e30_45 : col 30 ≠ col 45)
    (e30_55 : col 30 ≠ col 55)
    (e31_60 : col 31 ≠ col 60)
    (e31_76 : col 31 ≠ col 76)
    (e31_77 : col 31 ≠ col 77)
    (e32_46 : col 32 ≠ col 46)
    (e32_63 : col 32 ≠ col 63)
    (e32_78 : col 32 ≠ col 78)
    (e33_65 : col 33 ≠ col 65)
    (e34_43 : col 34 ≠ col 43)
    (e34_64 : col 34 ≠ col 64)
    (e34_71 : col 34 ≠ col 71)
    (e35_43 : col 35 ≠ col 43)
    (e35_62 : col 35 ≠ col 62)
    (e35_79 : col 35 ≠ col 79)
    (e36_79 : col 36 ≠ col 79)
    (e37_48 : col 37 ≠ col 48)
    (e37_57 : col 37 ≠ col 57)
    (e38_45 : col 38 ≠ col 45)
    (e39_53 : col 39 ≠ col 53)
    (e40_50 : col 40 ≠ col 50)
    (e40_59 : col 40 ≠ col 59)
    (e40_67 : col 40 ≠ col 67)
    (e42_43 : col 42 ≠ col 43)
    (e42_54 : col 42 ≠ col 54)
    (e42_71 : col 42 ≠ col 71)
    (e44_54 : col 44 ≠ col 54)
    (e44_55 : col 44 ≠ col 55)
    (e44_58 : col 44 ≠ col 58)
    (e44_71 : col 44 ≠ col 71)
    (e45_68 : col 45 ≠ col 68)
    (e46_52 : col 46 ≠ col 52)
    (e47_75 : col 47 ≠ col 75)
    (e50_63 : col 50 ≠ col 63)
    (e51_60 : col 51 ≠ col 60)
    (e51_73 : col 51 ≠ col 73)
    (e51_77 : col 51 ≠ col 77)
    (e52_56 : col 52 ≠ col 56)
    (e52_61 : col 52 ≠ col 61)
    (e52_69 : col 52 ≠ col 69)
    (e56_64 : col 56 ≠ col 64)
    (e59_63 : col 59 ≠ col 63)
    (e59_66 : col 59 ≠ col 66)
    (e64_69 : col 64 ≠ col 69)
    (e65_74 : col 65 ≠ col 74)
    (e65_75 : col 65 ≠ col 75)
    (e65_78 : col 65 ≠ col 78)
    (e67_79 : col 67 ≠ col 79)
    (e70_74 : col 70 ≠ col 74)
    (e70_75 : col 70 ≠ col 75)
    (e72_75 : col 72 ≠ col 75)
    (e72_78 : col 72 ≠ col 78)
    (e73_74 : col 73 ≠ col 74)
    : False := by
  have s1_0 : (-step (col 0) (col 64)) + step (col 0) (col 43) = (-step (col 34) (col 64)) + step (col 34) (col 43) := by
    simpa only [reverseStep _ _ e0_64, reverseStep _ _ e34_64] using squareStep _ _ _ _ e0_64.symm e0_43 e34_64.symm e34_43
  have s1_2 : (-step (col 35) (col 43)) + (-step (col 7) (col 35)) = (-step (col 42) (col 43)) + (-step (col 7) (col 42)) := by
    simpa only [reverseStep _ _ e35_43, reverseStep _ _ e7_35, reverseStep _ _ e42_43, reverseStep _ _ e7_42] using squareStep _ _ _ _ e35_43.symm e7_35.symm e42_43.symm e7_42.symm
  have s1_4 : step (col 7) (col 67) + (-step (col 40) (col 67)) = step (col 7) (col 27) + step (col 27) (col 40) := by
    simpa only [reverseStep _ _ e40_67] using squareStep _ _ _ _ e7_67 e40_67.symm e7_27 e27_40
  have s1_6 : step (col 40) (col 50) + step (col 50) (col 63) = step (col 40) (col 59) + step (col 59) (col 63) := by
    exact squareStep _ _ _ _ e40_50 e50_63 e40_59 e59_63
  have s1_8 : (-step (col 9) (col 63)) + step (col 9) (col 46) = (-step (col 32) (col 63)) + step (col 32) (col 46) := by
    simpa only [reverseStep _ _ e9_63, reverseStep _ _ e32_63] using squareStep _ _ _ _ e9_63.symm e9_46 e32_63.symm e32_46
  have s1_10 : step (col 46) (col 52) + step (col 52) (col 69) = (-step (col 1) (col 46)) + step (col 1) (col 69) := by
    simpa only [reverseStep _ _ e1_46] using squareStep _ _ _ _ e46_52 e52_69 e1_46.symm e1_69
  have s1_12 : (-step (col 64) (col 69)) + (-step (col 0) (col 64)) = (-step (col 29) (col 69)) + (-step (col 0) (col 29)) := by
    simpa only [reverseStep _ _ e64_69, reverseStep _ _ e0_64, reverseStep _ _ e29_69, reverseStep _ _ e0_29] using squareStep _ _ _ _ e64_69.symm e0_64.symm e29_69.symm e0_29.symm
  have s1_14 : step (col 0) (col 43) + (-step (col 35) (col 43)) = step (col 0) (col 62) + (-step (col 35) (col 62)) := by
    simpa only [reverseStep _ _ e35_43, reverseStep _ _ e35_62] using squareStep _ _ _ _ e0_43 e35_43.symm e0_62 e35_62.symm
  have s1_16 : (-step (col 7) (col 35)) + step (col 7) (col 67) = step (col 35) (col 79) + (-step (col 67) (col 79)) := by
    simpa only [reverseStep _ _ e7_35, reverseStep _ _ e67_79] using squareStep _ _ _ _ e7_35.symm e7_67 e35_79 e67_79.symm
  have s1_18 : (-step (col 40) (col 67)) + step (col 40) (col 50) = (-step (col 22) (col 67)) + step (col 22) (col 50) := by
    simpa only [reverseStep _ _ e40_67, reverseStep _ _ e22_67] using squareStep _ _ _ _ e40_67.symm e40_50 e22_67.symm e22_50
  have s1_20 : step (col 50) (col 63) + (-step (col 9) (col 63)) = (-step (col 20) (col 50)) + (-step (col 9) (col 20)) := by
    simpa only [reverseStep _ _ e9_63, reverseStep _ _ e20_50, reverseStep _ _ e9_20] using squareStep _ _ _ _ e50_63 e9_63.symm e20_50.symm e9_20.symm
  have s1_22 : step (col 9) (col 46) + step (col 46) (col 52) = step (col 9) (col 61) + (-step (col 52) (col 61)) := by
    simpa only [reverseStep _ _ e52_61] using squareStep _ _ _ _ e9_46 e46_52 e9_61 e52_61.symm
  have s1_24 : step (col 52) (col 69) + (-step (col 64) (col 69)) = step (col 52) (col 56) + step (col 56) (col 64) := by
    simpa only [reverseStep _ _ e64_69] using squareStep _ _ _ _ e52_69 e64_69.symm e52_56 e56_64
  have s2_1 : step (col 34) (col 43) + (-step (col 42) (col 43)) = step (col 34) (col 71) + (-step (col 42) (col 71)) := by
    simpa only [reverseStep _ _ e42_43, reverseStep _ _ e42_71] using squareStep _ _ _ _ e34_43 e42_43.symm e34_71 e42_71.symm
  have s2_3 : (-step (col 7) (col 42)) + step (col 7) (col 27) = step (col 42) (col 54) + (-step (col 27) (col 54)) := by
    simpa only [reverseStep _ _ e7_42, reverseStep _ _ e27_54] using squareStep _ _ _ _ e7_42.symm e7_27 e42_54 e27_54.symm
  have s2_5 : step (col 27) (col 40) + step (col 40) (col 59) = step (col 27) (col 66) + (-step (col 59) (col 66)) := by
    simpa only [reverseStep _ _ e59_66] using squareStep _ _ _ _ e27_40 e40_59 e27_66 e59_66.symm
  have s2_7 : step (col 59) (col 63) + (-step (col 32) (col 63)) = (-step (col 10) (col 59)) + step (col 10) (col 32) := by
    simpa only [reverseStep _ _ e32_63, reverseStep _ _ e10_59] using squareStep _ _ _ _ e59_63 e32_63.symm e10_59.symm e10_32
  have s2_9 : step (col 32) (col 46) + (-step (col 1) (col 46)) = step (col 32) (col 78) + (-step (col 1) (col 78)) := by
    simpa only [reverseStep _ _ e1_46, reverseStep _ _ e1_78] using squareStep _ _ _ _ e32_46 e1_46.symm e32_78 e1_78.symm
  have s2_11 : step (col 1) (col 69) + (-step (col 29) (col 69)) = step (col 1) (col 33) + (-step (col 29) (col 33)) := by
    simpa only [reverseStep _ _ e29_69, reverseStep _ _ e29_33] using squareStep _ _ _ _ e1_69 e29_69.symm e1_33 e29_33.symm
  have s2_13 : (-step (col 0) (col 29)) + step (col 0) (col 62) = (-step (col 2) (col 29)) + step (col 2) (col 62) := by
    simpa only [reverseStep _ _ e0_29, reverseStep _ _ e2_29] using squareStep _ _ _ _ e0_29.symm e0_62 e2_29.symm e2_62
  have s2_15 : (-step (col 35) (col 62)) + step (col 35) (col 79) = (-step (col 15) (col 62)) + step (col 15) (col 79) := by
    simpa only [reverseStep _ _ e35_62, reverseStep _ _ e15_62] using squareStep _ _ _ _ e35_62.symm e35_79 e15_62.symm e15_79
  have s2_17 : (-step (col 67) (col 79)) + (-step (col 22) (col 67)) = (-step (col 36) (col 79)) + (-step (col 22) (col 36)) := by
    simpa only [reverseStep _ _ e67_79, reverseStep _ _ e22_67, reverseStep _ _ e36_79, reverseStep _ _ e22_36] using squareStep _ _ _ _ e67_79.symm e22_67.symm e36_79.symm e22_36.symm
  have s2_19 : step (col 22) (col 50) + (-step (col 20) (col 50)) = (-step (col 6) (col 22)) + step (col 6) (col 20) := by
    simpa only [reverseStep _ _ e20_50, reverseStep _ _ e6_22] using squareStep _ _ _ _ e22_50 e20_50.symm e6_22.symm e6_20
  have s2_21 : (-step (col 9) (col 20)) + step (col 9) (col 61) = (-step (col 5) (col 20)) + step (col 5) (col 61) := by
    simpa only [reverseStep _ _ e9_20, reverseStep _ _ e5_20] using squareStep _ _ _ _ e9_20.symm e9_61 e5_20.symm e5_61
  have s2_23 : (-step (col 52) (col 61)) + step (col 52) (col 56) = (-step (col 14) (col 61)) + step (col 14) (col 56) := by
    simpa only [reverseStep _ _ e52_61, reverseStep _ _ e14_61] using squareStep _ _ _ _ e52_61.symm e52_56 e14_61.symm e14_56
  have s2_25 : step (col 56) (col 64) + (-step (col 34) (col 64)) = (-step (col 12) (col 56)) + step (col 12) (col 34) := by
    simpa only [reverseStep _ _ e34_64, reverseStep _ _ e12_56] using squareStep _ _ _ _ e56_64 e34_64.symm e12_56.symm e12_34
  have s3_0 : step (col 12) (col 34) + step (col 34) (col 71) = step (col 12) (col 25) + step (col 25) (col 71) := by
    exact squareStep _ _ _ _ e12_34 e34_71 e12_25 e25_71
  have s3_2 : (-step (col 42) (col 71)) + step (col 42) (col 54) = (-step (col 44) (col 71)) + step (col 44) (col 54) := by
    simpa only [reverseStep _ _ e42_71, reverseStep _ _ e44_71] using squareStep _ _ _ _ e42_71.symm e42_54 e44_71.symm e44_54
  have s3_4 : (-step (col 27) (col 54)) + step (col 27) (col 66) = (-step (col 13) (col 54)) + step (col 13) (col 66) := by
    simpa only [reverseStep _ _ e27_54, reverseStep _ _ e13_54] using squareStep _ _ _ _ e27_54.symm e27_66 e13_54.symm e13_66
  have s3_6 : (-step (col 59) (col 66)) + (-step (col 10) (col 59)) = (-step (col 4) (col 66)) + step (col 4) (col 10) := by
    simpa only [reverseStep _ _ e59_66, reverseStep _ _ e10_59, reverseStep _ _ e4_66] using squareStep _ _ _ _ e59_66.symm e10_59.symm e4_66.symm e4_10
  have s3_8 : step (col 10) (col 32) + step (col 32) (col 78) = step (col 10) (col 72) + step (col 72) (col 78) := by
    exact squareStep _ _ _ _ e10_32 e32_78 e10_72 e72_78
  have s3_10 : (-step (col 1) (col 78)) + step (col 1) (col 33) = (-step (col 65) (col 78)) + (-step (col 33) (col 65)) := by
    simpa only [reverseStep _ _ e1_78, reverseStep _ _ e65_78, reverseStep _ _ e33_65] using squareStep _ _ _ _ e1_78.symm e1_33 e65_78.symm e33_65.symm
  have s3_12 : (-step (col 29) (col 33)) + (-step (col 2) (col 29)) = (-step (col 17) (col 33)) + (-step (col 2) (col 17)) := by
    simpa only [reverseStep _ _ e29_33, reverseStep _ _ e2_29, reverseStep _ _ e17_33, reverseStep _ _ e2_17] using squareStep _ _ _ _ e29_33.symm e2_29.symm e17_33.symm e2_17.symm
  have s3_14 : step (col 2) (col 62) + (-step (col 15) (col 62)) = step (col 2) (col 60) + (-step (col 15) (col 60)) := by
    simpa only [reverseStep _ _ e15_62, reverseStep _ _ e15_60] using squareStep _ _ _ _ e2_62 e15_62.symm e2_60 e15_60.symm
  have s3_16 : step (col 15) (col 79) + (-step (col 36) (col 79)) = step (col 15) (col 24) + step (col 24) (col 36) := by
    simpa only [reverseStep _ _ e36_79] using squareStep _ _ _ _ e15_79 e36_79.symm e15_24 e24_36
  have s3_18 : (-step (col 22) (col 36)) + (-step (col 6) (col 22)) = (-step (col 26) (col 36)) + (-step (col 6) (col 26)) := by
    simpa only [reverseStep _ _ e22_36, reverseStep _ _ e6_22, reverseStep _ _ e26_36, reverseStep _ _ e6_26] using squareStep _ _ _ _ e22_36.symm e6_22.symm e26_36.symm e6_26.symm
  have s3_20 : step (col 6) (col 20) + (-step (col 5) (col 20)) = step (col 6) (col 18) + (-step (col 5) (col 18)) := by
    simpa only [reverseStep _ _ e5_20, reverseStep _ _ e5_18] using squareStep _ _ _ _ e6_20 e5_20.symm e6_18 e5_18.symm
  have s3_22 : step (col 5) (col 61) + (-step (col 14) (col 61)) = step (col 5) (col 49) + (-step (col 14) (col 49)) := by
    simpa only [reverseStep _ _ e14_61, reverseStep _ _ e14_49] using squareStep _ _ _ _ e5_61 e14_61.symm e5_49 e14_49.symm
  have s3_24 : step (col 14) (col 56) + (-step (col 12) (col 56)) = step (col 14) (col 68) + (-step (col 12) (col 68)) := by
    simpa only [reverseStep _ _ e12_56, reverseStep _ _ e12_68] using squareStep _ _ _ _ e14_56 e12_56.symm e14_68 e12_68.symm
  have s4_1 : step (col 25) (col 71) + (-step (col 44) (col 71)) = step (col 25) (col 55) + (-step (col 44) (col 55)) := by
    simpa only [reverseStep _ _ e44_71, reverseStep _ _ e44_55] using squareStep _ _ _ _ e25_71 e44_71.symm e25_55 e44_55.symm
  have s4_3 : step (col 44) (col 54) + (-step (col 13) (col 54)) = step (col 44) (col 58) + (-step (col 13) (col 58)) := by
    simpa only [reverseStep _ _ e13_54, reverseStep _ _ e13_58] using squareStep _ _ _ _ e44_54 e13_54.symm e44_58 e13_58.symm
  have s4_5 : step (col 13) (col 66) + (-step (col 4) (col 66)) = step (col 13) (col 53) + (-step (col 4) (col 53)) := by
    simpa only [reverseStep _ _ e4_66, reverseStep _ _ e4_53] using squareStep _ _ _ _ e13_66 e4_66.symm e13_53 e4_53.symm
  have s4_7 : step (col 4) (col 10) + step (col 10) (col 72) = step (col 4) (col 19) + step (col 19) (col 72) := by
    exact squareStep _ _ _ _ e4_10 e10_72 e4_19 e19_72
  have s4_9 : step (col 72) (col 78) + (-step (col 65) (col 78)) = step (col 72) (col 75) + (-step (col 65) (col 75)) := by
    simpa only [reverseStep _ _ e65_78, reverseStep _ _ e65_75] using squareStep _ _ _ _ e72_78 e65_78.symm e72_75 e65_75.symm
  have s4_11 : (-step (col 33) (col 65)) + (-step (col 17) (col 33)) = step (col 65) (col 74) + (-step (col 17) (col 74)) := by
    simpa only [reverseStep _ _ e33_65, reverseStep _ _ e17_33, reverseStep _ _ e17_74] using squareStep _ _ _ _ e33_65.symm e17_33.symm e65_74 e17_74.symm
  have s4_13 : (-step (col 2) (col 17)) + step (col 2) (col 60) = step (col 17) (col 51) + step (col 51) (col 60) := by
    simpa only [reverseStep _ _ e2_17] using squareStep _ _ _ _ e2_17.symm e2_60 e17_51 e51_60
  have s4_15 : (-step (col 15) (col 60)) + step (col 15) (col 24) = (-step (col 31) (col 60)) + (-step (col 24) (col 31)) := by
    simpa only [reverseStep _ _ e15_60, reverseStep _ _ e31_60, reverseStep _ _ e24_31] using squareStep _ _ _ _ e15_60.symm e15_24 e31_60.symm e24_31.symm
  have s4_17 : step (col 24) (col 36) + (-step (col 26) (col 36)) = (-step (col 21) (col 24)) + step (col 21) (col 26) := by
    simpa only [reverseStep _ _ e26_36, reverseStep _ _ e21_24] using squareStep _ _ _ _ e24_36 e26_36.symm e21_24.symm e21_26
  have s4_19 : (-step (col 6) (col 26)) + step (col 6) (col 18) = step (col 26) (col 37) + (-step (col 18) (col 37)) := by
    simpa only [reverseStep _ _ e6_26, reverseStep _ _ e18_37] using squareStep _ _ _ _ e6_26.symm e6_18 e26_37 e18_37.symm
  have s4_21 : (-step (col 5) (col 18)) + step (col 5) (col 49) = (-step (col 11) (col 18)) + step (col 11) (col 49) := by
    simpa only [reverseStep _ _ e5_18, reverseStep _ _ e11_18] using squareStep _ _ _ _ e5_18.symm e5_49 e11_18.symm e11_49
  have s4_23 : (-step (col 14) (col 49)) + step (col 14) (col 68) = (-step (col 28) (col 49)) + step (col 28) (col 68) := by
    simpa only [reverseStep _ _ e14_49, reverseStep _ _ e28_49] using squareStep _ _ _ _ e14_49.symm e14_68 e28_49.symm e28_68
  have s4_25 : (-step (col 12) (col 68)) + step (col 12) (col 25) = (-step (col 45) (col 68)) + (-step (col 25) (col 45)) := by
    simpa only [reverseStep _ _ e12_68, reverseStep _ _ e45_68, reverseStep _ _ e25_45] using squareStep _ _ _ _ e12_68.symm e12_25 e45_68.symm e25_45.symm
  have s5_0 : (-step (col 25) (col 45)) + step (col 25) (col 55) = (-step (col 30) (col 45)) + step (col 30) (col 55) := by
    simpa only [reverseStep _ _ e25_45, reverseStep _ _ e30_45] using squareStep _ _ _ _ e25_45.symm e25_55 e30_45.symm e30_55
  have s5_2 : (-step (col 44) (col 55)) + step (col 44) (col 58) = (-step (col 8) (col 55)) + step (col 8) (col 58) := by
    simpa only [reverseStep _ _ e44_55, reverseStep _ _ e8_55] using squareStep _ _ _ _ e44_55.symm e44_58 e8_55.symm e8_58
  have s5_4 : (-step (col 13) (col 58)) + step (col 13) (col 53) = (-step (col 16) (col 58)) + step (col 16) (col 53) := by
    simpa only [reverseStep _ _ e13_58, reverseStep _ _ e16_58] using squareStep _ _ _ _ e13_58.symm e13_53 e16_58.symm e16_53
  have s5_6 : (-step (col 4) (col 53)) + step (col 4) (col 19) = (-step (col 39) (col 53)) + (-step (col 19) (col 39)) := by
    simpa only [reverseStep _ _ e4_53, reverseStep _ _ e39_53, reverseStep _ _ e19_39] using squareStep _ _ _ _ e4_53.symm e4_19 e39_53.symm e19_39.symm
  have s5_8 : step (col 19) (col 72) + step (col 72) (col 75) = step (col 19) (col 47) + step (col 47) (col 75) := by
    exact squareStep _ _ _ _ e19_72 e72_75 e19_47 e47_75
  have s5_10 : (-step (col 65) (col 75)) + step (col 65) (col 74) = (-step (col 70) (col 75)) + step (col 70) (col 74) := by
    simpa only [reverseStep _ _ e65_75, reverseStep _ _ e70_75] using squareStep _ _ _ _ e65_75.symm e65_74 e70_75.symm e70_74
  have s5_12 : (-step (col 17) (col 74)) + step (col 17) (col 51) = (-step (col 73) (col 74)) + (-step (col 51) (col 73)) := by
    simpa only [reverseStep _ _ e17_74, reverseStep _ _ e73_74, reverseStep _ _ e51_73] using squareStep _ _ _ _ e17_74.symm e17_51 e73_74.symm e51_73.symm
  have s5_14 : step (col 51) (col 60) + (-step (col 31) (col 60)) = step (col 51) (col 77) + (-step (col 31) (col 77)) := by
    simpa only [reverseStep _ _ e31_60, reverseStep _ _ e31_77] using squareStep _ _ _ _ e51_60 e31_60.symm e51_77 e31_77.symm
  have s5_16 : (-step (col 24) (col 31)) + (-step (col 21) (col 24)) = step (col 31) (col 76) + (-step (col 21) (col 76)) := by
    simpa only [reverseStep _ _ e24_31, reverseStep _ _ e21_24, reverseStep _ _ e21_76] using squareStep _ _ _ _ e24_31.symm e21_24.symm e31_76 e21_76.symm
  have s5_18 : step (col 21) (col 26) + step (col 26) (col 37) = step (col 21) (col 57) + (-step (col 37) (col 57)) := by
    simpa only [reverseStep _ _ e37_57] using squareStep _ _ _ _ e21_26 e26_37 e21_57 e37_57.symm
  have s5_20 : (-step (col 18) (col 37)) + (-step (col 11) (col 18)) = step (col 37) (col 48) + (-step (col 11) (col 48)) := by
    simpa only [reverseStep _ _ e18_37, reverseStep _ _ e11_18, reverseStep _ _ e11_48] using squareStep _ _ _ _ e18_37.symm e11_18.symm e37_48 e11_48.symm
  have s5_22 : step (col 11) (col 49) + (-step (col 28) (col 49)) = step (col 11) (col 41) + (-step (col 28) (col 41)) := by
    simpa only [reverseStep _ _ e28_49, reverseStep _ _ e28_41] using squareStep _ _ _ _ e11_49 e28_49.symm e11_41 e28_41.symm
  have s5_24 : step (col 28) (col 68) + (-step (col 45) (col 68)) = step (col 28) (col 38) + step (col 38) (col 45) := by
    simpa only [reverseStep _ _ e45_68] using squareStep _ _ _ _ e28_68 e45_68.symm e28_38 e38_45
  have s6_1 : step (col 30) (col 55) + (-step (col 8) (col 55)) = (-step (col 23) (col 30)) + (-step (col 8) (col 23)) := by
    simpa only [reverseStep _ _ e8_55, reverseStep _ _ e23_30, reverseStep _ _ e8_23] using squareStep _ _ _ _ e30_55 e8_55.symm e23_30.symm e8_23.symm
  have s6_3 : step (col 8) (col 58) + (-step (col 16) (col 58)) = step (col 8) (col 23) + (-step (col 16) (col 23)) := by
    simpa only [reverseStep _ _ e16_58, reverseStep _ _ e16_23] using squareStep _ _ _ _ e8_58 e16_58.symm e8_23 e16_23.symm
  have s6_5 : step (col 16) (col 53) + (-step (col 39) (col 53)) = step (col 16) (col 23) + step (col 23) (col 39) := by
    simpa only [reverseStep _ _ e39_53] using squareStep _ _ _ _ e16_53 e39_53.symm e16_23 e23_39
  have s6_7 : (-step (col 19) (col 39)) + step (col 19) (col 47) = (-step (col 23) (col 39)) + step (col 23) (col 47) := by
    simpa only [reverseStep _ _ e19_39, reverseStep _ _ e23_39] using squareStep _ _ _ _ e19_39.symm e19_47 e23_39.symm e23_47
  have s6_9 : step (col 47) (col 75) + (-step (col 70) (col 75)) = (-step (col 23) (col 47)) + step (col 23) (col 70) := by
    simpa only [reverseStep _ _ e70_75, reverseStep _ _ e23_47] using squareStep _ _ _ _ e47_75 e70_75.symm e23_47.symm e23_70
  have s6_11 : step (col 70) (col 74) + (-step (col 73) (col 74)) = (-step (col 23) (col 70)) + step (col 23) (col 73) := by
    simpa only [reverseStep _ _ e73_74, reverseStep _ _ e23_70] using squareStep _ _ _ _ e70_74 e73_74.symm e23_70.symm e23_73
  have s6_13 : (-step (col 51) (col 73)) + step (col 51) (col 77) = (-step (col 23) (col 73)) + step (col 23) (col 77) := by
    simpa only [reverseStep _ _ e51_73, reverseStep _ _ e23_73] using squareStep _ _ _ _ e51_73.symm e51_77 e23_73.symm e23_77
  have s6_15 : (-step (col 31) (col 77)) + step (col 31) (col 76) = (-step (col 23) (col 77)) + step (col 23) (col 76) := by
    simpa only [reverseStep _ _ e31_77, reverseStep _ _ e23_77] using squareStep _ _ _ _ e31_77.symm e31_76 e23_77.symm e23_76
  have s6_17 : (-step (col 21) (col 76)) + step (col 21) (col 57) = (-step (col 23) (col 76)) + step (col 23) (col 57) := by
    simpa only [reverseStep _ _ e21_76, reverseStep _ _ e23_76] using squareStep _ _ _ _ e21_76.symm e21_57 e23_76.symm e23_57
  have s6_19 : (-step (col 37) (col 57)) + step (col 37) (col 48) = (-step (col 23) (col 57)) + step (col 23) (col 48) := by
    simpa only [reverseStep _ _ e37_57, reverseStep _ _ e23_57] using squareStep _ _ _ _ e37_57.symm e37_48 e23_57.symm e23_48
  have s6_21 : (-step (col 11) (col 48)) + step (col 11) (col 41) = (-step (col 23) (col 48)) + step (col 23) (col 41) := by
    simpa only [reverseStep _ _ e11_48, reverseStep _ _ e23_48] using squareStep _ _ _ _ e11_48.symm e11_41 e23_48.symm e23_41
  have s6_23 : (-step (col 28) (col 41)) + step (col 28) (col 38) = (-step (col 23) (col 41)) + step (col 23) (col 38) := by
    simpa only [reverseStep _ _ e28_41, reverseStep _ _ e23_41] using squareStep _ _ _ _ e28_41.symm e28_38 e23_41.symm e23_38
  have s6_25 : step (col 38) (col 45) + (-step (col 30) (col 45)) = (-step (col 23) (col 38)) + step (col 23) (col 30) := by
    simpa only [reverseStep _ _ e30_45, reverseStep _ _ e23_38] using squareStep _ _ _ _ e38_45 e30_45.symm e23_38.symm e23_30
  have cancel : 2 * (step (col 0) (col 43) + (-step (col 35) (col 43)) + (-step (col 7) (col 35)) + step (col 7) (col 67) + (-step (col 40) (col 67)) + step (col 40) (col 50) + step (col 50) (col 63) + (-step (col 9) (col 63)) + step (col 9) (col 46) + step (col 46) (col 52) + step (col 52) (col 69) + (-step (col 64) (col 69)) + (-step (col 0) (col 64))) = 0 := by
    linear_combination s1_0 + s1_2 + s1_4 + s1_6 + s1_8 + s1_10 + s1_12 + s1_14 + s1_16 + s1_18 + s1_20 + s1_22 + s1_24 + s2_1 + s2_3 + s2_5 + s2_7 + s2_9 + s2_11 + s2_13 + s2_15 + s2_17 + s2_19 + s2_21 + s2_23 + s2_25 + s3_0 + s3_2 + s3_4 + s3_6 + s3_8 + s3_10 + s3_12 + s3_14 + s3_16 + s3_18 + s3_20 + s3_22 + s3_24 + s4_1 + s4_3 + s4_5 + s4_7 + s4_9 + s4_11 + s4_13 + s4_15 + s4_17 + s4_19 + s4_21 + s4_23 + s4_25 + s5_0 + s5_2 + s5_4 + s5_6 + s5_8 + s5_10 + s5_12 + s5_14 + s5_16 + s5_18 + s5_20 + s5_22 + s5_24 + s6_1 + s6_3 + s6_5 + s6_7 + s6_9 + s6_11 + s6_13 + s6_15 + s6_17 + s6_19 + s6_21 + s6_23 + s6_25
  have odd0 := oddStep (col 0) (col 43)
  have odd1 := oddStep (col 35) (col 43)
  have odd2 := oddStep (col 7) (col 35)
  have odd3 := oddStep (col 7) (col 67)
  have odd4 := oddStep (col 40) (col 67)
  have odd5 := oddStep (col 40) (col 50)
  have odd6 := oddStep (col 50) (col 63)
  have odd7 := oddStep (col 9) (col 63)
  have odd8 := oddStep (col 9) (col 46)
  have odd9 := oddStep (col 46) (col 52)
  have odd10 := oddStep (col 52) (col 69)
  have odd11 := oddStep (col 64) (col 69)
  have odd12 := oddStep (col 0) (col 64)
  omega

end PEqualNP.Outside.L_lib_27939_aux

open PEqualNP.Outside.L_lib_27939_aux

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_27939 : (
∀ (E : List (ℕ × ℕ)),
  E = [(0, 29), (0, 43), (0, 62), (0, 64), (1, 33), (1, 46), (1, 69), (1, 78), (2, 17), (2, 29), (2, 60), (2, 62), (3, 8), (3, 47), (3, 77), (4, 10), (4, 19), (4, 53), (4, 66), (5, 18), (5, 20), (5, 49), (5, 61), (6, 18), (6, 20), (6, 22), (6, 26), (7, 27), (7, 35), (7, 42), (7, 67), (8, 23), (8, 55), (8, 58), (9, 20), (9, 46), (9, 61), (9, 63), (10, 32), (10, 59), (10, 72), (11, 18), (11, 41), (11, 48), (11, 49), (12, 25), (12, 34), (12, 56), (12, 68), (13, 53), (13, 54), (13, 58), (13, 66), (14, 49), (14, 56), (14, 61), (14, 68), (15, 24), (15, 60), (15, 62), (15, 79), (16, 23), (16, 53), (16, 58), (17, 33), (17, 51), (17, 74), (18, 37), (19, 39), (19, 47), (19, 72), (20, 50), (21, 24), (21, 26), (21, 57), (21, 76), (22, 36), (22, 50), (22, 67), (23, 30), (23, 38), (23, 39), (23, 41), (23, 47), (23, 48), (23, 57), (23, 70), (23, 73), (23, 76), (23, 77), (24, 31), (24, 36), (25, 45), (25, 55), (25, 71), (26, 36), (26, 37), (27, 40), (27, 54), (27, 66), (28, 38), (28, 41), (28, 49), (28, 68), (29, 33), (29, 69), (30, 45), (30, 55), (31, 60), (31, 76), (31, 77), (32, 46), (32, 63), (32, 78), (33, 65), (34, 43), (34, 64), (34, 71), (35, 43), (35, 62), (35, 79), (36, 79), (37, 48), (37, 57), (38, 45), (39, 53), (40, 50), (40, 59), (40, 67), (42, 43), (42, 54), (42, 71), (44, 54), (44, 55), (44, 58), (44, 71), (45, 68), (46, 52), (47, 75), (50, 63), (51, 60), (51, 73), (51, 77), (52, 56), (52, 61), (52, 69), (56, 64), (59, 63), (59, 66), (64, 69), (65, 74), (65, 75), (65, 78), (67, 79), (70, 74), (70, 75), (72, 75), (72, 78), (73, 74)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
) := by
  rintro E rfl ⟨col, proper⟩
  apply block1 col
  · exact proper (0, 29) (by decide +kernel)
  · exact proper (0, 43) (by decide +kernel)
  · exact proper (0, 62) (by decide +kernel)
  · exact proper (0, 64) (by decide +kernel)
  · exact proper (1, 33) (by decide +kernel)
  · exact proper (1, 46) (by decide +kernel)
  · exact proper (1, 69) (by decide +kernel)
  · exact proper (1, 78) (by decide +kernel)
  · exact proper (2, 17) (by decide +kernel)
  · exact proper (2, 29) (by decide +kernel)
  · exact proper (2, 60) (by decide +kernel)
  · exact proper (2, 62) (by decide +kernel)
  · exact proper (3, 8) (by decide +kernel)
  · exact proper (3, 47) (by decide +kernel)
  · exact proper (3, 77) (by decide +kernel)
  · exact proper (4, 10) (by decide +kernel)
  · exact proper (4, 19) (by decide +kernel)
  · exact proper (4, 53) (by decide +kernel)
  · exact proper (4, 66) (by decide +kernel)
  · exact proper (5, 18) (by decide +kernel)
  · exact proper (5, 20) (by decide +kernel)
  · exact proper (5, 49) (by decide +kernel)
  · exact proper (5, 61) (by decide +kernel)
  · exact proper (6, 18) (by decide +kernel)
  · exact proper (6, 20) (by decide +kernel)
  · exact proper (6, 22) (by decide +kernel)
  · exact proper (6, 26) (by decide +kernel)
  · exact proper (7, 27) (by decide +kernel)
  · exact proper (7, 35) (by decide +kernel)
  · exact proper (7, 42) (by decide +kernel)
  · exact proper (7, 67) (by decide +kernel)
  · exact proper (8, 23) (by decide +kernel)
  · exact proper (8, 55) (by decide +kernel)
  · exact proper (8, 58) (by decide +kernel)
  · exact proper (9, 20) (by decide +kernel)
  · exact proper (9, 46) (by decide +kernel)
  · exact proper (9, 61) (by decide +kernel)
  · exact proper (9, 63) (by decide +kernel)
  · exact proper (10, 32) (by decide +kernel)
  · exact proper (10, 59) (by decide +kernel)
  · exact proper (10, 72) (by decide +kernel)
  · exact proper (11, 18) (by decide +kernel)
  · exact proper (11, 41) (by decide +kernel)
  · exact proper (11, 48) (by decide +kernel)
  · exact proper (11, 49) (by decide +kernel)
  · exact proper (12, 25) (by decide +kernel)
  · exact proper (12, 34) (by decide +kernel)
  · exact proper (12, 56) (by decide +kernel)
  · exact proper (12, 68) (by decide +kernel)
  · exact proper (13, 53) (by decide +kernel)
  · exact proper (13, 54) (by decide +kernel)
  · exact proper (13, 58) (by decide +kernel)
  · exact proper (13, 66) (by decide +kernel)
  · exact proper (14, 49) (by decide +kernel)
  · exact proper (14, 56) (by decide +kernel)
  · exact proper (14, 61) (by decide +kernel)
  · exact proper (14, 68) (by decide +kernel)
  · exact proper (15, 24) (by decide +kernel)
  · exact proper (15, 60) (by decide +kernel)
  · exact proper (15, 62) (by decide +kernel)
  · exact proper (15, 79) (by decide +kernel)
  · exact proper (16, 23) (by decide +kernel)
  · exact proper (16, 53) (by decide +kernel)
  · exact proper (16, 58) (by decide +kernel)
  · exact proper (17, 33) (by decide +kernel)
  · exact proper (17, 51) (by decide +kernel)
  · exact proper (17, 74) (by decide +kernel)
  · exact proper (18, 37) (by decide +kernel)
  · exact proper (19, 39) (by decide +kernel)
  · exact proper (19, 47) (by decide +kernel)
  · exact proper (19, 72) (by decide +kernel)
  · exact proper (20, 50) (by decide +kernel)
  · exact proper (21, 24) (by decide +kernel)
  · exact proper (21, 26) (by decide +kernel)
  · exact proper (21, 57) (by decide +kernel)
  · exact proper (21, 76) (by decide +kernel)
  · exact proper (22, 36) (by decide +kernel)
  · exact proper (22, 50) (by decide +kernel)
  · exact proper (22, 67) (by decide +kernel)
  · exact proper (23, 30) (by decide +kernel)
  · exact proper (23, 38) (by decide +kernel)
  · exact proper (23, 39) (by decide +kernel)
  · exact proper (23, 41) (by decide +kernel)
  · exact proper (23, 47) (by decide +kernel)
  · exact proper (23, 48) (by decide +kernel)
  · exact proper (23, 57) (by decide +kernel)
  · exact proper (23, 70) (by decide +kernel)
  · exact proper (23, 73) (by decide +kernel)
  · exact proper (23, 76) (by decide +kernel)
  · exact proper (23, 77) (by decide +kernel)
  · exact proper (24, 31) (by decide +kernel)
  · exact proper (24, 36) (by decide +kernel)
  · exact proper (25, 45) (by decide +kernel)
  · exact proper (25, 55) (by decide +kernel)
  · exact proper (25, 71) (by decide +kernel)
  · exact proper (26, 36) (by decide +kernel)
  · exact proper (26, 37) (by decide +kernel)
  · exact proper (27, 40) (by decide +kernel)
  · exact proper (27, 54) (by decide +kernel)
  · exact proper (27, 66) (by decide +kernel)
  · exact proper (28, 38) (by decide +kernel)
  · exact proper (28, 41) (by decide +kernel)
  · exact proper (28, 49) (by decide +kernel)
  · exact proper (28, 68) (by decide +kernel)
  · exact proper (29, 33) (by decide +kernel)
  · exact proper (29, 69) (by decide +kernel)
  · exact proper (30, 45) (by decide +kernel)
  · exact proper (30, 55) (by decide +kernel)
  · exact proper (31, 60) (by decide +kernel)
  · exact proper (31, 76) (by decide +kernel)
  · exact proper (31, 77) (by decide +kernel)
  · exact proper (32, 46) (by decide +kernel)
  · exact proper (32, 63) (by decide +kernel)
  · exact proper (32, 78) (by decide +kernel)
  · exact proper (33, 65) (by decide +kernel)
  · exact proper (34, 43) (by decide +kernel)
  · exact proper (34, 64) (by decide +kernel)
  · exact proper (34, 71) (by decide +kernel)
  · exact proper (35, 43) (by decide +kernel)
  · exact proper (35, 62) (by decide +kernel)
  · exact proper (35, 79) (by decide +kernel)
  · exact proper (36, 79) (by decide +kernel)
  · exact proper (37, 48) (by decide +kernel)
  · exact proper (37, 57) (by decide +kernel)
  · exact proper (38, 45) (by decide +kernel)
  · exact proper (39, 53) (by decide +kernel)
  · exact proper (40, 50) (by decide +kernel)
  · exact proper (40, 59) (by decide +kernel)
  · exact proper (40, 67) (by decide +kernel)
  · exact proper (42, 43) (by decide +kernel)
  · exact proper (42, 54) (by decide +kernel)
  · exact proper (42, 71) (by decide +kernel)
  · exact proper (44, 54) (by decide +kernel)
  · exact proper (44, 55) (by decide +kernel)
  · exact proper (44, 58) (by decide +kernel)
  · exact proper (44, 71) (by decide +kernel)
  · exact proper (45, 68) (by decide +kernel)
  · exact proper (46, 52) (by decide +kernel)
  · exact proper (47, 75) (by decide +kernel)
  · exact proper (50, 63) (by decide +kernel)
  · exact proper (51, 60) (by decide +kernel)
  · exact proper (51, 73) (by decide +kernel)
  · exact proper (51, 77) (by decide +kernel)
  · exact proper (52, 56) (by decide +kernel)
  · exact proper (52, 61) (by decide +kernel)
  · exact proper (52, 69) (by decide +kernel)
  · exact proper (56, 64) (by decide +kernel)
  · exact proper (59, 63) (by decide +kernel)
  · exact proper (59, 66) (by decide +kernel)
  · exact proper (64, 69) (by decide +kernel)
  · exact proper (65, 74) (by decide +kernel)
  · exact proper (65, 75) (by decide +kernel)
  · exact proper (65, 78) (by decide +kernel)
  · exact proper (67, 79) (by decide +kernel)
  · exact proper (70, 74) (by decide +kernel)
  · exact proper (70, 75) (by decide +kernel)
  · exact proper (72, 75) (by decide +kernel)
  · exact proper (72, 78) (by decide +kernel)
  · exact proper (73, 74) (by decide +kernel)
