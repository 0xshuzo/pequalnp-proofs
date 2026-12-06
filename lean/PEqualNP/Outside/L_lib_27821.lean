import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27821

private def step (a b : Fin 3) : Int :=
  if a = b then 0 else if (a.val + 1) % 3 = b.val then 1 else -1

private theorem flip : ∀ a b : Fin 3, step b a = -step a b := by decide

private theorem square : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → c ≠ d → d ≠ a →
    step a b + step b c + step c d + step d a = 0 := by
  decide

private theorem oddStep : ∀ a b : Fin 3, a ≠ b → step a b % 2 = 1 := by decide

private theorem addZero {a b : Int} (ha : a = 0) (hb : b = 0) : a + b = 0 := by
  simp [ha, hb]

private theorem scaleZero (k : Int) {a : Int} (ha : a = 0) : k * a = 0 := by
  rw [ha, Int.mul_zero]

end PEqualNP.Outside.L_lib_27821

theorem PEqualNP.Outside.L_lib_27821 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 6), (0, 31), (0, 48), (1, 5), (1, 20), (1, 48), (2, 4), (2, 18), (2, 41), (2, 51), (3, 20), (3, 49), (3, 56), (4, 14), (4, 24), (4, 35), (5, 10), (5, 34), (6, 14), (6, 34), (6, 52), (7, 11), (7, 29), (7, 44), (7, 47), (8, 12), (8, 35), (8, 36), (8, 38), (9, 14), (9, 24), (9, 50), (9, 52), (10, 20), (10, 37), (11, 30), (11, 53), (12, 16), (12, 27), (12, 51), (13, 20), (13, 24), (13, 50), (14, 43), (15, 30), (15, 42), (15, 54), (16, 31), (16, 36), (16, 54), (17, 22), (17, 30), (17, 54), (18, 20), (18, 24), (19, 21), (19, 28), (19, 42), (19, 47), (20, 32), (20, 39), (20, 41), (20, 57), (21, 23), (21, 25), (21, 46), (22, 28), (22, 33), (22, 55), (23, 30), (23, 42), (25, 26), (25, 28), (25, 33), (26, 29), (26, 44), (26, 46), (27, 31), (27, 45), (27, 48), (28, 53), (29, 30), (30, 46), (30, 55), (31, 52), (32, 37), (32, 49), (33, 44), (33, 56), (34, 37), (34, 43), (35, 43), (35, 51), (36, 49), (36, 56), (37, 38), (38, 43), (38, 49), (39, 45), (39, 48), (40, 42), (40, 44), (40, 47), (40, 54), (41, 45), (45, 51), (47, 53), (50, 54), (50, 57), (52, 54), (53, 55), (56, 57)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE hex
  subst E
  obtain ⟨col, proper⟩ := hex
  have e0 : col 0 ≠ col 5 :=
    proper (0, 5) (List.getElem_mem (n := 0) (by decide))
  have e1 : col 5 ≠ col 1 :=
    (proper (1, 5) (List.getElem_mem (n := 4) (by decide))).symm
  have e2 : col 1 ≠ col 48 :=
    proper (1, 48) (List.getElem_mem (n := 6) (by decide))
  have e3 : col 48 ≠ col 0 :=
    (proper (0, 48) (List.getElem_mem (n := 3) (by decide))).symm
  have e4 : col 0 ≠ col 31 :=
    proper (0, 31) (List.getElem_mem (n := 2) (by decide))
  have e5 : col 31 ≠ col 27 :=
    (proper (27, 31) (List.getElem_mem (n := 78) (by decide))).symm
  have e6 : col 27 ≠ col 48 :=
    proper (27, 48) (List.getElem_mem (n := 80) (by decide))
  have e7 : col 5 ≠ col 34 :=
    proper (5, 34) (List.getElem_mem (n := 18) (by decide))
  have e8 : col 34 ≠ col 6 :=
    (proper (6, 34) (List.getElem_mem (n := 20) (by decide))).symm
  have e9 : col 6 ≠ col 0 :=
    (proper (0, 6) (List.getElem_mem (n := 1) (by decide))).symm
  have e10 : col 6 ≠ col 52 :=
    proper (6, 52) (List.getElem_mem (n := 21) (by decide))
  have e11 : col 52 ≠ col 31 :=
    (proper (31, 52) (List.getElem_mem (n := 85) (by decide))).symm
  have e12 : col 5 ≠ col 10 :=
    proper (5, 10) (List.getElem_mem (n := 17) (by decide))
  have e13 : col 10 ≠ col 20 :=
    proper (10, 20) (List.getElem_mem (n := 34) (by decide))
  have e14 : col 20 ≠ col 1 :=
    (proper (1, 20) (List.getElem_mem (n := 5) (by decide))).symm
  have e15 : col 20 ≠ col 39 :=
    proper (20, 39) (List.getElem_mem (n := 61) (by decide))
  have e16 : col 39 ≠ col 48 :=
    proper (39, 48) (List.getElem_mem (n := 100) (by decide))
  have e17 : col 2 ≠ col 18 :=
    proper (2, 18) (List.getElem_mem (n := 8) (by decide))
  have e18 : col 18 ≠ col 20 :=
    proper (18, 20) (List.getElem_mem (n := 54) (by decide))
  have e19 : col 20 ≠ col 41 :=
    proper (20, 41) (List.getElem_mem (n := 62) (by decide))
  have e20 : col 41 ≠ col 2 :=
    (proper (2, 41) (List.getElem_mem (n := 9) (by decide))).symm
  have e21 : col 2 ≠ col 4 :=
    proper (2, 4) (List.getElem_mem (n := 7) (by decide))
  have e22 : col 4 ≠ col 24 :=
    proper (4, 24) (List.getElem_mem (n := 15) (by decide))
  have e23 : col 24 ≠ col 18 :=
    (proper (18, 24) (List.getElem_mem (n := 55) (by decide))).symm
  have e24 : col 4 ≠ col 35 :=
    proper (4, 35) (List.getElem_mem (n := 16) (by decide))
  have e25 : col 35 ≠ col 51 :=
    proper (35, 51) (List.getElem_mem (n := 93) (by decide))
  have e26 : col 51 ≠ col 2 :=
    (proper (2, 51) (List.getElem_mem (n := 10) (by decide))).symm
  have e27 : col 41 ≠ col 45 :=
    proper (41, 45) (List.getElem_mem (n := 105) (by decide))
  have e28 : col 45 ≠ col 51 :=
    proper (45, 51) (List.getElem_mem (n := 106) (by decide))
  have e29 : col 3 ≠ col 20 :=
    proper (3, 20) (List.getElem_mem (n := 11) (by decide))
  have e30 : col 20 ≠ col 32 :=
    proper (20, 32) (List.getElem_mem (n := 60) (by decide))
  have e31 : col 32 ≠ col 49 :=
    proper (32, 49) (List.getElem_mem (n := 87) (by decide))
  have e32 : col 49 ≠ col 3 :=
    (proper (3, 49) (List.getElem_mem (n := 12) (by decide))).symm
  have e33 : col 49 ≠ col 36 :=
    (proper (36, 49) (List.getElem_mem (n := 94) (by decide))).symm
  have e34 : col 36 ≠ col 56 :=
    proper (36, 56) (List.getElem_mem (n := 95) (by decide))
  have e35 : col 56 ≠ col 3 :=
    (proper (3, 56) (List.getElem_mem (n := 13) (by decide))).symm
  have e36 : col 20 ≠ col 57 :=
    proper (20, 57) (List.getElem_mem (n := 63) (by decide))
  have e37 : col 57 ≠ col 56 :=
    (proper (56, 57) (List.getElem_mem (n := 112) (by decide))).symm
  have e38 : col 4 ≠ col 14 :=
    proper (4, 14) (List.getElem_mem (n := 14) (by decide))
  have e39 : col 14 ≠ col 9 :=
    (proper (9, 14) (List.getElem_mem (n := 30) (by decide))).symm
  have e40 : col 9 ≠ col 24 :=
    proper (9, 24) (List.getElem_mem (n := 31) (by decide))
  have e41 : col 14 ≠ col 43 :=
    proper (14, 43) (List.getElem_mem (n := 44) (by decide))
  have e42 : col 43 ≠ col 35 :=
    (proper (35, 43) (List.getElem_mem (n := 92) (by decide))).symm
  have e43 : col 10 ≠ col 37 :=
    proper (10, 37) (List.getElem_mem (n := 35) (by decide))
  have e44 : col 37 ≠ col 34 :=
    (proper (34, 37) (List.getElem_mem (n := 90) (by decide))).symm
  have e45 : col 6 ≠ col 14 :=
    proper (6, 14) (List.getElem_mem (n := 19) (by decide))
  have e46 : col 9 ≠ col 52 :=
    proper (9, 52) (List.getElem_mem (n := 33) (by decide))
  have e47 : col 43 ≠ col 34 :=
    (proper (34, 43) (List.getElem_mem (n := 91) (by decide))).symm
  have e48 : col 8 ≠ col 12 :=
    proper (8, 12) (List.getElem_mem (n := 26) (by decide))
  have e49 : col 12 ≠ col 16 :=
    proper (12, 16) (List.getElem_mem (n := 38) (by decide))
  have e50 : col 16 ≠ col 36 :=
    proper (16, 36) (List.getElem_mem (n := 49) (by decide))
  have e51 : col 36 ≠ col 8 :=
    (proper (8, 36) (List.getElem_mem (n := 28) (by decide))).symm
  have e52 : col 8 ≠ col 35 :=
    proper (8, 35) (List.getElem_mem (n := 27) (by decide))
  have e53 : col 43 ≠ col 38 :=
    (proper (38, 43) (List.getElem_mem (n := 97) (by decide))).symm
  have e54 : col 38 ≠ col 8 :=
    (proper (8, 38) (List.getElem_mem (n := 29) (by decide))).symm
  have e55 : col 49 ≠ col 38 :=
    (proper (38, 49) (List.getElem_mem (n := 98) (by decide))).symm
  have e56 : col 12 ≠ col 51 :=
    proper (12, 51) (List.getElem_mem (n := 40) (by decide))
  have e57 : col 24 ≠ col 13 :=
    (proper (13, 24) (List.getElem_mem (n := 42) (by decide))).symm
  have e58 : col 13 ≠ col 50 :=
    proper (13, 50) (List.getElem_mem (n := 43) (by decide))
  have e59 : col 50 ≠ col 9 :=
    (proper (9, 50) (List.getElem_mem (n := 32) (by decide))).symm
  have e60 : col 50 ≠ col 54 :=
    proper (50, 54) (List.getElem_mem (n := 108) (by decide))
  have e61 : col 54 ≠ col 52 :=
    (proper (52, 54) (List.getElem_mem (n := 110) (by decide))).symm
  have e62 : col 32 ≠ col 37 :=
    proper (32, 37) (List.getElem_mem (n := 86) (by decide))
  have e63 : col 16 ≠ col 31 :=
    proper (16, 31) (List.getElem_mem (n := 48) (by decide))
  have e64 : col 27 ≠ col 12 :=
    (proper (12, 27) (List.getElem_mem (n := 39) (by decide))).symm
  have e65 : col 27 ≠ col 45 :=
    proper (27, 45) (List.getElem_mem (n := 79) (by decide))
  have e66 : col 13 ≠ col 20 :=
    proper (13, 20) (List.getElem_mem (n := 41) (by decide))
  have e67 : col 57 ≠ col 50 :=
    (proper (50, 57) (List.getElem_mem (n := 109) (by decide))).symm
  have e68 : col 54 ≠ col 16 :=
    (proper (16, 54) (List.getElem_mem (n := 50) (by decide))).symm
  have e69 : col 39 ≠ col 45 :=
    proper (39, 45) (List.getElem_mem (n := 99) (by decide))
  have e70 : col 37 ≠ col 38 :=
    proper (37, 38) (List.getElem_mem (n := 96) (by decide))
  have e71 : col 7 ≠ col 29 :=
    proper (7, 29) (List.getElem_mem (n := 23) (by decide))
  have e72 : col 29 ≠ col 26 :=
    (proper (26, 29) (List.getElem_mem (n := 75) (by decide))).symm
  have e73 : col 26 ≠ col 44 :=
    proper (26, 44) (List.getElem_mem (n := 76) (by decide))
  have e74 : col 44 ≠ col 7 :=
    (proper (7, 44) (List.getElem_mem (n := 24) (by decide))).symm
  have e75 : col 7 ≠ col 11 :=
    proper (7, 11) (List.getElem_mem (n := 22) (by decide))
  have e76 : col 11 ≠ col 30 :=
    proper (11, 30) (List.getElem_mem (n := 36) (by decide))
  have e77 : col 30 ≠ col 29 :=
    (proper (29, 30) (List.getElem_mem (n := 82) (by decide))).symm
  have e78 : col 44 ≠ col 40 :=
    (proper (40, 44) (List.getElem_mem (n := 102) (by decide))).symm
  have e79 : col 40 ≠ col 47 :=
    proper (40, 47) (List.getElem_mem (n := 103) (by decide))
  have e80 : col 47 ≠ col 7 :=
    (proper (7, 47) (List.getElem_mem (n := 25) (by decide))).symm
  have e81 : col 11 ≠ col 53 :=
    proper (11, 53) (List.getElem_mem (n := 37) (by decide))
  have e82 : col 53 ≠ col 47 :=
    (proper (47, 53) (List.getElem_mem (n := 107) (by decide))).symm
  have e83 : col 30 ≠ col 55 :=
    proper (30, 55) (List.getElem_mem (n := 84) (by decide))
  have e84 : col 55 ≠ col 53 :=
    (proper (53, 55) (List.getElem_mem (n := 111) (by decide))).symm
  have e85 : col 15 ≠ col 30 :=
    proper (15, 30) (List.getElem_mem (n := 45) (by decide))
  have e86 : col 30 ≠ col 17 :=
    (proper (17, 30) (List.getElem_mem (n := 52) (by decide))).symm
  have e87 : col 17 ≠ col 54 :=
    proper (17, 54) (List.getElem_mem (n := 53) (by decide))
  have e88 : col 54 ≠ col 15 :=
    (proper (15, 54) (List.getElem_mem (n := 47) (by decide))).symm
  have e89 : col 30 ≠ col 23 :=
    (proper (23, 30) (List.getElem_mem (n := 70) (by decide))).symm
  have e90 : col 23 ≠ col 42 :=
    proper (23, 42) (List.getElem_mem (n := 71) (by decide))
  have e91 : col 42 ≠ col 15 :=
    (proper (15, 42) (List.getElem_mem (n := 46) (by decide))).symm
  have e92 : col 42 ≠ col 40 :=
    (proper (40, 42) (List.getElem_mem (n := 101) (by decide))).symm
  have e93 : col 40 ≠ col 54 :=
    proper (40, 54) (List.getElem_mem (n := 104) (by decide))
  have e94 : col 17 ≠ col 22 :=
    proper (17, 22) (List.getElem_mem (n := 51) (by decide))
  have e95 : col 22 ≠ col 33 :=
    proper (22, 33) (List.getElem_mem (n := 68) (by decide))
  have e96 : col 22 ≠ col 55 :=
    proper (22, 55) (List.getElem_mem (n := 69) (by decide))
  have e97 : col 19 ≠ col 21 :=
    proper (19, 21) (List.getElem_mem (n := 56) (by decide))
  have e98 : col 21 ≠ col 23 :=
    proper (21, 23) (List.getElem_mem (n := 64) (by decide))
  have e99 : col 42 ≠ col 19 :=
    (proper (19, 42) (List.getElem_mem (n := 58) (by decide))).symm
  have e100 : col 21 ≠ col 25 :=
    proper (21, 25) (List.getElem_mem (n := 65) (by decide))
  have e101 : col 25 ≠ col 28 :=
    proper (25, 28) (List.getElem_mem (n := 73) (by decide))
  have e102 : col 28 ≠ col 19 :=
    (proper (19, 28) (List.getElem_mem (n := 57) (by decide))).symm
  have e103 : col 47 ≠ col 19 :=
    (proper (19, 47) (List.getElem_mem (n := 59) (by decide))).symm
  have e104 : col 28 ≠ col 53 :=
    proper (28, 53) (List.getElem_mem (n := 81) (by decide))
  have e105 : col 25 ≠ col 26 :=
    proper (25, 26) (List.getElem_mem (n := 72) (by decide))
  have e106 : col 26 ≠ col 46 :=
    proper (26, 46) (List.getElem_mem (n := 77) (by decide))
  have e107 : col 46 ≠ col 21 :=
    (proper (21, 46) (List.getElem_mem (n := 66) (by decide))).symm
  have e108 : col 30 ≠ col 46 :=
    proper (30, 46) (List.getElem_mem (n := 83) (by decide))
  have e109 : col 22 ≠ col 28 :=
    proper (22, 28) (List.getElem_mem (n := 67) (by decide))
  have e110 : col 25 ≠ col 33 :=
    proper (25, 33) (List.getElem_mem (n := 74) (by decide))
  have e111 : col 44 ≠ col 33 :=
    (proper (33, 44) (List.getElem_mem (n := 88) (by decide))).symm
  have e112 : col 56 ≠ col 33 :=
    (proper (33, 56) (List.getElem_mem (n := 89) (by decide))).symm
  have same0 : col 54 = col 56 := by
    by_contra extra0
    have q0 := PEqualNP.Outside.L_lib_27821.square (col 0) (col 5) (col 1) (col 48)
      e0 e1 e2 e3
    rw [PEqualNP.Outside.L_lib_27821.flip (col 1) (col 5),
      PEqualNP.Outside.L_lib_27821.flip (col 0) (col 48)] at q0
    have q1 := PEqualNP.Outside.L_lib_27821.square (col 0) (col 31) (col 27) (col 48)
      e4 e5 e6 e3
    rw [PEqualNP.Outside.L_lib_27821.flip (col 27) (col 31),
      PEqualNP.Outside.L_lib_27821.flip (col 0) (col 48)] at q1
    have q2 := PEqualNP.Outside.L_lib_27821.square (col 0) (col 5) (col 34) (col 6)
      e0 e7 e8 e9
    rw [PEqualNP.Outside.L_lib_27821.flip (col 6) (col 34),
      PEqualNP.Outside.L_lib_27821.flip (col 0) (col 6)] at q2
    have q3 := PEqualNP.Outside.L_lib_27821.square (col 0) (col 6) (col 52) (col 31)
      (Ne.symm e9) e10 e11 (Ne.symm e4)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 31) (col 52),
      PEqualNP.Outside.L_lib_27821.flip (col 0) (col 31)] at q3
    have q4 := PEqualNP.Outside.L_lib_27821.square (col 1) (col 5) (col 10) (col 20)
      (Ne.symm e1) e12 e13 e14
    rw [PEqualNP.Outside.L_lib_27821.flip (col 1) (col 20)] at q4
    have q5 := PEqualNP.Outside.L_lib_27821.square (col 1) (col 20) (col 39) (col 48)
      (Ne.symm e14) e15 e16 (Ne.symm e2)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 1) (col 48)] at q5
    have q6 := PEqualNP.Outside.L_lib_27821.square (col 2) (col 18) (col 20) (col 41)
      e17 e18 e19 e20
    rw [PEqualNP.Outside.L_lib_27821.flip (col 2) (col 41)] at q6
    have q7 := PEqualNP.Outside.L_lib_27821.square (col 2) (col 4) (col 24) (col 18)
      e21 e22 e23 (Ne.symm e17)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 18) (col 24),
      PEqualNP.Outside.L_lib_27821.flip (col 2) (col 18)] at q7
    have q8 := PEqualNP.Outside.L_lib_27821.square (col 2) (col 4) (col 35) (col 51)
      e21 e24 e25 e26
    rw [PEqualNP.Outside.L_lib_27821.flip (col 2) (col 51)] at q8
    have q9 := PEqualNP.Outside.L_lib_27821.square (col 2) (col 41) (col 45) (col 51)
      (Ne.symm e20) e27 e28 e26
    rw [PEqualNP.Outside.L_lib_27821.flip (col 2) (col 51)] at q9
    have q10 := PEqualNP.Outside.L_lib_27821.square (col 3) (col 20) (col 32) (col 49)
      e29 e30 e31 e32
    rw [PEqualNP.Outside.L_lib_27821.flip (col 3) (col 49)] at q10
    have q11 := PEqualNP.Outside.L_lib_27821.square (col 3) (col 49) (col 36) (col 56)
      (Ne.symm e32) e33 e34 e35
    rw [PEqualNP.Outside.L_lib_27821.flip (col 36) (col 49),
      PEqualNP.Outside.L_lib_27821.flip (col 3) (col 56)] at q11
    have q12 := PEqualNP.Outside.L_lib_27821.square (col 3) (col 20) (col 57) (col 56)
      e29 e36 e37 e35
    rw [PEqualNP.Outside.L_lib_27821.flip (col 56) (col 57),
      PEqualNP.Outside.L_lib_27821.flip (col 3) (col 56)] at q12
    have q13 := PEqualNP.Outside.L_lib_27821.square (col 4) (col 14) (col 9) (col 24)
      e38 e39 e40 (Ne.symm e22)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 9) (col 14),
      PEqualNP.Outside.L_lib_27821.flip (col 4) (col 24)] at q13
    have q14 := PEqualNP.Outside.L_lib_27821.square (col 4) (col 14) (col 43) (col 35)
      e38 e41 e42 (Ne.symm e24)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 35) (col 43),
      PEqualNP.Outside.L_lib_27821.flip (col 4) (col 35)] at q14
    have q15 := PEqualNP.Outside.L_lib_27821.square (col 5) (col 10) (col 37) (col 34)
      e12 e43 e44 (Ne.symm e7)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 34) (col 37),
      PEqualNP.Outside.L_lib_27821.flip (col 5) (col 34)] at q15
    have q16 := PEqualNP.Outside.L_lib_27821.square (col 6) (col 14) (col 9) (col 52)
      e45 e39 e46 (Ne.symm e10)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 9) (col 14),
      PEqualNP.Outside.L_lib_27821.flip (col 6) (col 52)] at q16
    have q17 := PEqualNP.Outside.L_lib_27821.square (col 6) (col 14) (col 43) (col 34)
      e45 e41 e47 e8
    rw [PEqualNP.Outside.L_lib_27821.flip (col 34) (col 43),
      PEqualNP.Outside.L_lib_27821.flip (col 6) (col 34)] at q17
    have q18 := PEqualNP.Outside.L_lib_27821.square (col 8) (col 12) (col 16) (col 36)
      e48 e49 e50 e51
    rw [PEqualNP.Outside.L_lib_27821.flip (col 8) (col 36)] at q18
    have q19 := PEqualNP.Outside.L_lib_27821.square (col 8) (col 35) (col 43) (col 38)
      e52 (Ne.symm e42) e53 e54
    rw [PEqualNP.Outside.L_lib_27821.flip (col 38) (col 43),
      PEqualNP.Outside.L_lib_27821.flip (col 8) (col 38)] at q19
    have q20 := PEqualNP.Outside.L_lib_27821.square (col 8) (col 36) (col 49) (col 38)
      (Ne.symm e51) (Ne.symm e33) e55 e54
    rw [PEqualNP.Outside.L_lib_27821.flip (col 38) (col 49),
      PEqualNP.Outside.L_lib_27821.flip (col 8) (col 38)] at q20
    have q21 := PEqualNP.Outside.L_lib_27821.square (col 8) (col 12) (col 51) (col 35)
      e48 e56 (Ne.symm e25) (Ne.symm e52)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 35) (col 51),
      PEqualNP.Outside.L_lib_27821.flip (col 8) (col 35)] at q21
    have q22 := PEqualNP.Outside.L_lib_27821.square (col 9) (col 24) (col 13) (col 50)
      e40 e57 e58 e59
    rw [PEqualNP.Outside.L_lib_27821.flip (col 13) (col 24),
      PEqualNP.Outside.L_lib_27821.flip (col 9) (col 50)] at q22
    have q23 := PEqualNP.Outside.L_lib_27821.square (col 9) (col 50) (col 54) (col 52)
      (Ne.symm e59) e60 e61 (Ne.symm e46)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 52) (col 54),
      PEqualNP.Outside.L_lib_27821.flip (col 9) (col 52)] at q23
    have q24 := PEqualNP.Outside.L_lib_27821.square (col 10) (col 20) (col 32) (col 37)
      e13 e30 e62 (Ne.symm e43)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 10) (col 37)] at q24
    have q25 := PEqualNP.Outside.L_lib_27821.square (col 12) (col 16) (col 31) (col 27)
      e49 e63 e5 e64
    rw [PEqualNP.Outside.L_lib_27821.flip (col 27) (col 31),
      PEqualNP.Outside.L_lib_27821.flip (col 12) (col 27)] at q25
    have q26 := PEqualNP.Outside.L_lib_27821.square (col 12) (col 27) (col 45) (col 51)
      (Ne.symm e64) e65 e28 (Ne.symm e56)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 12) (col 51)] at q26
    have q27 := PEqualNP.Outside.L_lib_27821.square (col 13) (col 20) (col 18) (col 24)
      e66 (Ne.symm e18) (Ne.symm e23) e57
    rw [PEqualNP.Outside.L_lib_27821.flip (col 18) (col 20),
      PEqualNP.Outside.L_lib_27821.flip (col 13) (col 24)] at q27
    have q28 := PEqualNP.Outside.L_lib_27821.square (col 13) (col 20) (col 57) (col 50)
      e66 e36 e67 (Ne.symm e58)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 50) (col 57),
      PEqualNP.Outside.L_lib_27821.flip (col 13) (col 50)] at q28
    have q29 := PEqualNP.Outside.L_lib_27821.square (col 16) (col 31) (col 52) (col 54)
      e63 (Ne.symm e11) (Ne.symm e61) e68
    rw [PEqualNP.Outside.L_lib_27821.flip (col 16) (col 54)] at q29
    have q30 := PEqualNP.Outside.L_lib_27821.square (col 16) (col 36) (col 56) (col 54)
      e50 e34 (Ne.symm extra0) e68
    rw [PEqualNP.Outside.L_lib_27821.flip (col 54) (col 56),
      PEqualNP.Outside.L_lib_27821.flip (col 16) (col 54)] at q30
    have q31 := PEqualNP.Outside.L_lib_27821.square (col 20) (col 39) (col 45) (col 41)
      e15 e69 (Ne.symm e27) (Ne.symm e19)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 41) (col 45),
      PEqualNP.Outside.L_lib_27821.flip (col 20) (col 41)] at q31
    have q32 := PEqualNP.Outside.L_lib_27821.square (col 27) (col 45) (col 39) (col 48)
      e65 (Ne.symm e69) e16 (Ne.symm e6)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 39) (col 45),
      PEqualNP.Outside.L_lib_27821.flip (col 27) (col 48)] at q32
    have q33 := PEqualNP.Outside.L_lib_27821.square (col 32) (col 37) (col 38) (col 49)
      e62 e70 (Ne.symm e55) (Ne.symm e31)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 32) (col 49)] at q33
    have q34 := PEqualNP.Outside.L_lib_27821.square (col 34) (col 37) (col 38) (col 43)
      (Ne.symm e44) e70 (Ne.symm e53) e47
    rw [PEqualNP.Outside.L_lib_27821.flip (col 34) (col 43)] at q34
    have q35 := PEqualNP.Outside.L_lib_27821.square (col 50) (col 54) (col 56) (col 57)
      e60 extra0 (Ne.symm e37) e67
    rw [PEqualNP.Outside.L_lib_27821.flip (col 50) (col 57)] at q35
    let d0 := PEqualNP.Outside.L_lib_27821.step (col 20) (col 41)
    let d1 := PEqualNP.Outside.L_lib_27821.step (col 20) (col 57)
    let d2 := PEqualNP.Outside.L_lib_27821.step (col 35) (col 43)
    let d3 := PEqualNP.Outside.L_lib_27821.step (col 35) (col 51)
    let d4 := PEqualNP.Outside.L_lib_27821.step (col 36) (col 49)
    let d5 := PEqualNP.Outside.L_lib_27821.step (col 36) (col 56)
    let d6 := PEqualNP.Outside.L_lib_27821.step (col 38) (col 43)
    let d7 := PEqualNP.Outside.L_lib_27821.step (col 38) (col 49)
    let d8 := PEqualNP.Outside.L_lib_27821.step (col 41) (col 45)
    let d9 := PEqualNP.Outside.L_lib_27821.step (col 45) (col 51)
    let d10 := PEqualNP.Outside.L_lib_27821.step (col 56) (col 57)
    have total := 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero q0 (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q1)) 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q2) (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q3))) 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero q4 q5) 
      (PEqualNP.Outside.L_lib_27821.addZero q6 q7))) 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q8) q9) 
      (PEqualNP.Outside.L_lib_27821.addZero q10 q11)) 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q12) q13) 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q14) (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q15))))) 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q16) q17) 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q18) q19)) 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q20) q21) 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q22) (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q23)))) 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q24) q25) 
      (PEqualNP.Outside.L_lib_27821.addZero q26 q27)) 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q28) (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q29)) 
      (PEqualNP.Outside.L_lib_27821.addZero q30 (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q31)))))) 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q32) q33) 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q34) q35)))
    clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 q32 q33 q34 q35
    have closed : d0 - d1 + d2 - d3 - d4 + d5 - d6 + d7 + d8 + d9 + d10 = 0 := by omega
    clear total
    have odd0 := PEqualNP.Outside.L_lib_27821.oddStep (col 20) (col 41) e19
    have odd1 := PEqualNP.Outside.L_lib_27821.oddStep (col 20) (col 57) e36
    have odd2 := PEqualNP.Outside.L_lib_27821.oddStep (col 35) (col 43) (Ne.symm e42)
    have odd3 := PEqualNP.Outside.L_lib_27821.oddStep (col 35) (col 51) e25
    have odd4 := PEqualNP.Outside.L_lib_27821.oddStep (col 36) (col 49) (Ne.symm e33)
    have odd5 := PEqualNP.Outside.L_lib_27821.oddStep (col 36) (col 56) e34
    have odd6 := PEqualNP.Outside.L_lib_27821.oddStep (col 38) (col 43) (Ne.symm e53)
    have odd7 := PEqualNP.Outside.L_lib_27821.oddStep (col 38) (col 49) (Ne.symm e55)
    have odd8 := PEqualNP.Outside.L_lib_27821.oddStep (col 41) (col 45) e27
    have odd9 := PEqualNP.Outside.L_lib_27821.oddStep (col 45) (col 51) e28
    have odd10 := PEqualNP.Outside.L_lib_27821.oddStep (col 56) (col 57) (Ne.symm e37)
    omega
  have same1 : col 54 = col 33 := by
    by_contra extra0
    have q0 := PEqualNP.Outside.L_lib_27821.square (col 7) (col 29) (col 26) (col 44)
      e71 e72 e73 e74
    rw [PEqualNP.Outside.L_lib_27821.flip (col 26) (col 29),
      PEqualNP.Outside.L_lib_27821.flip (col 7) (col 44)] at q0
    have q1 := PEqualNP.Outside.L_lib_27821.square (col 7) (col 11) (col 30) (col 29)
      e75 e76 e77 (Ne.symm e71)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 29) (col 30),
      PEqualNP.Outside.L_lib_27821.flip (col 7) (col 29)] at q1
    have q2 := PEqualNP.Outside.L_lib_27821.square (col 7) (col 44) (col 40) (col 47)
      (Ne.symm e74) e78 e79 e80
    rw [PEqualNP.Outside.L_lib_27821.flip (col 40) (col 44),
      PEqualNP.Outside.L_lib_27821.flip (col 7) (col 47)] at q2
    have q3 := PEqualNP.Outside.L_lib_27821.square (col 7) (col 11) (col 53) (col 47)
      e75 e81 e82 e80
    rw [PEqualNP.Outside.L_lib_27821.flip (col 47) (col 53),
      PEqualNP.Outside.L_lib_27821.flip (col 7) (col 47)] at q3
    have q4 := PEqualNP.Outside.L_lib_27821.square (col 11) (col 30) (col 55) (col 53)
      e76 e83 e84 (Ne.symm e81)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 53) (col 55),
      PEqualNP.Outside.L_lib_27821.flip (col 11) (col 53)] at q4
    have q5 := PEqualNP.Outside.L_lib_27821.square (col 15) (col 30) (col 17) (col 54)
      e85 e86 e87 e88
    rw [PEqualNP.Outside.L_lib_27821.flip (col 17) (col 30),
      PEqualNP.Outside.L_lib_27821.flip (col 15) (col 54)] at q5
    have q6 := PEqualNP.Outside.L_lib_27821.square (col 15) (col 30) (col 23) (col 42)
      e85 e89 e90 e91
    rw [PEqualNP.Outside.L_lib_27821.flip (col 23) (col 30),
      PEqualNP.Outside.L_lib_27821.flip (col 15) (col 42)] at q6
    have q7 := PEqualNP.Outside.L_lib_27821.square (col 15) (col 42) (col 40) (col 54)
      (Ne.symm e91) e92 e93 e88
    rw [PEqualNP.Outside.L_lib_27821.flip (col 40) (col 42),
      PEqualNP.Outside.L_lib_27821.flip (col 15) (col 54)] at q7
    have q8 := PEqualNP.Outside.L_lib_27821.square (col 17) (col 22) (col 33) (col 54)
      e94 e95 (Ne.symm extra0) (Ne.symm e87)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 17) (col 54)] at q8
    have q9 := PEqualNP.Outside.L_lib_27821.square (col 17) (col 22) (col 55) (col 30)
      e94 e96 (Ne.symm e83) e86
    rw [PEqualNP.Outside.L_lib_27821.flip (col 30) (col 55),
      PEqualNP.Outside.L_lib_27821.flip (col 17) (col 30)] at q9
    have q10 := PEqualNP.Outside.L_lib_27821.square (col 19) (col 21) (col 23) (col 42)
      e97 e98 e90 e99
    rw [PEqualNP.Outside.L_lib_27821.flip (col 19) (col 42)] at q10
    have q11 := PEqualNP.Outside.L_lib_27821.square (col 19) (col 21) (col 25) (col 28)
      e97 e100 e101 e102
    rw [PEqualNP.Outside.L_lib_27821.flip (col 19) (col 28)] at q11
    have q12 := PEqualNP.Outside.L_lib_27821.square (col 19) (col 42) (col 40) (col 47)
      (Ne.symm e99) e92 e79 e103
    rw [PEqualNP.Outside.L_lib_27821.flip (col 40) (col 42),
      PEqualNP.Outside.L_lib_27821.flip (col 19) (col 47)] at q12
    have q13 := PEqualNP.Outside.L_lib_27821.square (col 19) (col 28) (col 53) (col 47)
      (Ne.symm e102) e104 e82 e103
    rw [PEqualNP.Outside.L_lib_27821.flip (col 47) (col 53),
      PEqualNP.Outside.L_lib_27821.flip (col 19) (col 47)] at q13
    have q14 := PEqualNP.Outside.L_lib_27821.square (col 21) (col 25) (col 26) (col 46)
      e100 e105 e106 e107
    rw [PEqualNP.Outside.L_lib_27821.flip (col 21) (col 46)] at q14
    have q15 := PEqualNP.Outside.L_lib_27821.square (col 21) (col 23) (col 30) (col 46)
      e98 (Ne.symm e89) e108 e107
    rw [PEqualNP.Outside.L_lib_27821.flip (col 21) (col 46)] at q15
    have q16 := PEqualNP.Outside.L_lib_27821.square (col 22) (col 28) (col 25) (col 33)
      e109 (Ne.symm e101) e110 (Ne.symm e95)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 25) (col 28),
      PEqualNP.Outside.L_lib_27821.flip (col 22) (col 33)] at q16
    have q17 := PEqualNP.Outside.L_lib_27821.square (col 22) (col 28) (col 53) (col 55)
      e109 e104 (Ne.symm e84) (Ne.symm e96)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 22) (col 55)] at q17
    have q18 := PEqualNP.Outside.L_lib_27821.square (col 25) (col 26) (col 44) (col 33)
      e105 e73 e111 (Ne.symm e110)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 33) (col 44),
      PEqualNP.Outside.L_lib_27821.flip (col 25) (col 33)] at q18
    have q19 := PEqualNP.Outside.L_lib_27821.square (col 26) (col 29) (col 30) (col 46)
      (Ne.symm e72) (Ne.symm e77) e108 (Ne.symm e106)
    rw [PEqualNP.Outside.L_lib_27821.flip (col 26) (col 46)] at q19
    have q20 := PEqualNP.Outside.L_lib_27821.square (col 33) (col 44) (col 40) (col 54)
      (Ne.symm e111) e78 e93 extra0
    rw [PEqualNP.Outside.L_lib_27821.flip (col 40) (col 44),
      PEqualNP.Outside.L_lib_27821.flip (col 33) (col 54)] at q20
    let d0 := PEqualNP.Outside.L_lib_27821.step (col 25) (col 28)
    let d1 := PEqualNP.Outside.L_lib_27821.step (col 25) (col 33)
    let d2 := PEqualNP.Outside.L_lib_27821.step (col 28) (col 53)
    let d3 := PEqualNP.Outside.L_lib_27821.step (col 33) (col 54)
    let d4 := PEqualNP.Outside.L_lib_27821.step (col 40) (col 47)
    let d5 := PEqualNP.Outside.L_lib_27821.step (col 40) (col 54)
    let d6 := PEqualNP.Outside.L_lib_27821.step (col 47) (col 53)
    have total := 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q0) (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q1)) 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q2) q3)) 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero q4 (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q5)) 
      (PEqualNP.Outside.L_lib_27821.addZero q6 q7))) 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q8) q9) 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q10) q11)) 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q12) q13) 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q14) q15)))) 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero 
      (PEqualNP.Outside.L_lib_27821.addZero (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q16) q17) 
      (PEqualNP.Outside.L_lib_27821.addZero q18 (PEqualNP.Outside.L_lib_27821.scaleZero (-1) q19))) q20))
    clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20
    have closed : d0 - d1 + d2 - d3 - d4 + d5 - d6 = 0 := by omega
    clear total
    have odd0 := PEqualNP.Outside.L_lib_27821.oddStep (col 25) (col 28) e101
    have odd1 := PEqualNP.Outside.L_lib_27821.oddStep (col 25) (col 33) e110
    have odd2 := PEqualNP.Outside.L_lib_27821.oddStep (col 28) (col 53) e104
    have odd3 := PEqualNP.Outside.L_lib_27821.oddStep (col 33) (col 54) (Ne.symm extra0)
    have odd4 := PEqualNP.Outside.L_lib_27821.oddStep (col 40) (col 47) e79
    have odd5 := PEqualNP.Outside.L_lib_27821.oddStep (col 40) (col 54) e93
    have odd6 := PEqualNP.Outside.L_lib_27821.oddStep (col 47) (col 53) (Ne.symm e82)
    omega
  exact e112 (same0.symm.trans same1)
