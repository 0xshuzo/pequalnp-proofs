import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27639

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

end PEqualNP.Outside.L_lib_27639

theorem PEqualNP.Outside.L_lib_27639 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 9), (0, 28), (0, 30), (0, 42), (1, 41), (1, 44), (1, 47), (1, 50), (2, 4), (2, 29), (2, 39), (3, 13), (3, 15), (3, 37), (3, 51), (4, 14), (4, 19), (4, 46), (5, 23), (5, 35), (5, 37), (5, 51), (6, 23), (6, 37), (6, 49), (6, 53), (7, 15), (7, 18), (7, 25), (7, 33), (8, 26), (8, 28), (8, 29), (8, 42), (9, 31), (9, 41), (9, 44), (10, 27), (10, 30), (10, 39), (11, 17), (11, 31), (11, 40), (11, 48), (12, 18), (12, 38), (12, 45), (13, 20), (13, 25), (13, 33), (14, 26), (14, 29), (14, 43), (15, 25), (15, 39), (16, 26), (16, 43), (16, 44), (16, 47), (17, 24), (17, 47), (17, 50), (18, 20), (18, 33), (19, 38), (19, 43), (19, 48), (20, 49), (20, 51), (21, 28), (21, 30), (21, 39), (22, 31), (22, 43), (22, 44), (22, 48), (23, 32), (24, 38), (24, 45), (24, 48), (25, 33), (26, 40), (27, 34), (27, 41), (27, 50), (28, 36), (29, 36), (30, 41), (31, 42), (32, 35), (32, 53), (34, 39), (34, 45), (35, 52), (36, 39), (37, 39), (38, 46), (39, 46), (39, 49), (40, 42), (40, 47), (45, 50), (49, 52), (51, 52), (52, 53)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE hex
  subst E
  obtain ⟨col, proper⟩ := hex
  have e0 : col 0 ≠ col 28 :=
    proper (0, 28) (List.getElem_mem (n := 1) (by decide))
  have e1 : col 28 ≠ col 8 :=
    (proper (8, 28) (List.getElem_mem (n := 31) (by decide))).symm
  have e2 : col 8 ≠ col 42 :=
    proper (8, 42) (List.getElem_mem (n := 33) (by decide))
  have e3 : col 42 ≠ col 0 :=
    (proper (0, 42) (List.getElem_mem (n := 3) (by decide))).symm
  have e4 : col 28 ≠ col 21 :=
    (proper (21, 28) (List.getElem_mem (n := 69) (by decide))).symm
  have e5 : col 21 ≠ col 30 :=
    proper (21, 30) (List.getElem_mem (n := 70) (by decide))
  have e6 : col 30 ≠ col 0 :=
    (proper (0, 30) (List.getElem_mem (n := 2) (by decide))).symm
  have e7 : col 0 ≠ col 9 :=
    proper (0, 9) (List.getElem_mem (n := 0) (by decide))
  have e8 : col 9 ≠ col 31 :=
    proper (9, 31) (List.getElem_mem (n := 34) (by decide))
  have e9 : col 31 ≠ col 42 :=
    proper (31, 42) (List.getElem_mem (n := 88) (by decide))
  have e10 : col 9 ≠ col 41 :=
    proper (9, 41) (List.getElem_mem (n := 35) (by decide))
  have e11 : col 41 ≠ col 30 :=
    (proper (30, 41) (List.getElem_mem (n := 87) (by decide))).symm
  have e12 : col 1 ≠ col 41 :=
    proper (1, 41) (List.getElem_mem (n := 4) (by decide))
  have e13 : col 9 ≠ col 44 :=
    proper (9, 44) (List.getElem_mem (n := 36) (by decide))
  have e14 : col 44 ≠ col 1 :=
    (proper (1, 44) (List.getElem_mem (n := 5) (by decide))).symm
  have e15 : col 44 ≠ col 16 :=
    (proper (16, 44) (List.getElem_mem (n := 57) (by decide))).symm
  have e16 : col 16 ≠ col 47 :=
    proper (16, 47) (List.getElem_mem (n := 58) (by decide))
  have e17 : col 47 ≠ col 1 :=
    (proper (1, 47) (List.getElem_mem (n := 6) (by decide))).symm
  have e18 : col 47 ≠ col 17 :=
    (proper (17, 47) (List.getElem_mem (n := 60) (by decide))).symm
  have e19 : col 17 ≠ col 50 :=
    proper (17, 50) (List.getElem_mem (n := 61) (by decide))
  have e20 : col 50 ≠ col 1 :=
    (proper (1, 50) (List.getElem_mem (n := 7) (by decide))).symm
  have e21 : col 41 ≠ col 27 :=
    (proper (27, 41) (List.getElem_mem (n := 83) (by decide))).symm
  have e22 : col 27 ≠ col 50 :=
    proper (27, 50) (List.getElem_mem (n := 84) (by decide))
  have e23 : col 2 ≠ col 4 :=
    proper (2, 4) (List.getElem_mem (n := 8) (by decide))
  have e24 : col 4 ≠ col 14 :=
    proper (4, 14) (List.getElem_mem (n := 15) (by decide))
  have e25 : col 14 ≠ col 29 :=
    proper (14, 29) (List.getElem_mem (n := 51) (by decide))
  have e26 : col 29 ≠ col 2 :=
    (proper (2, 29) (List.getElem_mem (n := 9) (by decide))).symm
  have e27 : col 29 ≠ col 36 :=
    proper (29, 36) (List.getElem_mem (n := 86) (by decide))
  have e28 : col 36 ≠ col 39 :=
    proper (36, 39) (List.getElem_mem (n := 94) (by decide))
  have e29 : col 39 ≠ col 2 :=
    (proper (2, 39) (List.getElem_mem (n := 10) (by decide))).symm
  have e30 : col 4 ≠ col 46 :=
    proper (4, 46) (List.getElem_mem (n := 17) (by decide))
  have e31 : col 46 ≠ col 39 :=
    (proper (39, 46) (List.getElem_mem (n := 97) (by decide))).symm
  have e32 : col 4 ≠ col 19 :=
    proper (4, 19) (List.getElem_mem (n := 16) (by decide))
  have e33 : col 19 ≠ col 38 :=
    proper (19, 38) (List.getElem_mem (n := 64) (by decide))
  have e34 : col 38 ≠ col 46 :=
    proper (38, 46) (List.getElem_mem (n := 96) (by decide))
  have e35 : col 14 ≠ col 43 :=
    proper (14, 43) (List.getElem_mem (n := 52) (by decide))
  have e36 : col 43 ≠ col 19 :=
    (proper (19, 43) (List.getElem_mem (n := 65) (by decide))).symm
  have e37 : col 8 ≠ col 26 :=
    proper (8, 26) (List.getElem_mem (n := 30) (by decide))
  have e38 : col 26 ≠ col 14 :=
    (proper (14, 26) (List.getElem_mem (n := 50) (by decide))).symm
  have e39 : col 29 ≠ col 8 :=
    (proper (8, 29) (List.getElem_mem (n := 32) (by decide))).symm
  have e40 : col 28 ≠ col 36 :=
    proper (28, 36) (List.getElem_mem (n := 85) (by decide))
  have e41 : col 26 ≠ col 40 :=
    proper (26, 40) (List.getElem_mem (n := 81) (by decide))
  have e42 : col 40 ≠ col 42 :=
    proper (40, 42) (List.getElem_mem (n := 99) (by decide))
  have e43 : col 31 ≠ col 22 :=
    (proper (22, 31) (List.getElem_mem (n := 72) (by decide))).symm
  have e44 : col 22 ≠ col 44 :=
    proper (22, 44) (List.getElem_mem (n := 74) (by decide))
  have e45 : col 10 ≠ col 30 :=
    proper (10, 30) (List.getElem_mem (n := 38) (by decide))
  have e46 : col 21 ≠ col 39 :=
    proper (21, 39) (List.getElem_mem (n := 71) (by decide))
  have e47 : col 39 ≠ col 10 :=
    (proper (10, 39) (List.getElem_mem (n := 39) (by decide))).symm
  have e48 : col 10 ≠ col 27 :=
    proper (10, 27) (List.getElem_mem (n := 37) (by decide))
  have e49 : col 27 ≠ col 34 :=
    proper (27, 34) (List.getElem_mem (n := 82) (by decide))
  have e50 : col 34 ≠ col 39 :=
    proper (34, 39) (List.getElem_mem (n := 91) (by decide))
  have e51 : col 11 ≠ col 31 :=
    proper (11, 31) (List.getElem_mem (n := 41) (by decide))
  have e52 : col 22 ≠ col 48 :=
    proper (22, 48) (List.getElem_mem (n := 75) (by decide))
  have e53 : col 48 ≠ col 11 :=
    (proper (11, 48) (List.getElem_mem (n := 43) (by decide))).symm
  have e54 : col 11 ≠ col 17 :=
    proper (11, 17) (List.getElem_mem (n := 40) (by decide))
  have e55 : col 17 ≠ col 24 :=
    proper (17, 24) (List.getElem_mem (n := 59) (by decide))
  have e56 : col 24 ≠ col 48 :=
    proper (24, 48) (List.getElem_mem (n := 79) (by decide))
  have e57 : col 40 ≠ col 11 :=
    (proper (11, 40) (List.getElem_mem (n := 42) (by decide))).symm
  have e58 : col 47 ≠ col 40 :=
    (proper (40, 47) (List.getElem_mem (n := 100) (by decide))).symm
  have e59 : col 12 ≠ col 38 :=
    proper (12, 38) (List.getElem_mem (n := 45) (by decide))
  have e60 : col 38 ≠ col 24 :=
    (proper (24, 38) (List.getElem_mem (n := 77) (by decide))).symm
  have e61 : col 24 ≠ col 45 :=
    proper (24, 45) (List.getElem_mem (n := 78) (by decide))
  have e62 : col 45 ≠ col 12 :=
    (proper (12, 45) (List.getElem_mem (n := 46) (by decide))).symm
  have e63 : col 34 ≠ col 45 :=
    proper (34, 45) (List.getElem_mem (n := 92) (by decide))
  have e64 : col 26 ≠ col 16 :=
    (proper (16, 26) (List.getElem_mem (n := 55) (by decide))).symm
  have e65 : col 16 ≠ col 43 :=
    proper (16, 43) (List.getElem_mem (n := 56) (by decide))
  have e66 : col 43 ≠ col 22 :=
    (proper (22, 43) (List.getElem_mem (n := 73) (by decide))).symm
  have e67 : col 45 ≠ col 50 :=
    proper (45, 50) (List.getElem_mem (n := 101) (by decide))
  have e68 : col 48 ≠ col 19 :=
    (proper (19, 48) (List.getElem_mem (n := 66) (by decide))).symm
  have e69 : col 3 ≠ col 37 :=
    proper (3, 37) (List.getElem_mem (n := 13) (by decide))
  have e70 : col 37 ≠ col 5 :=
    (proper (5, 37) (List.getElem_mem (n := 20) (by decide))).symm
  have e71 : col 5 ≠ col 51 :=
    proper (5, 51) (List.getElem_mem (n := 21) (by decide))
  have e72 : col 51 ≠ col 3 :=
    (proper (3, 51) (List.getElem_mem (n := 14) (by decide))).symm
  have e73 : col 3 ≠ col 13 :=
    proper (3, 13) (List.getElem_mem (n := 11) (by decide))
  have e74 : col 13 ≠ col 20 :=
    proper (13, 20) (List.getElem_mem (n := 47) (by decide))
  have e75 : col 20 ≠ col 51 :=
    proper (20, 51) (List.getElem_mem (n := 68) (by decide))
  have e76 : col 13 ≠ col 25 :=
    proper (13, 25) (List.getElem_mem (n := 48) (by decide))
  have e77 : col 25 ≠ col 15 :=
    (proper (15, 25) (List.getElem_mem (n := 53) (by decide))).symm
  have e78 : col 15 ≠ col 3 :=
    (proper (3, 15) (List.getElem_mem (n := 12) (by decide))).symm
  have e79 : col 15 ≠ col 39 :=
    proper (15, 39) (List.getElem_mem (n := 54) (by decide))
  have e80 : col 39 ≠ col 37 :=
    (proper (37, 39) (List.getElem_mem (n := 95) (by decide))).symm
  have e81 : col 5 ≠ col 23 :=
    proper (5, 23) (List.getElem_mem (n := 18) (by decide))
  have e82 : col 23 ≠ col 6 :=
    (proper (6, 23) (List.getElem_mem (n := 22) (by decide))).symm
  have e83 : col 6 ≠ col 37 :=
    proper (6, 37) (List.getElem_mem (n := 23) (by decide))
  have e84 : col 23 ≠ col 32 :=
    proper (23, 32) (List.getElem_mem (n := 76) (by decide))
  have e85 : col 32 ≠ col 35 :=
    proper (32, 35) (List.getElem_mem (n := 89) (by decide))
  have e86 : col 35 ≠ col 5 :=
    (proper (5, 35) (List.getElem_mem (n := 19) (by decide))).symm
  have e87 : col 35 ≠ col 52 :=
    proper (35, 52) (List.getElem_mem (n := 93) (by decide))
  have e88 : col 52 ≠ col 51 :=
    (proper (51, 52) (List.getElem_mem (n := 103) (by decide))).symm
  have e89 : col 32 ≠ col 53 :=
    proper (32, 53) (List.getElem_mem (n := 90) (by decide))
  have e90 : col 53 ≠ col 6 :=
    (proper (6, 53) (List.getElem_mem (n := 25) (by decide))).symm
  have e91 : col 39 ≠ col 49 :=
    proper (39, 49) (List.getElem_mem (n := 98) (by decide))
  have e92 : col 49 ≠ col 6 :=
    (proper (6, 49) (List.getElem_mem (n := 24) (by decide))).symm
  have e93 : col 49 ≠ col 52 :=
    proper (49, 52) (List.getElem_mem (n := 102) (by decide))
  have e94 : col 52 ≠ col 53 :=
    proper (52, 53) (List.getElem_mem (n := 104) (by decide))
  have e95 : col 7 ≠ col 25 :=
    proper (7, 25) (List.getElem_mem (n := 28) (by decide))
  have e96 : col 13 ≠ col 33 :=
    proper (13, 33) (List.getElem_mem (n := 49) (by decide))
  have e97 : col 33 ≠ col 7 :=
    (proper (7, 33) (List.getElem_mem (n := 29) (by decide))).symm
  have e98 : col 7 ≠ col 15 :=
    proper (7, 15) (List.getElem_mem (n := 26) (by decide))
  have e99 : col 25 ≠ col 33 :=
    proper (25, 33) (List.getElem_mem (n := 80) (by decide))
  have e100 : col 7 ≠ col 18 :=
    proper (7, 18) (List.getElem_mem (n := 27) (by decide))
  have e101 : col 18 ≠ col 33 :=
    proper (18, 33) (List.getElem_mem (n := 63) (by decide))
  have e102 : col 20 ≠ col 18 :=
    (proper (18, 20) (List.getElem_mem (n := 62) (by decide))).symm
  have e103 : col 20 ≠ col 49 :=
    proper (20, 49) (List.getElem_mem (n := 67) (by decide))
  have e104 : col 12 ≠ col 18 :=
    proper (12, 18) (List.getElem_mem (n := 44) (by decide))
  have same0 : col 39 = col 12 := by
    by_contra extra0
    have q0 := PEqualNP.Outside.L_lib_27639.square (col 0) (col 28) (col 8) (col 42)
      e0 e1 e2 e3
    rw [PEqualNP.Outside.L_lib_27639.flip (col 8) (col 28),
      PEqualNP.Outside.L_lib_27639.flip (col 0) (col 42)] at q0
    have q1 := PEqualNP.Outside.L_lib_27639.square (col 0) (col 28) (col 21) (col 30)
      e0 e4 e5 e6
    rw [PEqualNP.Outside.L_lib_27639.flip (col 21) (col 28),
      PEqualNP.Outside.L_lib_27639.flip (col 0) (col 30)] at q1
    have q2 := PEqualNP.Outside.L_lib_27639.square (col 0) (col 9) (col 31) (col 42)
      e7 e8 e9 e3
    rw [PEqualNP.Outside.L_lib_27639.flip (col 0) (col 42)] at q2
    have q3 := PEqualNP.Outside.L_lib_27639.square (col 0) (col 9) (col 41) (col 30)
      e7 e10 e11 e6
    rw [PEqualNP.Outside.L_lib_27639.flip (col 30) (col 41),
      PEqualNP.Outside.L_lib_27639.flip (col 0) (col 30)] at q3
    have q4 := PEqualNP.Outside.L_lib_27639.square (col 1) (col 41) (col 9) (col 44)
      e12 (Ne.symm e10) e13 e14
    rw [PEqualNP.Outside.L_lib_27639.flip (col 9) (col 41),
      PEqualNP.Outside.L_lib_27639.flip (col 1) (col 44)] at q4
    have q5 := PEqualNP.Outside.L_lib_27639.square (col 1) (col 44) (col 16) (col 47)
      (Ne.symm e14) e15 e16 e17
    rw [PEqualNP.Outside.L_lib_27639.flip (col 16) (col 44),
      PEqualNP.Outside.L_lib_27639.flip (col 1) (col 47)] at q5
    have q6 := PEqualNP.Outside.L_lib_27639.square (col 1) (col 47) (col 17) (col 50)
      (Ne.symm e17) e18 e19 e20
    rw [PEqualNP.Outside.L_lib_27639.flip (col 17) (col 47),
      PEqualNP.Outside.L_lib_27639.flip (col 1) (col 50)] at q6
    have q7 := PEqualNP.Outside.L_lib_27639.square (col 1) (col 41) (col 27) (col 50)
      e12 e21 e22 e20
    rw [PEqualNP.Outside.L_lib_27639.flip (col 27) (col 41),
      PEqualNP.Outside.L_lib_27639.flip (col 1) (col 50)] at q7
    have q8 := PEqualNP.Outside.L_lib_27639.square (col 2) (col 4) (col 14) (col 29)
      e23 e24 e25 e26
    rw [PEqualNP.Outside.L_lib_27639.flip (col 2) (col 29)] at q8
    have q9 := PEqualNP.Outside.L_lib_27639.square (col 2) (col 29) (col 36) (col 39)
      (Ne.symm e26) e27 e28 e29
    rw [PEqualNP.Outside.L_lib_27639.flip (col 2) (col 39)] at q9
    have q10 := PEqualNP.Outside.L_lib_27639.square (col 2) (col 4) (col 46) (col 39)
      e23 e30 e31 e29
    rw [PEqualNP.Outside.L_lib_27639.flip (col 39) (col 46),
      PEqualNP.Outside.L_lib_27639.flip (col 2) (col 39)] at q10
    have q11 := PEqualNP.Outside.L_lib_27639.square (col 4) (col 19) (col 38) (col 46)
      e32 e33 e34 (Ne.symm e30)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 4) (col 46)] at q11
    have q12 := PEqualNP.Outside.L_lib_27639.square (col 4) (col 14) (col 43) (col 19)
      e24 e35 e36 (Ne.symm e32)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 19) (col 43),
      PEqualNP.Outside.L_lib_27639.flip (col 4) (col 19)] at q12
    have q13 := PEqualNP.Outside.L_lib_27639.square (col 8) (col 26) (col 14) (col 29)
      e37 e38 e25 e39
    rw [PEqualNP.Outside.L_lib_27639.flip (col 14) (col 26),
      PEqualNP.Outside.L_lib_27639.flip (col 8) (col 29)] at q13
    have q14 := PEqualNP.Outside.L_lib_27639.square (col 8) (col 28) (col 36) (col 29)
      (Ne.symm e1) e40 (Ne.symm e27) e39
    rw [PEqualNP.Outside.L_lib_27639.flip (col 29) (col 36),
      PEqualNP.Outside.L_lib_27639.flip (col 8) (col 29)] at q14
    have q15 := PEqualNP.Outside.L_lib_27639.square (col 8) (col 26) (col 40) (col 42)
      e37 e41 e42 (Ne.symm e2)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 8) (col 42)] at q15
    have q16 := PEqualNP.Outside.L_lib_27639.square (col 9) (col 31) (col 22) (col 44)
      e8 e43 e44 (Ne.symm e13)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 22) (col 31),
      PEqualNP.Outside.L_lib_27639.flip (col 9) (col 44)] at q16
    have q17 := PEqualNP.Outside.L_lib_27639.square (col 10) (col 30) (col 21) (col 39)
      e45 (Ne.symm e5) e46 e47
    rw [PEqualNP.Outside.L_lib_27639.flip (col 21) (col 30),
      PEqualNP.Outside.L_lib_27639.flip (col 10) (col 39)] at q17
    have q18 := PEqualNP.Outside.L_lib_27639.square (col 10) (col 27) (col 34) (col 39)
      e48 e49 e50 e47
    rw [PEqualNP.Outside.L_lib_27639.flip (col 10) (col 39)] at q18
    have q19 := PEqualNP.Outside.L_lib_27639.square (col 10) (col 27) (col 41) (col 30)
      e48 (Ne.symm e21) e11 (Ne.symm e45)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 30) (col 41),
      PEqualNP.Outside.L_lib_27639.flip (col 10) (col 30)] at q19
    have q20 := PEqualNP.Outside.L_lib_27639.square (col 11) (col 31) (col 22) (col 48)
      e51 e43 e52 e53
    rw [PEqualNP.Outside.L_lib_27639.flip (col 22) (col 31),
      PEqualNP.Outside.L_lib_27639.flip (col 11) (col 48)] at q20
    have q21 := PEqualNP.Outside.L_lib_27639.square (col 11) (col 17) (col 24) (col 48)
      e54 e55 e56 e53
    rw [PEqualNP.Outside.L_lib_27639.flip (col 11) (col 48)] at q21
    have q22 := PEqualNP.Outside.L_lib_27639.square (col 11) (col 31) (col 42) (col 40)
      e51 e9 (Ne.symm e42) e57
    rw [PEqualNP.Outside.L_lib_27639.flip (col 40) (col 42),
      PEqualNP.Outside.L_lib_27639.flip (col 11) (col 40)] at q22
    have q23 := PEqualNP.Outside.L_lib_27639.square (col 11) (col 17) (col 47) (col 40)
      e54 (Ne.symm e18) e58 e57
    rw [PEqualNP.Outside.L_lib_27639.flip (col 40) (col 47),
      PEqualNP.Outside.L_lib_27639.flip (col 11) (col 40)] at q23
    have q24 := PEqualNP.Outside.L_lib_27639.square (col 12) (col 38) (col 24) (col 45)
      e59 e60 e61 e62
    rw [PEqualNP.Outside.L_lib_27639.flip (col 24) (col 38),
      PEqualNP.Outside.L_lib_27639.flip (col 12) (col 45)] at q24
    have q25 := PEqualNP.Outside.L_lib_27639.square (col 12) (col 39) (col 34) (col 45)
      (Ne.symm extra0) (Ne.symm e50) e63 e62
    rw [PEqualNP.Outside.L_lib_27639.flip (col 34) (col 39),
      PEqualNP.Outside.L_lib_27639.flip (col 12) (col 45)] at q25
    have q26 := PEqualNP.Outside.L_lib_27639.square (col 12) (col 38) (col 46) (col 39)
      e59 e34 e31 extra0
    rw [PEqualNP.Outside.L_lib_27639.flip (col 39) (col 46),
      PEqualNP.Outside.L_lib_27639.flip (col 12) (col 39)] at q26
    have q27 := PEqualNP.Outside.L_lib_27639.square (col 14) (col 26) (col 16) (col 43)
      (Ne.symm e38) e64 e65 (Ne.symm e35)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 16) (col 26),
      PEqualNP.Outside.L_lib_27639.flip (col 14) (col 43)] at q27
    have q28 := PEqualNP.Outside.L_lib_27639.square (col 16) (col 43) (col 22) (col 44)
      e65 e66 e44 e15
    rw [PEqualNP.Outside.L_lib_27639.flip (col 22) (col 43),
      PEqualNP.Outside.L_lib_27639.flip (col 16) (col 44)] at q28
    have q29 := PEqualNP.Outside.L_lib_27639.square (col 16) (col 26) (col 40) (col 47)
      (Ne.symm e64) e41 (Ne.symm e58) (Ne.symm e16)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 16) (col 47)] at q29
    have q30 := PEqualNP.Outside.L_lib_27639.square (col 17) (col 24) (col 45) (col 50)
      e55 e61 e67 (Ne.symm e19)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 17) (col 50)] at q30
    have q31 := PEqualNP.Outside.L_lib_27639.square (col 19) (col 43) (col 22) (col 48)
      (Ne.symm e36) e66 e52 e68
    rw [PEqualNP.Outside.L_lib_27639.flip (col 22) (col 43),
      PEqualNP.Outside.L_lib_27639.flip (col 19) (col 48)] at q31
    have q32 := PEqualNP.Outside.L_lib_27639.square (col 19) (col 38) (col 24) (col 48)
      e33 e60 e56 e68
    rw [PEqualNP.Outside.L_lib_27639.flip (col 24) (col 38),
      PEqualNP.Outside.L_lib_27639.flip (col 19) (col 48)] at q32
    have q33 := PEqualNP.Outside.L_lib_27639.square (col 21) (col 28) (col 36) (col 39)
      (Ne.symm e4) e40 e28 (Ne.symm e46)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 21) (col 39)] at q33
    have q34 := PEqualNP.Outside.L_lib_27639.square (col 27) (col 34) (col 45) (col 50)
      e49 e63 e67 (Ne.symm e22)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 27) (col 50)] at q34
    let d0 := PEqualNP.Outside.L_lib_27639.step (col 16) (col 44)
    let d1 := PEqualNP.Outside.L_lib_27639.step (col 16) (col 47)
    let d2 := PEqualNP.Outside.L_lib_27639.step (col 22) (col 31)
    let d3 := PEqualNP.Outside.L_lib_27639.step (col 22) (col 44)
    let d4 := PEqualNP.Outside.L_lib_27639.step (col 31) (col 42)
    let d5 := PEqualNP.Outside.L_lib_27639.step (col 40) (col 42)
    let d6 := PEqualNP.Outside.L_lib_27639.step (col 40) (col 47)
    have total := 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q0) q1) 
      (PEqualNP.Outside.L_lib_27639.addZero q2 (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q3))) 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q4) (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q5)) 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q6) q7))) 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q8) (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q9)) 
      (PEqualNP.Outside.L_lib_27639.addZero q10 q11)) 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero q12 q13) 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q14) (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q15))))) 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q16) q17) 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q18) q19)) 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q20) q21) 
      (PEqualNP.Outside.L_lib_27639.addZero q22 (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q23)))) 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero q24 (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q25)) 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q26) q27)) 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q28) q29) 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q30) q31))))) 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q32) q33) q34))
    clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 q32 q33 q34
    have closed : d0 - d1 + d2 - d3 + d4 - d5 + d6 = 0 := by omega
    clear total
    have odd0 := PEqualNP.Outside.L_lib_27639.oddStep (col 16) (col 44) (Ne.symm e15)
    have odd1 := PEqualNP.Outside.L_lib_27639.oddStep (col 16) (col 47) e16
    have odd2 := PEqualNP.Outside.L_lib_27639.oddStep (col 22) (col 31) (Ne.symm e43)
    have odd3 := PEqualNP.Outside.L_lib_27639.oddStep (col 22) (col 44) e44
    have odd4 := PEqualNP.Outside.L_lib_27639.oddStep (col 31) (col 42) e9
    have odd5 := PEqualNP.Outside.L_lib_27639.oddStep (col 40) (col 42) e42
    have odd6 := PEqualNP.Outside.L_lib_27639.oddStep (col 40) (col 47) (Ne.symm e58)
    omega
  have same1 : col 39 = col 18 := by
    by_contra extra0
    have q0 := PEqualNP.Outside.L_lib_27639.square (col 3) (col 37) (col 5) (col 51)
      e69 e70 e71 e72
    rw [PEqualNP.Outside.L_lib_27639.flip (col 5) (col 37),
      PEqualNP.Outside.L_lib_27639.flip (col 3) (col 51)] at q0
    have q1 := PEqualNP.Outside.L_lib_27639.square (col 3) (col 13) (col 20) (col 51)
      e73 e74 e75 e72
    rw [PEqualNP.Outside.L_lib_27639.flip (col 3) (col 51)] at q1
    have q2 := PEqualNP.Outside.L_lib_27639.square (col 3) (col 13) (col 25) (col 15)
      e73 e76 e77 e78
    rw [PEqualNP.Outside.L_lib_27639.flip (col 15) (col 25),
      PEqualNP.Outside.L_lib_27639.flip (col 3) (col 15)] at q2
    have q3 := PEqualNP.Outside.L_lib_27639.square (col 3) (col 15) (col 39) (col 37)
      (Ne.symm e78) e79 e80 (Ne.symm e69)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 37) (col 39),
      PEqualNP.Outside.L_lib_27639.flip (col 3) (col 37)] at q3
    have q4 := PEqualNP.Outside.L_lib_27639.square (col 5) (col 23) (col 6) (col 37)
      e81 e82 e83 e70
    rw [PEqualNP.Outside.L_lib_27639.flip (col 6) (col 23),
      PEqualNP.Outside.L_lib_27639.flip (col 5) (col 37)] at q4
    have q5 := PEqualNP.Outside.L_lib_27639.square (col 5) (col 23) (col 32) (col 35)
      e81 e84 e85 e86
    rw [PEqualNP.Outside.L_lib_27639.flip (col 5) (col 35)] at q5
    have q6 := PEqualNP.Outside.L_lib_27639.square (col 5) (col 35) (col 52) (col 51)
      (Ne.symm e86) e87 e88 (Ne.symm e71)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 51) (col 52),
      PEqualNP.Outside.L_lib_27639.flip (col 5) (col 51)] at q6
    have q7 := PEqualNP.Outside.L_lib_27639.square (col 6) (col 23) (col 32) (col 53)
      (Ne.symm e82) e84 e89 e90
    rw [PEqualNP.Outside.L_lib_27639.flip (col 6) (col 53)] at q7
    have q8 := PEqualNP.Outside.L_lib_27639.square (col 6) (col 37) (col 39) (col 49)
      e83 (Ne.symm e80) e91 e92
    rw [PEqualNP.Outside.L_lib_27639.flip (col 6) (col 49)] at q8
    have q9 := PEqualNP.Outside.L_lib_27639.square (col 6) (col 49) (col 52) (col 53)
      (Ne.symm e92) e93 e94 e90
    rw [PEqualNP.Outside.L_lib_27639.flip (col 6) (col 53)] at q9
    have q10 := PEqualNP.Outside.L_lib_27639.square (col 7) (col 25) (col 13) (col 33)
      e95 (Ne.symm e76) e96 e97
    rw [PEqualNP.Outside.L_lib_27639.flip (col 13) (col 25),
      PEqualNP.Outside.L_lib_27639.flip (col 7) (col 33)] at q10
    have q11 := PEqualNP.Outside.L_lib_27639.square (col 7) (col 15) (col 25) (col 33)
      e98 (Ne.symm e77) e99 e97
    rw [PEqualNP.Outside.L_lib_27639.flip (col 7) (col 33)] at q11
    have q12 := PEqualNP.Outside.L_lib_27639.square (col 7) (col 18) (col 33) (col 25)
      e100 e101 (Ne.symm e99) (Ne.symm e95)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 25) (col 33),
      PEqualNP.Outside.L_lib_27639.flip (col 7) (col 25)] at q12
    have q13 := PEqualNP.Outside.L_lib_27639.square (col 7) (col 15) (col 39) (col 18)
      e98 e79 extra0 (Ne.symm e100)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 18) (col 39),
      PEqualNP.Outside.L_lib_27639.flip (col 7) (col 18)] at q13
    have q14 := PEqualNP.Outside.L_lib_27639.square (col 13) (col 20) (col 18) (col 33)
      e74 e102 e101 (Ne.symm e96)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 18) (col 20),
      PEqualNP.Outside.L_lib_27639.flip (col 13) (col 33)] at q14
    have q15 := PEqualNP.Outside.L_lib_27639.square (col 18) (col 20) (col 49) (col 39)
      (Ne.symm e102) e103 (Ne.symm e91) extra0
    rw [PEqualNP.Outside.L_lib_27639.flip (col 39) (col 49),
      PEqualNP.Outside.L_lib_27639.flip (col 18) (col 39)] at q15
    have q16 := PEqualNP.Outside.L_lib_27639.square (col 20) (col 49) (col 52) (col 51)
      e103 e93 e88 (Ne.symm e75)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 51) (col 52),
      PEqualNP.Outside.L_lib_27639.flip (col 20) (col 51)] at q16
    have q17 := PEqualNP.Outside.L_lib_27639.square (col 32) (col 35) (col 52) (col 53)
      e85 e87 e94 (Ne.symm e89)
    rw [PEqualNP.Outside.L_lib_27639.flip (col 32) (col 53)] at q17
    let d0 := PEqualNP.Outside.L_lib_27639.step (col 15) (col 25)
    let d1 := PEqualNP.Outside.L_lib_27639.step (col 15) (col 39)
    let d2 := PEqualNP.Outside.L_lib_27639.step (col 18) (col 33)
    let d3 := PEqualNP.Outside.L_lib_27639.step (col 18) (col 39)
    let d4 := PEqualNP.Outside.L_lib_27639.step (col 25) (col 33)
    have total := 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q0) q1) 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q2) (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q3))) 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero q4 (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q5)) 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q6) q7))) 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q8) (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q9)) 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q10) q11)) 
      (PEqualNP.Outside.L_lib_27639.addZero 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q12) (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q13)) 
      (PEqualNP.Outside.L_lib_27639.addZero (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q14) (PEqualNP.Outside.L_lib_27639.scaleZero (-1) q15))))) 
      (PEqualNP.Outside.L_lib_27639.addZero q16 q17))
    clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17
    have closed : d0 - d1 - d2 + d3 + d4 = 0 := by omega
    clear total
    have odd0 := PEqualNP.Outside.L_lib_27639.oddStep (col 15) (col 25) (Ne.symm e77)
    have odd1 := PEqualNP.Outside.L_lib_27639.oddStep (col 15) (col 39) e79
    have odd2 := PEqualNP.Outside.L_lib_27639.oddStep (col 18) (col 33) e101
    have odd3 := PEqualNP.Outside.L_lib_27639.oddStep (col 18) (col 39) (Ne.symm extra0)
    have odd4 := PEqualNP.Outside.L_lib_27639.oddStep (col 25) (col 33) e99
    omega
  exact e104 (same0.symm.trans same1)
