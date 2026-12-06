import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27619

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

end PEqualNP.Outside.L_lib_27619

theorem PEqualNP.Outside.L_lib_27619 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 34), (0, 35), (1, 8), (1, 29), (1, 48), (2, 7), (2, 25), (2, 32), (2, 49), (3, 17), (3, 18), (3, 33), (4, 28), (4, 34), (4, 35), (5, 22), (5, 26), (5, 39), (6, 25), (6, 29), (6, 49), (7, 16), (7, 29), (8, 9), (8, 24), (8, 47), (9, 29), (9, 42), (10, 23), (10, 39), (10, 41), (11, 22), (11, 23), (11, 34), (11, 45), (12, 22), (12, 23), (12, 39), (13, 15), (13, 19), (13, 25), (13, 32), (14, 15), (14, 19), (14, 43), (14, 46), (15, 27), (15, 40), (16, 31), (16, 48), (16, 49), (17, 21), (17, 37), (17, 44), (18, 21), (18, 35), (18, 50), (19, 29), (20, 29), (20, 43), (20, 47), (21, 28), (21, 38), (22, 41), (23, 26), (24, 31), (24, 38), (24, 48), (25, 27), (26, 33), (26, 41), (27, 29), (28, 36), (28, 37), (29, 30), (29, 31), (29, 32), (29, 40), (29, 46), (29, 51), (30, 48), (30, 49), (33, 44), (34, 36), (34, 39), (34, 51), (35, 37), (36, 38), (37, 50), (38, 50), (39, 45), (40, 43), (41, 45), (42, 43), (42, 46), (42, 47), (44, 50), (44, 51), (47, 51)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE hex
  subst E
  obtain ⟨col, proper⟩ := hex
  have e0 : col 0 ≠ col 34 :=
    proper (0, 34) (List.getElem_mem (n := 1) (by decide))
  have e1 : col 34 ≠ col 4 :=
    (proper (4, 34) (List.getElem_mem (n := 14) (by decide))).symm
  have e2 : col 4 ≠ col 35 :=
    proper (4, 35) (List.getElem_mem (n := 15) (by decide))
  have e3 : col 35 ≠ col 0 :=
    (proper (0, 35) (List.getElem_mem (n := 2) (by decide))).symm
  have e4 : col 0 ≠ col 3 :=
    proper (0, 3) (List.getElem_mem (n := 0) (by decide))
  have e5 : col 3 ≠ col 18 :=
    proper (3, 18) (List.getElem_mem (n := 11) (by decide))
  have e6 : col 18 ≠ col 35 :=
    proper (18, 35) (List.getElem_mem (n := 56) (by decide))
  have e7 : col 3 ≠ col 33 :=
    proper (3, 33) (List.getElem_mem (n := 12) (by decide))
  have e8 : col 3 ≠ col 17 :=
    proper (3, 17) (List.getElem_mem (n := 10) (by decide))
  have e9 : col 17 ≠ col 21 :=
    proper (17, 21) (List.getElem_mem (n := 52) (by decide))
  have e10 : col 21 ≠ col 18 :=
    (proper (18, 21) (List.getElem_mem (n := 55) (by decide))).symm
  have e11 : col 17 ≠ col 44 :=
    proper (17, 44) (List.getElem_mem (n := 54) (by decide))
  have e12 : col 44 ≠ col 33 :=
    (proper (33, 44) (List.getElem_mem (n := 83) (by decide))).symm
  have e13 : col 4 ≠ col 28 :=
    proper (4, 28) (List.getElem_mem (n := 13) (by decide))
  have e14 : col 28 ≠ col 36 :=
    proper (28, 36) (List.getElem_mem (n := 73) (by decide))
  have e15 : col 36 ≠ col 34 :=
    (proper (34, 36) (List.getElem_mem (n := 84) (by decide))).symm
  have e16 : col 28 ≠ col 37 :=
    proper (28, 37) (List.getElem_mem (n := 74) (by decide))
  have e17 : col 37 ≠ col 35 :=
    (proper (35, 37) (List.getElem_mem (n := 87) (by decide))).symm
  have e18 : col 21 ≠ col 28 :=
    proper (21, 28) (List.getElem_mem (n := 62) (by decide))
  have e19 : col 37 ≠ col 17 :=
    (proper (17, 37) (List.getElem_mem (n := 53) (by decide))).symm
  have e20 : col 37 ≠ col 50 :=
    proper (37, 50) (List.getElem_mem (n := 89) (by decide))
  have e21 : col 50 ≠ col 44 :=
    (proper (44, 50) (List.getElem_mem (n := 97) (by decide))).symm
  have e22 : col 50 ≠ col 18 :=
    (proper (18, 50) (List.getElem_mem (n := 57) (by decide))).symm
  have e23 : col 21 ≠ col 38 :=
    proper (21, 38) (List.getElem_mem (n := 63) (by decide))
  have e24 : col 38 ≠ col 50 :=
    proper (38, 50) (List.getElem_mem (n := 90) (by decide))
  have e25 : col 36 ≠ col 38 :=
    proper (36, 38) (List.getElem_mem (n := 88) (by decide))
  have e26 : col 34 ≠ col 51 :=
    proper (34, 51) (List.getElem_mem (n := 86) (by decide))
  have e27 : col 51 ≠ col 44 :=
    (proper (44, 51) (List.getElem_mem (n := 98) (by decide))).symm
  have e28 : col 1 ≠ col 8 :=
    proper (1, 8) (List.getElem_mem (n := 3) (by decide))
  have e29 : col 8 ≠ col 9 :=
    proper (8, 9) (List.getElem_mem (n := 24) (by decide))
  have e30 : col 9 ≠ col 29 :=
    proper (9, 29) (List.getElem_mem (n := 27) (by decide))
  have e31 : col 29 ≠ col 1 :=
    (proper (1, 29) (List.getElem_mem (n := 4) (by decide))).symm
  have e32 : col 8 ≠ col 24 :=
    proper (8, 24) (List.getElem_mem (n := 25) (by decide))
  have e33 : col 24 ≠ col 48 :=
    proper (24, 48) (List.getElem_mem (n := 68) (by decide))
  have e34 : col 48 ≠ col 1 :=
    (proper (1, 48) (List.getElem_mem (n := 5) (by decide))).symm
  have e35 : col 29 ≠ col 30 :=
    proper (29, 30) (List.getElem_mem (n := 75) (by decide))
  have e36 : col 30 ≠ col 48 :=
    proper (30, 48) (List.getElem_mem (n := 81) (by decide))
  have e37 : col 2 ≠ col 25 :=
    proper (2, 25) (List.getElem_mem (n := 7) (by decide))
  have e38 : col 25 ≠ col 6 :=
    (proper (6, 25) (List.getElem_mem (n := 19) (by decide))).symm
  have e39 : col 6 ≠ col 49 :=
    proper (6, 49) (List.getElem_mem (n := 21) (by decide))
  have e40 : col 49 ≠ col 2 :=
    (proper (2, 49) (List.getElem_mem (n := 9) (by decide))).symm
  have e41 : col 25 ≠ col 13 :=
    (proper (13, 25) (List.getElem_mem (n := 41) (by decide))).symm
  have e42 : col 13 ≠ col 32 :=
    proper (13, 32) (List.getElem_mem (n := 42) (by decide))
  have e43 : col 32 ≠ col 2 :=
    (proper (2, 32) (List.getElem_mem (n := 8) (by decide))).symm
  have e44 : col 2 ≠ col 7 :=
    proper (2, 7) (List.getElem_mem (n := 6) (by decide))
  have e45 : col 7 ≠ col 16 :=
    proper (7, 16) (List.getElem_mem (n := 22) (by decide))
  have e46 : col 16 ≠ col 49 :=
    proper (16, 49) (List.getElem_mem (n := 51) (by decide))
  have e47 : col 7 ≠ col 29 :=
    proper (7, 29) (List.getElem_mem (n := 23) (by decide))
  have e48 : col 29 ≠ col 32 :=
    proper (29, 32) (List.getElem_mem (n := 77) (by decide))
  have e49 : col 25 ≠ col 27 :=
    proper (25, 27) (List.getElem_mem (n := 69) (by decide))
  have e50 : col 27 ≠ col 29 :=
    proper (27, 29) (List.getElem_mem (n := 72) (by decide))
  have e51 : col 29 ≠ col 6 :=
    (proper (6, 29) (List.getElem_mem (n := 20) (by decide))).symm
  have e52 : col 30 ≠ col 49 :=
    proper (30, 49) (List.getElem_mem (n := 82) (by decide))
  have e53 : col 16 ≠ col 31 :=
    proper (16, 31) (List.getElem_mem (n := 49) (by decide))
  have e54 : col 31 ≠ col 29 :=
    (proper (29, 31) (List.getElem_mem (n := 76) (by decide))).symm
  have e55 : col 9 ≠ col 42 :=
    proper (9, 42) (List.getElem_mem (n := 28) (by decide))
  have e56 : col 42 ≠ col 47 :=
    proper (42, 47) (List.getElem_mem (n := 96) (by decide))
  have e57 : col 47 ≠ col 8 :=
    (proper (8, 47) (List.getElem_mem (n := 26) (by decide))).symm
  have e58 : col 51 ≠ col 47 :=
    (proper (47, 51) (List.getElem_mem (n := 99) (by decide))).symm
  have e59 : col 29 ≠ col 46 :=
    proper (29, 46) (List.getElem_mem (n := 79) (by decide))
  have e60 : col 46 ≠ col 42 :=
    (proper (42, 46) (List.getElem_mem (n := 95) (by decide))).symm
  have e61 : col 13 ≠ col 15 :=
    proper (13, 15) (List.getElem_mem (n := 39) (by decide))
  have e62 : col 15 ≠ col 14 :=
    (proper (14, 15) (List.getElem_mem (n := 43) (by decide))).symm
  have e63 : col 14 ≠ col 19 :=
    proper (14, 19) (List.getElem_mem (n := 44) (by decide))
  have e64 : col 19 ≠ col 13 :=
    (proper (13, 19) (List.getElem_mem (n := 40) (by decide))).symm
  have e65 : col 15 ≠ col 27 :=
    proper (15, 27) (List.getElem_mem (n := 47) (by decide))
  have e66 : col 19 ≠ col 29 :=
    proper (19, 29) (List.getElem_mem (n := 58) (by decide))
  have e67 : col 46 ≠ col 14 :=
    (proper (14, 46) (List.getElem_mem (n := 46) (by decide))).symm
  have e68 : col 15 ≠ col 40 :=
    proper (15, 40) (List.getElem_mem (n := 48) (by decide))
  have e69 : col 40 ≠ col 43 :=
    proper (40, 43) (List.getElem_mem (n := 92) (by decide))
  have e70 : col 43 ≠ col 14 :=
    (proper (14, 43) (List.getElem_mem (n := 45) (by decide))).symm
  have e71 : col 43 ≠ col 42 :=
    (proper (42, 43) (List.getElem_mem (n := 94) (by decide))).symm
  have e72 : col 29 ≠ col 40 :=
    proper (29, 40) (List.getElem_mem (n := 78) (by decide))
  have e73 : col 31 ≠ col 24 :=
    (proper (24, 31) (List.getElem_mem (n := 66) (by decide))).symm
  have e74 : col 48 ≠ col 16 :=
    (proper (16, 48) (List.getElem_mem (n := 50) (by decide))).symm
  have e75 : col 20 ≠ col 29 :=
    proper (20, 29) (List.getElem_mem (n := 59) (by decide))
  have e76 : col 43 ≠ col 20 :=
    (proper (20, 43) (List.getElem_mem (n := 60) (by decide))).symm
  have e77 : col 47 ≠ col 20 :=
    (proper (20, 47) (List.getElem_mem (n := 61) (by decide))).symm
  have e78 : col 29 ≠ col 51 :=
    proper (29, 51) (List.getElem_mem (n := 80) (by decide))
  have e79 : col 38 ≠ col 24 :=
    (proper (24, 38) (List.getElem_mem (n := 67) (by decide))).symm
  have e80 : col 5 ≠ col 22 :=
    proper (5, 22) (List.getElem_mem (n := 16) (by decide))
  have e81 : col 22 ≠ col 12 :=
    (proper (12, 22) (List.getElem_mem (n := 36) (by decide))).symm
  have e82 : col 12 ≠ col 39 :=
    proper (12, 39) (List.getElem_mem (n := 38) (by decide))
  have e83 : col 39 ≠ col 5 :=
    (proper (5, 39) (List.getElem_mem (n := 18) (by decide))).symm
  have e84 : col 5 ≠ col 26 :=
    proper (5, 26) (List.getElem_mem (n := 17) (by decide))
  have e85 : col 34 ≠ col 39 :=
    proper (34, 39) (List.getElem_mem (n := 85) (by decide))
  have e86 : col 22 ≠ col 41 :=
    proper (22, 41) (List.getElem_mem (n := 64) (by decide))
  have e87 : col 41 ≠ col 26 :=
    (proper (26, 41) (List.getElem_mem (n := 71) (by decide))).symm
  have e88 : col 10 ≠ col 23 :=
    proper (10, 23) (List.getElem_mem (n := 29) (by decide))
  have e89 : col 23 ≠ col 12 :=
    (proper (12, 23) (List.getElem_mem (n := 37) (by decide))).symm
  have e90 : col 39 ≠ col 10 :=
    (proper (10, 39) (List.getElem_mem (n := 30) (by decide))).symm
  have e91 : col 23 ≠ col 26 :=
    proper (23, 26) (List.getElem_mem (n := 65) (by decide))
  have e92 : col 41 ≠ col 10 :=
    (proper (10, 41) (List.getElem_mem (n := 31) (by decide))).symm
  have e93 : col 39 ≠ col 45 :=
    proper (39, 45) (List.getElem_mem (n := 91) (by decide))
  have e94 : col 45 ≠ col 41 :=
    (proper (41, 45) (List.getElem_mem (n := 93) (by decide))).symm
  have e95 : col 11 ≠ col 22 :=
    proper (11, 22) (List.getElem_mem (n := 32) (by decide))
  have e96 : col 23 ≠ col 11 :=
    (proper (11, 23) (List.getElem_mem (n := 33) (by decide))).symm
  have e97 : col 34 ≠ col 11 :=
    (proper (11, 34) (List.getElem_mem (n := 34) (by decide))).symm
  have e98 : col 45 ≠ col 11 :=
    (proper (11, 45) (List.getElem_mem (n := 35) (by decide))).symm
  have e99 : col 33 ≠ col 26 :=
    (proper (26, 33) (List.getElem_mem (n := 70) (by decide))).symm
  have same0 : col 34 = col 33 := by
    by_contra extra0
    have same0 : col 51 = col 38 := by
      by_contra extra1
      have q0 := PEqualNP.Outside.L_lib_27619.square (col 0) (col 34) (col 4) (col 35)
        e0 e1 e2 e3
      rw [PEqualNP.Outside.L_lib_27619.flip (col 4) (col 34),
        PEqualNP.Outside.L_lib_27619.flip (col 0) (col 35)] at q0
      have q1 := PEqualNP.Outside.L_lib_27619.square (col 0) (col 3) (col 18) (col 35)
        e4 e5 e6 e3
      rw [PEqualNP.Outside.L_lib_27619.flip (col 0) (col 35)] at q1
      have q2 := PEqualNP.Outside.L_lib_27619.square (col 0) (col 3) (col 33) (col 34)
        e4 e7 (Ne.symm extra0) (Ne.symm e0)
      rw [PEqualNP.Outside.L_lib_27619.flip (col 0) (col 34)] at q2
      have q3 := PEqualNP.Outside.L_lib_27619.square (col 3) (col 17) (col 21) (col 18)
        e8 e9 e10 (Ne.symm e5)
      rw [PEqualNP.Outside.L_lib_27619.flip (col 18) (col 21),
        PEqualNP.Outside.L_lib_27619.flip (col 3) (col 18)] at q3
      have q4 := PEqualNP.Outside.L_lib_27619.square (col 3) (col 17) (col 44) (col 33)
        e8 e11 e12 (Ne.symm e7)
      rw [PEqualNP.Outside.L_lib_27619.flip (col 33) (col 44),
        PEqualNP.Outside.L_lib_27619.flip (col 3) (col 33)] at q4
      have q5 := PEqualNP.Outside.L_lib_27619.square (col 4) (col 28) (col 36) (col 34)
        e13 e14 e15 e1
      rw [PEqualNP.Outside.L_lib_27619.flip (col 34) (col 36),
        PEqualNP.Outside.L_lib_27619.flip (col 4) (col 34)] at q5
      have q6 := PEqualNP.Outside.L_lib_27619.square (col 4) (col 28) (col 37) (col 35)
        e13 e16 e17 (Ne.symm e2)
      rw [PEqualNP.Outside.L_lib_27619.flip (col 35) (col 37),
        PEqualNP.Outside.L_lib_27619.flip (col 4) (col 35)] at q6
      have q7 := PEqualNP.Outside.L_lib_27619.square (col 17) (col 21) (col 28) (col 37)
        e9 e18 e16 e19
      rw [PEqualNP.Outside.L_lib_27619.flip (col 17) (col 37)] at q7
      have q8 := PEqualNP.Outside.L_lib_27619.square (col 17) (col 37) (col 50) (col 44)
        (Ne.symm e19) e20 e21 (Ne.symm e11)
      rw [PEqualNP.Outside.L_lib_27619.flip (col 44) (col 50),
        PEqualNP.Outside.L_lib_27619.flip (col 17) (col 44)] at q8
      have q9 := PEqualNP.Outside.L_lib_27619.square (col 18) (col 35) (col 37) (col 50)
        e6 (Ne.symm e17) e20 e22
      rw [PEqualNP.Outside.L_lib_27619.flip (col 18) (col 50)] at q9
      have q10 := PEqualNP.Outside.L_lib_27619.square (col 18) (col 21) (col 38) (col 50)
        (Ne.symm e10) e23 e24 e22
      rw [PEqualNP.Outside.L_lib_27619.flip (col 18) (col 50)] at q10
      have q11 := PEqualNP.Outside.L_lib_27619.square (col 21) (col 28) (col 36) (col 38)
        e18 e14 e25 (Ne.symm e23)
      rw [PEqualNP.Outside.L_lib_27619.flip (col 21) (col 38)] at q11
      have q12 := PEqualNP.Outside.L_lib_27619.square (col 33) (col 34) (col 51) (col 44)
        (Ne.symm extra0) e26 e27 e12
      rw [PEqualNP.Outside.L_lib_27619.flip (col 44) (col 51),
        PEqualNP.Outside.L_lib_27619.flip (col 33) (col 44)] at q12
      have q13 := PEqualNP.Outside.L_lib_27619.square (col 34) (col 36) (col 38) (col 51)
        (Ne.symm e15) e25 (Ne.symm extra1) (Ne.symm e26)
      rw [PEqualNP.Outside.L_lib_27619.flip (col 34) (col 51)] at q13
      have q14 := PEqualNP.Outside.L_lib_27619.square (col 38) (col 50) (col 44) (col 51)
        e24 e21 (Ne.symm e27) extra1
      rw [PEqualNP.Outside.L_lib_27619.flip (col 44) (col 50),
        PEqualNP.Outside.L_lib_27619.flip (col 38) (col 51)] at q14
      let d0 := PEqualNP.Outside.L_lib_27619.step (col 28) (col 36)
      let d1 := PEqualNP.Outside.L_lib_27619.step (col 28) (col 37)
      let d2 := PEqualNP.Outside.L_lib_27619.step (col 36) (col 38)
      let d3 := PEqualNP.Outside.L_lib_27619.step (col 37) (col 50)
      let d4 := PEqualNP.Outside.L_lib_27619.step (col 38) (col 51)
      let d5 := PEqualNP.Outside.L_lib_27619.step (col 44) (col 50)
      let d6 := PEqualNP.Outside.L_lib_27619.step (col 44) (col 51)
      have total := 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero q0 (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q1)) 
        (PEqualNP.Outside.L_lib_27619.addZero q2 (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q3))) 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero q4 (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q5)) 
        (PEqualNP.Outside.L_lib_27619.addZero q6 q7))) 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero q8 q9) 
        (PEqualNP.Outside.L_lib_27619.addZero (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q10) (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q11))) 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q12) (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q13)) q14)))
      clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
      have closed : -d0 + d1 - d2 + d3 - d4 - d5 + d6 = 0 := by omega
      clear total
      have odd0 := PEqualNP.Outside.L_lib_27619.oddStep (col 28) (col 36) e14
      have odd1 := PEqualNP.Outside.L_lib_27619.oddStep (col 28) (col 37) e16
      have odd2 := PEqualNP.Outside.L_lib_27619.oddStep (col 36) (col 38) e25
      have odd3 := PEqualNP.Outside.L_lib_27619.oddStep (col 37) (col 50) e20
      have odd4 := PEqualNP.Outside.L_lib_27619.oddStep (col 38) (col 51) (Ne.symm extra1)
      have odd5 := PEqualNP.Outside.L_lib_27619.oddStep (col 44) (col 50) (Ne.symm e21)
      have odd6 := PEqualNP.Outside.L_lib_27619.oddStep (col 44) (col 51) (Ne.symm e27)
      omega
    have same1 : col 51 = col 24 := by
      by_contra extra1
      have q0 := PEqualNP.Outside.L_lib_27619.square (col 1) (col 8) (col 9) (col 29)
        e28 e29 e30 e31
      rw [PEqualNP.Outside.L_lib_27619.flip (col 1) (col 29)] at q0
      have q1 := PEqualNP.Outside.L_lib_27619.square (col 1) (col 8) (col 24) (col 48)
        e28 e32 e33 e34
      rw [PEqualNP.Outside.L_lib_27619.flip (col 1) (col 48)] at q1
      have q2 := PEqualNP.Outside.L_lib_27619.square (col 1) (col 29) (col 30) (col 48)
        (Ne.symm e31) e35 e36 e34
      rw [PEqualNP.Outside.L_lib_27619.flip (col 1) (col 48)] at q2
      have q3 := PEqualNP.Outside.L_lib_27619.square (col 2) (col 25) (col 6) (col 49)
        e37 e38 e39 e40
      rw [PEqualNP.Outside.L_lib_27619.flip (col 6) (col 25),
        PEqualNP.Outside.L_lib_27619.flip (col 2) (col 49)] at q3
      have q4 := PEqualNP.Outside.L_lib_27619.square (col 2) (col 25) (col 13) (col 32)
        e37 e41 e42 e43
      rw [PEqualNP.Outside.L_lib_27619.flip (col 13) (col 25),
        PEqualNP.Outside.L_lib_27619.flip (col 2) (col 32)] at q4
      have q5 := PEqualNP.Outside.L_lib_27619.square (col 2) (col 7) (col 16) (col 49)
        e44 e45 e46 e40
      rw [PEqualNP.Outside.L_lib_27619.flip (col 2) (col 49)] at q5
      have q6 := PEqualNP.Outside.L_lib_27619.square (col 2) (col 7) (col 29) (col 32)
        e44 e47 e48 e43
      rw [PEqualNP.Outside.L_lib_27619.flip (col 2) (col 32)] at q6
      have q7 := PEqualNP.Outside.L_lib_27619.square (col 6) (col 25) (col 27) (col 29)
        (Ne.symm e38) e49 e50 e51
      rw [PEqualNP.Outside.L_lib_27619.flip (col 6) (col 29)] at q7
      have q8 := PEqualNP.Outside.L_lib_27619.square (col 6) (col 29) (col 30) (col 49)
        (Ne.symm e51) e35 e52 (Ne.symm e39)
      rw [PEqualNP.Outside.L_lib_27619.flip (col 6) (col 49)] at q8
      have q9 := PEqualNP.Outside.L_lib_27619.square (col 7) (col 16) (col 31) (col 29)
        e45 e53 e54 (Ne.symm e47)
      rw [PEqualNP.Outside.L_lib_27619.flip (col 29) (col 31),
        PEqualNP.Outside.L_lib_27619.flip (col 7) (col 29)] at q9
      have q10 := PEqualNP.Outside.L_lib_27619.square (col 8) (col 9) (col 42) (col 47)
        e29 e55 e56 e57
      rw [PEqualNP.Outside.L_lib_27619.flip (col 8) (col 47)] at q10
      have q11 := PEqualNP.Outside.L_lib_27619.square (col 8) (col 24) (col 51) (col 47)
        e32 (Ne.symm extra1) e58 e57
      rw [PEqualNP.Outside.L_lib_27619.flip (col 47) (col 51),
        PEqualNP.Outside.L_lib_27619.flip (col 8) (col 47)] at q11
      have q12 := PEqualNP.Outside.L_lib_27619.square (col 9) (col 29) (col 46) (col 42)
        e30 e59 e60 (Ne.symm e55)
      rw [PEqualNP.Outside.L_lib_27619.flip (col 42) (col 46),
        PEqualNP.Outside.L_lib_27619.flip (col 9) (col 42)] at q12
      have q13 := PEqualNP.Outside.L_lib_27619.square (col 13) (col 15) (col 14) (col 19)
        e61 e62 e63 e64
      rw [PEqualNP.Outside.L_lib_27619.flip (col 14) (col 15),
        PEqualNP.Outside.L_lib_27619.flip (col 13) (col 19)] at q13
      have q14 := PEqualNP.Outside.L_lib_27619.square (col 13) (col 15) (col 27) (col 25)
        e61 e65 (Ne.symm e49) e41
      rw [PEqualNP.Outside.L_lib_27619.flip (col 25) (col 27),
        PEqualNP.Outside.L_lib_27619.flip (col 13) (col 25)] at q14
      have q15 := PEqualNP.Outside.L_lib_27619.square (col 13) (col 19) (col 29) (col 32)
        (Ne.symm e64) e66 e48 (Ne.symm e42)
      rw [PEqualNP.Outside.L_lib_27619.flip (col 13) (col 32)] at q15
      have q16 := PEqualNP.Outside.L_lib_27619.square (col 14) (col 19) (col 29) (col 46)
        e63 e66 e59 e67
      rw [PEqualNP.Outside.L_lib_27619.flip (col 14) (col 46)] at q16
      have q17 := PEqualNP.Outside.L_lib_27619.square (col 14) (col 15) (col 40) (col 43)
        (Ne.symm e62) e68 e69 e70
      rw [PEqualNP.Outside.L_lib_27619.flip (col 14) (col 43)] at q17
      have q18 := PEqualNP.Outside.L_lib_27619.square (col 14) (col 43) (col 42) (col 46)
        (Ne.symm e70) e71 (Ne.symm e60) e67
      rw [PEqualNP.Outside.L_lib_27619.flip (col 42) (col 43),
        PEqualNP.Outside.L_lib_27619.flip (col 14) (col 46)] at q18
      have q19 := PEqualNP.Outside.L_lib_27619.square (col 15) (col 27) (col 29) (col 40)
        e65 e50 e72 (Ne.symm e68)
      rw [PEqualNP.Outside.L_lib_27619.flip (col 15) (col 40)] at q19
      have q20 := PEqualNP.Outside.L_lib_27619.square (col 16) (col 31) (col 24) (col 48)
        e53 e73 e33 e74
      rw [PEqualNP.Outside.L_lib_27619.flip (col 24) (col 31),
        PEqualNP.Outside.L_lib_27619.flip (col 16) (col 48)] at q20
      have q21 := PEqualNP.Outside.L_lib_27619.square (col 16) (col 48) (col 30) (col 49)
        (Ne.symm e74) (Ne.symm e36) e52 (Ne.symm e46)
      rw [PEqualNP.Outside.L_lib_27619.flip (col 30) (col 48),
        PEqualNP.Outside.L_lib_27619.flip (col 16) (col 49)] at q21
      have q22 := PEqualNP.Outside.L_lib_27619.square (col 20) (col 29) (col 40) (col 43)
        e75 e72 e69 e76
      rw [PEqualNP.Outside.L_lib_27619.flip (col 20) (col 43)] at q22
      have q23 := PEqualNP.Outside.L_lib_27619.square (col 20) (col 43) (col 42) (col 47)
        (Ne.symm e76) e71 e56 e77
      rw [PEqualNP.Outside.L_lib_27619.flip (col 42) (col 43),
        PEqualNP.Outside.L_lib_27619.flip (col 20) (col 47)] at q23
      have q24 := PEqualNP.Outside.L_lib_27619.square (col 20) (col 29) (col 51) (col 47)
        e75 e78 e58 e77
      rw [PEqualNP.Outside.L_lib_27619.flip (col 47) (col 51),
        PEqualNP.Outside.L_lib_27619.flip (col 20) (col 47)] at q24
      have q25 := PEqualNP.Outside.L_lib_27619.square (col 24) (col 31) (col 29) (col 51)
        (Ne.symm e73) e54 e78 extra1
      rw [PEqualNP.Outside.L_lib_27619.flip (col 29) (col 31),
        PEqualNP.Outside.L_lib_27619.flip (col 24) (col 51)] at q25
      let d0 := PEqualNP.Outside.L_lib_27619.step (col 29) (col 46)
      let d1 := PEqualNP.Outside.L_lib_27619.step (col 29) (col 51)
      let d2 := PEqualNP.Outside.L_lib_27619.step (col 42) (col 46)
      let d3 := PEqualNP.Outside.L_lib_27619.step (col 42) (col 47)
      let d4 := PEqualNP.Outside.L_lib_27619.step (col 47) (col 51)
      have total := 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero q0 (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q1)) 
        (PEqualNP.Outside.L_lib_27619.addZero q2 (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q3))) 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero q4 q5) 
        (PEqualNP.Outside.L_lib_27619.addZero (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q6) (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q7)))) 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q8) (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q9)) 
        (PEqualNP.Outside.L_lib_27619.addZero (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q10) q11)) 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q12) q13) 
        (PEqualNP.Outside.L_lib_27619.addZero (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q14) q15)))) 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q16) q17) 
        (PEqualNP.Outside.L_lib_27619.addZero q18 q19)) 
        (PEqualNP.Outside.L_lib_27619.addZero 
        (PEqualNP.Outside.L_lib_27619.addZero q20 q21) 
        (PEqualNP.Outside.L_lib_27619.addZero (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q22) (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q23)))) 
        (PEqualNP.Outside.L_lib_27619.addZero q24 q25)))
      clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25
      have closed : -d0 + d1 + d2 - d3 - d4 = 0 := by omega
      clear total
      have odd0 := PEqualNP.Outside.L_lib_27619.oddStep (col 29) (col 46) e59
      have odd1 := PEqualNP.Outside.L_lib_27619.oddStep (col 29) (col 51) e78
      have odd2 := PEqualNP.Outside.L_lib_27619.oddStep (col 42) (col 46) (Ne.symm e60)
      have odd3 := PEqualNP.Outside.L_lib_27619.oddStep (col 42) (col 47) e56
      have odd4 := PEqualNP.Outside.L_lib_27619.oddStep (col 47) (col 51) (Ne.symm e58)
      omega
    exact e79 (same0.symm.trans same1)
  have same1 : col 34 = col 26 := by
    by_contra extra0
    have q0 := PEqualNP.Outside.L_lib_27619.square (col 5) (col 22) (col 12) (col 39)
      e80 e81 e82 e83
    rw [PEqualNP.Outside.L_lib_27619.flip (col 12) (col 22),
      PEqualNP.Outside.L_lib_27619.flip (col 5) (col 39)] at q0
    have q1 := PEqualNP.Outside.L_lib_27619.square (col 5) (col 26) (col 34) (col 39)
      e84 (Ne.symm extra0) e85 e83
    rw [PEqualNP.Outside.L_lib_27619.flip (col 5) (col 39)] at q1
    have q2 := PEqualNP.Outside.L_lib_27619.square (col 5) (col 22) (col 41) (col 26)
      e80 e86 e87 (Ne.symm e84)
    rw [PEqualNP.Outside.L_lib_27619.flip (col 26) (col 41),
      PEqualNP.Outside.L_lib_27619.flip (col 5) (col 26)] at q2
    have q3 := PEqualNP.Outside.L_lib_27619.square (col 10) (col 23) (col 12) (col 39)
      e88 e89 e82 e90
    rw [PEqualNP.Outside.L_lib_27619.flip (col 12) (col 23),
      PEqualNP.Outside.L_lib_27619.flip (col 10) (col 39)] at q3
    have q4 := PEqualNP.Outside.L_lib_27619.square (col 10) (col 23) (col 26) (col 41)
      e88 e91 (Ne.symm e87) e92
    rw [PEqualNP.Outside.L_lib_27619.flip (col 10) (col 41)] at q4
    have q5 := PEqualNP.Outside.L_lib_27619.square (col 10) (col 39) (col 45) (col 41)
      (Ne.symm e90) e93 e94 e92
    rw [PEqualNP.Outside.L_lib_27619.flip (col 41) (col 45),
      PEqualNP.Outside.L_lib_27619.flip (col 10) (col 41)] at q5
    have q6 := PEqualNP.Outside.L_lib_27619.square (col 11) (col 22) (col 12) (col 23)
      e95 e81 (Ne.symm e89) e96
    rw [PEqualNP.Outside.L_lib_27619.flip (col 12) (col 22),
      PEqualNP.Outside.L_lib_27619.flip (col 11) (col 23)] at q6
    have q7 := PEqualNP.Outside.L_lib_27619.square (col 11) (col 23) (col 26) (col 34)
      (Ne.symm e96) e91 (Ne.symm extra0) e97
    rw [PEqualNP.Outside.L_lib_27619.flip (col 11) (col 34)] at q7
    have q8 := PEqualNP.Outside.L_lib_27619.square (col 11) (col 34) (col 39) (col 45)
      (Ne.symm e97) e85 e93 e98
    rw [PEqualNP.Outside.L_lib_27619.flip (col 11) (col 45)] at q8
    have q9 := PEqualNP.Outside.L_lib_27619.square (col 11) (col 22) (col 41) (col 45)
      e95 e86 (Ne.symm e94) e98
    rw [PEqualNP.Outside.L_lib_27619.flip (col 11) (col 45)] at q9
    let d0 := PEqualNP.Outside.L_lib_27619.step (col 26) (col 34)
    let d1 := PEqualNP.Outside.L_lib_27619.step (col 26) (col 41)
    let d2 := PEqualNP.Outside.L_lib_27619.step (col 34) (col 39)
    let d3 := PEqualNP.Outside.L_lib_27619.step (col 39) (col 45)
    let d4 := PEqualNP.Outside.L_lib_27619.step (col 41) (col 45)
    have total := 
      (PEqualNP.Outside.L_lib_27619.addZero 
      (PEqualNP.Outside.L_lib_27619.addZero 
      (PEqualNP.Outside.L_lib_27619.addZero 
      (PEqualNP.Outside.L_lib_27619.addZero q0 (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q1)) 
      (PEqualNP.Outside.L_lib_27619.addZero (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q2) (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q3))) 
      (PEqualNP.Outside.L_lib_27619.addZero 
      (PEqualNP.Outside.L_lib_27619.addZero q4 (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q5)) 
      (PEqualNP.Outside.L_lib_27619.addZero (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q6) (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q7)))) 
      (PEqualNP.Outside.L_lib_27619.addZero (PEqualNP.Outside.L_lib_27619.scaleZero (-1) q8) q9))
    clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q9
    have closed : -d0 + d1 - d2 - d3 + d4 = 0 := by omega
    clear total
    have odd0 := PEqualNP.Outside.L_lib_27619.oddStep (col 26) (col 34) (Ne.symm extra0)
    have odd1 := PEqualNP.Outside.L_lib_27619.oddStep (col 26) (col 41) (Ne.symm e87)
    have odd2 := PEqualNP.Outside.L_lib_27619.oddStep (col 34) (col 39) e85
    have odd3 := PEqualNP.Outside.L_lib_27619.oddStep (col 39) (col 45) e93
    have odd4 := PEqualNP.Outside.L_lib_27619.oddStep (col 41) (col 45) (Ne.symm e94)
    omega
  exact e99 (same0.symm.trans same1)
