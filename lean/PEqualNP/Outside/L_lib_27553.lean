import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27553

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

end PEqualNP.Outside.L_lib_27553

theorem PEqualNP.Outside.L_lib_27553 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 7), (0, 8), (0, 35), (0, 43), (1, 4), (1, 7), (1, 34), (1, 35), (1, 38), (2, 13), (2, 18), (2, 39), (3, 24), (3, 25), (3, 37), (3, 44), (4, 12), (4, 14), (4, 16), (4, 33), (5, 9), (5, 17), (5, 34), (5, 36), (6, 11), (6, 37), (6, 40), (6, 44), (7, 16), (8, 9), (8, 16), (8, 23), (9, 26), (9, 43), (10, 18), (10, 24), (10, 41), (10, 44), (11, 12), (11, 25), (11, 27), (12, 32), (12, 37), (13, 22), (13, 28), (13, 31), (13, 42), (14, 25), (14, 27), (14, 37), (15, 18), (15, 24), (15, 33), (15, 39), (16, 36), (17, 19), (17, 27), (17, 45), (18, 22), (19, 30), (19, 33), (19, 39), (20, 21), (20, 40), (20, 41), (20, 44), (21, 31), (21, 42), (21, 45), (22, 41), (23, 26), (23, 29), (23, 36), (24, 32), (25, 32), (26, 34), (26, 38), (27, 40), (28, 30), (28, 39), (29, 35), (29, 38), (29, 43), (30, 42), (30, 45), (31, 41), (32, 33), (36, 43), (40, 45)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE hex
  subst E
  obtain ⟨col, proper⟩ := hex
  have e0 : col 0 ≠ col 7 :=
    proper (0, 7) (List.getElem_mem (n := 0) (by decide))
  have e1 : col 7 ≠ col 1 :=
    (proper (1, 7) (List.getElem_mem (n := 5) (by decide))).symm
  have e2 : col 1 ≠ col 35 :=
    proper (1, 35) (List.getElem_mem (n := 7) (by decide))
  have e3 : col 35 ≠ col 0 :=
    (proper (0, 35) (List.getElem_mem (n := 2) (by decide))).symm
  have e4 : col 0 ≠ col 8 :=
    proper (0, 8) (List.getElem_mem (n := 1) (by decide))
  have e5 : col 8 ≠ col 9 :=
    proper (8, 9) (List.getElem_mem (n := 29) (by decide))
  have e6 : col 9 ≠ col 43 :=
    proper (9, 43) (List.getElem_mem (n := 33) (by decide))
  have e7 : col 43 ≠ col 0 :=
    (proper (0, 43) (List.getElem_mem (n := 3) (by decide))).symm
  have e8 : col 7 ≠ col 16 :=
    proper (7, 16) (List.getElem_mem (n := 28) (by decide))
  have e9 : col 16 ≠ col 8 :=
    (proper (8, 16) (List.getElem_mem (n := 30) (by decide))).symm
  have e10 : col 35 ≠ col 29 :=
    (proper (29, 35) (List.getElem_mem (n := 80) (by decide))).symm
  have e11 : col 29 ≠ col 43 :=
    proper (29, 43) (List.getElem_mem (n := 82) (by decide))
  have e12 : col 1 ≠ col 4 :=
    proper (1, 4) (List.getElem_mem (n := 4) (by decide))
  have e13 : col 5 ≠ col 34 :=
    proper (5, 34) (List.getElem_mem (n := 22) (by decide))
  have e14 : col 34 ≠ col 1 :=
    (proper (1, 34) (List.getElem_mem (n := 6) (by decide))).symm
  have e15 : col 4 ≠ col 16 :=
    proper (4, 16) (List.getElem_mem (n := 18) (by decide))
  have e16 : col 34 ≠ col 26 :=
    (proper (26, 34) (List.getElem_mem (n := 75) (by decide))).symm
  have e17 : col 26 ≠ col 38 :=
    proper (26, 38) (List.getElem_mem (n := 76) (by decide))
  have e18 : col 38 ≠ col 1 :=
    (proper (1, 38) (List.getElem_mem (n := 8) (by decide))).symm
  have e19 : col 29 ≠ col 38 :=
    proper (29, 38) (List.getElem_mem (n := 81) (by decide))
  have e20 : col 5 ≠ col 36 :=
    proper (5, 36) (List.getElem_mem (n := 23) (by decide))
  have e21 : col 36 ≠ col 16 :=
    (proper (16, 36) (List.getElem_mem (n := 54) (by decide))).symm
  have e22 : col 5 ≠ col 9 :=
    proper (5, 9) (List.getElem_mem (n := 20) (by decide))
  have e23 : col 9 ≠ col 26 :=
    proper (9, 26) (List.getElem_mem (n := 32) (by decide))
  have e24 : col 43 ≠ col 36 :=
    (proper (36, 43) (List.getElem_mem (n := 87) (by decide))).symm
  have e25 : col 26 ≠ col 23 :=
    (proper (23, 26) (List.getElem_mem (n := 70) (by decide))).symm
  have e26 : col 23 ≠ col 8 :=
    (proper (8, 23) (List.getElem_mem (n := 31) (by decide))).symm
  have e27 : col 36 ≠ col 23 :=
    (proper (23, 36) (List.getElem_mem (n := 72) (by decide))).symm
  have e28 : col 29 ≠ col 23 :=
    (proper (23, 29) (List.getElem_mem (n := 71) (by decide))).symm
  have e29 : col 2 ≠ col 18 :=
    proper (2, 18) (List.getElem_mem (n := 10) (by decide))
  have e30 : col 18 ≠ col 15 :=
    (proper (15, 18) (List.getElem_mem (n := 50) (by decide))).symm
  have e31 : col 15 ≠ col 39 :=
    proper (15, 39) (List.getElem_mem (n := 53) (by decide))
  have e32 : col 39 ≠ col 2 :=
    (proper (2, 39) (List.getElem_mem (n := 11) (by decide))).symm
  have e33 : col 2 ≠ col 13 :=
    proper (2, 13) (List.getElem_mem (n := 9) (by decide))
  have e34 : col 13 ≠ col 22 :=
    proper (13, 22) (List.getElem_mem (n := 43) (by decide))
  have e35 : col 22 ≠ col 18 :=
    (proper (18, 22) (List.getElem_mem (n := 58) (by decide))).symm
  have e36 : col 13 ≠ col 28 :=
    proper (13, 28) (List.getElem_mem (n := 44) (by decide))
  have e37 : col 28 ≠ col 39 :=
    proper (28, 39) (List.getElem_mem (n := 79) (by decide))
  have e38 : col 3 ≠ col 37 :=
    proper (3, 37) (List.getElem_mem (n := 14) (by decide))
  have e39 : col 37 ≠ col 6 :=
    (proper (6, 37) (List.getElem_mem (n := 25) (by decide))).symm
  have e40 : col 6 ≠ col 44 :=
    proper (6, 44) (List.getElem_mem (n := 27) (by decide))
  have e41 : col 44 ≠ col 3 :=
    (proper (3, 44) (List.getElem_mem (n := 15) (by decide))).symm
  have e42 : col 3 ≠ col 24 :=
    proper (3, 24) (List.getElem_mem (n := 12) (by decide))
  have e43 : col 24 ≠ col 10 :=
    (proper (10, 24) (List.getElem_mem (n := 35) (by decide))).symm
  have e44 : col 10 ≠ col 44 :=
    proper (10, 44) (List.getElem_mem (n := 37) (by decide))
  have e45 : col 3 ≠ col 25 :=
    proper (3, 25) (List.getElem_mem (n := 13) (by decide))
  have e46 : col 25 ≠ col 14 :=
    (proper (14, 25) (List.getElem_mem (n := 47) (by decide))).symm
  have e47 : col 14 ≠ col 37 :=
    proper (14, 37) (List.getElem_mem (n := 49) (by decide))
  have e48 : col 24 ≠ col 32 :=
    proper (24, 32) (List.getElem_mem (n := 73) (by decide))
  have e49 : col 32 ≠ col 25 :=
    (proper (25, 32) (List.getElem_mem (n := 74) (by decide))).symm
  have e50 : col 17 ≠ col 19 :=
    proper (17, 19) (List.getElem_mem (n := 55) (by decide))
  have e51 : col 19 ≠ col 33 :=
    proper (19, 33) (List.getElem_mem (n := 60) (by decide))
  have e52 : col 33 ≠ col 4 :=
    (proper (4, 33) (List.getElem_mem (n := 19) (by decide))).symm
  have e53 : col 4 ≠ col 14 :=
    proper (4, 14) (List.getElem_mem (n := 17) (by decide))
  have e54 : col 14 ≠ col 27 :=
    proper (14, 27) (List.getElem_mem (n := 48) (by decide))
  have e55 : col 27 ≠ col 17 :=
    (proper (17, 27) (List.getElem_mem (n := 56) (by decide))).symm
  have e56 : col 4 ≠ col 12 :=
    proper (4, 12) (List.getElem_mem (n := 16) (by decide))
  have e57 : col 12 ≠ col 32 :=
    proper (12, 32) (List.getElem_mem (n := 41) (by decide))
  have e58 : col 32 ≠ col 33 :=
    proper (32, 33) (List.getElem_mem (n := 86) (by decide))
  have e59 : col 12 ≠ col 37 :=
    proper (12, 37) (List.getElem_mem (n := 42) (by decide))
  have e60 : col 6 ≠ col 11 :=
    proper (6, 11) (List.getElem_mem (n := 24) (by decide))
  have e61 : col 11 ≠ col 12 :=
    proper (11, 12) (List.getElem_mem (n := 38) (by decide))
  have e62 : col 6 ≠ col 40 :=
    proper (6, 40) (List.getElem_mem (n := 26) (by decide))
  have e63 : col 40 ≠ col 20 :=
    (proper (20, 40) (List.getElem_mem (n := 63) (by decide))).symm
  have e64 : col 20 ≠ col 44 :=
    proper (20, 44) (List.getElem_mem (n := 65) (by decide))
  have e65 : col 11 ≠ col 27 :=
    proper (11, 27) (List.getElem_mem (n := 40) (by decide))
  have e66 : col 27 ≠ col 40 :=
    proper (27, 40) (List.getElem_mem (n := 77) (by decide))
  have e67 : col 10 ≠ col 18 :=
    proper (10, 18) (List.getElem_mem (n := 34) (by decide))
  have e68 : col 15 ≠ col 24 :=
    proper (15, 24) (List.getElem_mem (n := 51) (by decide))
  have e69 : col 10 ≠ col 41 :=
    proper (10, 41) (List.getElem_mem (n := 36) (by decide))
  have e70 : col 41 ≠ col 20 :=
    (proper (20, 41) (List.getElem_mem (n := 64) (by decide))).symm
  have e71 : col 22 ≠ col 41 :=
    proper (22, 41) (List.getElem_mem (n := 69) (by decide))
  have e72 : col 11 ≠ col 25 :=
    proper (11, 25) (List.getElem_mem (n := 39) (by decide))
  have e73 : col 13 ≠ col 31 :=
    proper (13, 31) (List.getElem_mem (n := 45) (by decide))
  have e74 : col 31 ≠ col 21 :=
    (proper (21, 31) (List.getElem_mem (n := 66) (by decide))).symm
  have e75 : col 21 ≠ col 42 :=
    proper (21, 42) (List.getElem_mem (n := 67) (by decide))
  have e76 : col 42 ≠ col 13 :=
    (proper (13, 42) (List.getElem_mem (n := 46) (by decide))).symm
  have e77 : col 28 ≠ col 30 :=
    proper (28, 30) (List.getElem_mem (n := 78) (by decide))
  have e78 : col 30 ≠ col 42 :=
    proper (30, 42) (List.getElem_mem (n := 83) (by decide))
  have e79 : col 41 ≠ col 31 :=
    (proper (31, 41) (List.getElem_mem (n := 85) (by decide))).symm
  have e80 : col 15 ≠ col 33 :=
    proper (15, 33) (List.getElem_mem (n := 52) (by decide))
  have e81 : col 19 ≠ col 39 :=
    proper (19, 39) (List.getElem_mem (n := 61) (by decide))
  have e82 : col 19 ≠ col 30 :=
    proper (19, 30) (List.getElem_mem (n := 59) (by decide))
  have e83 : col 30 ≠ col 45 :=
    proper (30, 45) (List.getElem_mem (n := 84) (by decide))
  have e84 : col 45 ≠ col 17 :=
    (proper (17, 45) (List.getElem_mem (n := 57) (by decide))).symm
  have e85 : col 40 ≠ col 45 :=
    proper (40, 45) (List.getElem_mem (n := 88) (by decide))
  have e86 : col 20 ≠ col 21 :=
    proper (20, 21) (List.getElem_mem (n := 62) (by decide))
  have e87 : col 21 ≠ col 45 :=
    proper (21, 45) (List.getElem_mem (n := 68) (by decide))
  have e88 : col 5 ≠ col 17 :=
    proper (5, 17) (List.getElem_mem (n := 21) (by decide))
  have same0 : col 4 = col 5 := by
    by_contra extra0
    have q0 := PEqualNP.Outside.L_lib_27553.square (col 0) (col 7) (col 1) (col 35)
      e0 e1 e2 e3
    rw [PEqualNP.Outside.L_lib_27553.flip (col 1) (col 7),
      PEqualNP.Outside.L_lib_27553.flip (col 0) (col 35)] at q0
    have q1 := PEqualNP.Outside.L_lib_27553.square (col 0) (col 8) (col 9) (col 43)
      e4 e5 e6 e7
    rw [PEqualNP.Outside.L_lib_27553.flip (col 0) (col 43)] at q1
    have q2 := PEqualNP.Outside.L_lib_27553.square (col 0) (col 7) (col 16) (col 8)
      e0 e8 e9 (Ne.symm e4)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 8) (col 16),
      PEqualNP.Outside.L_lib_27553.flip (col 0) (col 8)] at q2
    have q3 := PEqualNP.Outside.L_lib_27553.square (col 0) (col 35) (col 29) (col 43)
      (Ne.symm e3) e10 e11 e7
    rw [PEqualNP.Outside.L_lib_27553.flip (col 29) (col 35),
      PEqualNP.Outside.L_lib_27553.flip (col 0) (col 43)] at q3
    have q4 := PEqualNP.Outside.L_lib_27553.square (col 1) (col 4) (col 5) (col 34)
      e12 extra0 e13 e14
    rw [PEqualNP.Outside.L_lib_27553.flip (col 1) (col 34)] at q4
    have q5 := PEqualNP.Outside.L_lib_27553.square (col 1) (col 4) (col 16) (col 7)
      e12 e15 (Ne.symm e8) e1
    rw [PEqualNP.Outside.L_lib_27553.flip (col 7) (col 16),
      PEqualNP.Outside.L_lib_27553.flip (col 1) (col 7)] at q5
    have q6 := PEqualNP.Outside.L_lib_27553.square (col 1) (col 34) (col 26) (col 38)
      (Ne.symm e14) e16 e17 e18
    rw [PEqualNP.Outside.L_lib_27553.flip (col 26) (col 34),
      PEqualNP.Outside.L_lib_27553.flip (col 1) (col 38)] at q6
    have q7 := PEqualNP.Outside.L_lib_27553.square (col 1) (col 35) (col 29) (col 38)
      e2 e10 e19 e18
    rw [PEqualNP.Outside.L_lib_27553.flip (col 29) (col 35),
      PEqualNP.Outside.L_lib_27553.flip (col 1) (col 38)] at q7
    have q8 := PEqualNP.Outside.L_lib_27553.square (col 4) (col 5) (col 36) (col 16)
      extra0 e20 e21 (Ne.symm e15)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 16) (col 36),
      PEqualNP.Outside.L_lib_27553.flip (col 4) (col 16)] at q8
    have q9 := PEqualNP.Outside.L_lib_27553.square (col 5) (col 9) (col 26) (col 34)
      e22 e23 (Ne.symm e16) (Ne.symm e13)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 5) (col 34)] at q9
    have q10 := PEqualNP.Outside.L_lib_27553.square (col 5) (col 9) (col 43) (col 36)
      e22 e6 e24 (Ne.symm e20)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 36) (col 43),
      PEqualNP.Outside.L_lib_27553.flip (col 5) (col 36)] at q10
    have q11 := PEqualNP.Outside.L_lib_27553.square (col 8) (col 9) (col 26) (col 23)
      e5 e23 e25 e26
    rw [PEqualNP.Outside.L_lib_27553.flip (col 23) (col 26),
      PEqualNP.Outside.L_lib_27553.flip (col 8) (col 23)] at q11
    have q12 := PEqualNP.Outside.L_lib_27553.square (col 8) (col 16) (col 36) (col 23)
      (Ne.symm e9) (Ne.symm e21) e27 e26
    rw [PEqualNP.Outside.L_lib_27553.flip (col 23) (col 36),
      PEqualNP.Outside.L_lib_27553.flip (col 8) (col 23)] at q12
    have q13 := PEqualNP.Outside.L_lib_27553.square (col 23) (col 26) (col 38) (col 29)
      (Ne.symm e25) e17 (Ne.symm e19) e28
    rw [PEqualNP.Outside.L_lib_27553.flip (col 29) (col 38),
      PEqualNP.Outside.L_lib_27553.flip (col 23) (col 29)] at q13
    have q14 := PEqualNP.Outside.L_lib_27553.square (col 23) (col 29) (col 43) (col 36)
      (Ne.symm e28) e11 e24 e27
    rw [PEqualNP.Outside.L_lib_27553.flip (col 36) (col 43),
      PEqualNP.Outside.L_lib_27553.flip (col 23) (col 36)] at q14
    let d0 := PEqualNP.Outside.L_lib_27553.step (col 9) (col 26)
    let d1 := PEqualNP.Outside.L_lib_27553.step (col 9) (col 43)
    let d2 := PEqualNP.Outside.L_lib_27553.step (col 26) (col 38)
    let d3 := PEqualNP.Outside.L_lib_27553.step (col 29) (col 38)
    let d4 := PEqualNP.Outside.L_lib_27553.step (col 29) (col 43)
    have total := 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero q0 (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q1)) 
      (PEqualNP.Outside.L_lib_27553.addZero (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q2) q3)) 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero q4 (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q5)) 
      (PEqualNP.Outside.L_lib_27553.addZero q6 (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q7)))) 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q8) q9) 
      (PEqualNP.Outside.L_lib_27553.addZero (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q10) q11)) 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q12) q13) q14)))
    clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
    have closed : d0 - d1 + d2 - d3 + d4 = 0 := by omega
    clear total
    have odd0 := PEqualNP.Outside.L_lib_27553.oddStep (col 9) (col 26) e23
    have odd1 := PEqualNP.Outside.L_lib_27553.oddStep (col 9) (col 43) e6
    have odd2 := PEqualNP.Outside.L_lib_27553.oddStep (col 26) (col 38) e17
    have odd3 := PEqualNP.Outside.L_lib_27553.oddStep (col 29) (col 38) e19
    have odd4 := PEqualNP.Outside.L_lib_27553.oddStep (col 29) (col 43) e11
    omega
  have same1 : col 4 = col 17 := by
    by_contra extra0
    have q0 := PEqualNP.Outside.L_lib_27553.square (col 2) (col 18) (col 15) (col 39)
      e29 e30 e31 e32
    rw [PEqualNP.Outside.L_lib_27553.flip (col 15) (col 18),
      PEqualNP.Outside.L_lib_27553.flip (col 2) (col 39)] at q0
    have q1 := PEqualNP.Outside.L_lib_27553.square (col 2) (col 13) (col 22) (col 18)
      e33 e34 e35 (Ne.symm e29)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 18) (col 22),
      PEqualNP.Outside.L_lib_27553.flip (col 2) (col 18)] at q1
    have q2 := PEqualNP.Outside.L_lib_27553.square (col 2) (col 13) (col 28) (col 39)
      e33 e36 e37 e32
    rw [PEqualNP.Outside.L_lib_27553.flip (col 2) (col 39)] at q2
    have q3 := PEqualNP.Outside.L_lib_27553.square (col 3) (col 37) (col 6) (col 44)
      e38 e39 e40 e41
    rw [PEqualNP.Outside.L_lib_27553.flip (col 6) (col 37),
      PEqualNP.Outside.L_lib_27553.flip (col 3) (col 44)] at q3
    have q4 := PEqualNP.Outside.L_lib_27553.square (col 3) (col 24) (col 10) (col 44)
      e42 e43 e44 e41
    rw [PEqualNP.Outside.L_lib_27553.flip (col 10) (col 24),
      PEqualNP.Outside.L_lib_27553.flip (col 3) (col 44)] at q4
    have q5 := PEqualNP.Outside.L_lib_27553.square (col 3) (col 25) (col 14) (col 37)
      e45 e46 e47 (Ne.symm e38)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 14) (col 25),
      PEqualNP.Outside.L_lib_27553.flip (col 3) (col 37)] at q5
    have q6 := PEqualNP.Outside.L_lib_27553.square (col 3) (col 24) (col 32) (col 25)
      e42 e48 e49 (Ne.symm e45)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 25) (col 32),
      PEqualNP.Outside.L_lib_27553.flip (col 3) (col 25)] at q6
    have q7 := PEqualNP.Outside.L_lib_27553.square (col 4) (col 17) (col 19) (col 33)
      extra0 e50 e51 e52
    rw [PEqualNP.Outside.L_lib_27553.flip (col 4) (col 33)] at q7
    have q8 := PEqualNP.Outside.L_lib_27553.square (col 4) (col 14) (col 27) (col 17)
      e53 e54 e55 (Ne.symm extra0)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 17) (col 27),
      PEqualNP.Outside.L_lib_27553.flip (col 4) (col 17)] at q8
    have q9 := PEqualNP.Outside.L_lib_27553.square (col 4) (col 12) (col 32) (col 33)
      e56 e57 e58 e52
    rw [PEqualNP.Outside.L_lib_27553.flip (col 4) (col 33)] at q9
    have q10 := PEqualNP.Outside.L_lib_27553.square (col 4) (col 12) (col 37) (col 14)
      e56 e59 (Ne.symm e47) (Ne.symm e53)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 14) (col 37),
      PEqualNP.Outside.L_lib_27553.flip (col 4) (col 14)] at q10
    have q11 := PEqualNP.Outside.L_lib_27553.square (col 6) (col 11) (col 12) (col 37)
      e60 e61 e59 e39
    rw [PEqualNP.Outside.L_lib_27553.flip (col 6) (col 37)] at q11
    have q12 := PEqualNP.Outside.L_lib_27553.square (col 6) (col 40) (col 20) (col 44)
      e62 e63 e64 (Ne.symm e40)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 20) (col 40),
      PEqualNP.Outside.L_lib_27553.flip (col 6) (col 44)] at q12
    have q13 := PEqualNP.Outside.L_lib_27553.square (col 6) (col 11) (col 27) (col 40)
      e60 e65 e66 (Ne.symm e62)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 6) (col 40)] at q13
    have q14 := PEqualNP.Outside.L_lib_27553.square (col 10) (col 18) (col 15) (col 24)
      e67 e30 e68 e43
    rw [PEqualNP.Outside.L_lib_27553.flip (col 15) (col 18),
      PEqualNP.Outside.L_lib_27553.flip (col 10) (col 24)] at q14
    have q15 := PEqualNP.Outside.L_lib_27553.square (col 10) (col 41) (col 20) (col 44)
      e69 e70 e64 (Ne.symm e44)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 20) (col 41),
      PEqualNP.Outside.L_lib_27553.flip (col 10) (col 44)] at q15
    have q16 := PEqualNP.Outside.L_lib_27553.square (col 10) (col 18) (col 22) (col 41)
      e67 (Ne.symm e35) e71 (Ne.symm e69)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 10) (col 41)] at q16
    have q17 := PEqualNP.Outside.L_lib_27553.square (col 11) (col 25) (col 14) (col 27)
      e72 e46 e54 (Ne.symm e65)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 14) (col 25),
      PEqualNP.Outside.L_lib_27553.flip (col 11) (col 27)] at q17
    have q18 := PEqualNP.Outside.L_lib_27553.square (col 11) (col 12) (col 32) (col 25)
      e61 e57 e49 (Ne.symm e72)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 25) (col 32),
      PEqualNP.Outside.L_lib_27553.flip (col 11) (col 25)] at q18
    have q19 := PEqualNP.Outside.L_lib_27553.square (col 13) (col 31) (col 21) (col 42)
      e73 e74 e75 e76
    rw [PEqualNP.Outside.L_lib_27553.flip (col 21) (col 31),
      PEqualNP.Outside.L_lib_27553.flip (col 13) (col 42)] at q19
    have q20 := PEqualNP.Outside.L_lib_27553.square (col 13) (col 28) (col 30) (col 42)
      e36 e77 e78 e76
    rw [PEqualNP.Outside.L_lib_27553.flip (col 13) (col 42)] at q20
    have q21 := PEqualNP.Outside.L_lib_27553.square (col 13) (col 22) (col 41) (col 31)
      e34 e71 e79 (Ne.symm e73)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 31) (col 41),
      PEqualNP.Outside.L_lib_27553.flip (col 13) (col 31)] at q21
    have q22 := PEqualNP.Outside.L_lib_27553.square (col 15) (col 33) (col 19) (col 39)
      e80 (Ne.symm e51) e81 (Ne.symm e31)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 19) (col 33),
      PEqualNP.Outside.L_lib_27553.flip (col 15) (col 39)] at q22
    have q23 := PEqualNP.Outside.L_lib_27553.square (col 15) (col 24) (col 32) (col 33)
      e68 e48 e58 (Ne.symm e80)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 15) (col 33)] at q23
    have q24 := PEqualNP.Outside.L_lib_27553.square (col 17) (col 19) (col 30) (col 45)
      e50 e82 e83 e84
    rw [PEqualNP.Outside.L_lib_27553.flip (col 17) (col 45)] at q24
    have q25 := PEqualNP.Outside.L_lib_27553.square (col 17) (col 27) (col 40) (col 45)
      (Ne.symm e55) e66 e85 e84
    rw [PEqualNP.Outside.L_lib_27553.flip (col 17) (col 45)] at q25
    have q26 := PEqualNP.Outside.L_lib_27553.square (col 19) (col 30) (col 28) (col 39)
      e82 (Ne.symm e77) e37 (Ne.symm e81)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 28) (col 30),
      PEqualNP.Outside.L_lib_27553.flip (col 19) (col 39)] at q26
    have q27 := PEqualNP.Outside.L_lib_27553.square (col 20) (col 21) (col 31) (col 41)
      e86 (Ne.symm e74) (Ne.symm e79) e70
    rw [PEqualNP.Outside.L_lib_27553.flip (col 20) (col 41)] at q27
    have q28 := PEqualNP.Outside.L_lib_27553.square (col 20) (col 21) (col 45) (col 40)
      e86 e87 (Ne.symm e85) e63
    rw [PEqualNP.Outside.L_lib_27553.flip (col 40) (col 45),
      PEqualNP.Outside.L_lib_27553.flip (col 20) (col 40)] at q28
    have q29 := PEqualNP.Outside.L_lib_27553.square (col 21) (col 42) (col 30) (col 45)
      e75 (Ne.symm e78) e83 (Ne.symm e87)
    rw [PEqualNP.Outside.L_lib_27553.flip (col 30) (col 42),
      PEqualNP.Outside.L_lib_27553.flip (col 21) (col 45)] at q29
    let d0 := PEqualNP.Outside.L_lib_27553.step (col 14) (col 25)
    let d1 := PEqualNP.Outside.L_lib_27553.step (col 14) (col 27)
    let d2 := PEqualNP.Outside.L_lib_27553.step (col 19) (col 33)
    let d3 := PEqualNP.Outside.L_lib_27553.step (col 19) (col 39)
    let d4 := PEqualNP.Outside.L_lib_27553.step (col 25) (col 32)
    let d5 := PEqualNP.Outside.L_lib_27553.step (col 27) (col 40)
    let d6 := PEqualNP.Outside.L_lib_27553.step (col 28) (col 30)
    let d7 := PEqualNP.Outside.L_lib_27553.step (col 28) (col 39)
    let d8 := PEqualNP.Outside.L_lib_27553.step (col 30) (col 45)
    let d9 := PEqualNP.Outside.L_lib_27553.step (col 32) (col 33)
    let d10 := PEqualNP.Outside.L_lib_27553.step (col 40) (col 45)
    have total := 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero q0 q1) 
      (PEqualNP.Outside.L_lib_27553.addZero (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q2) (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q3))) 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero q4 (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q5)) 
      (PEqualNP.Outside.L_lib_27553.addZero (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q6) (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q7)))) 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q8) q9) 
      (PEqualNP.Outside.L_lib_27553.addZero (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q10) q11)) 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q12) (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q13)) 
      (PEqualNP.Outside.L_lib_27553.addZero (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q14) q15)))) 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero q16 (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q17)) 
      (PEqualNP.Outside.L_lib_27553.addZero (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q18) (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q19))) 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero q20 (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q21)) 
      (PEqualNP.Outside.L_lib_27553.addZero q22 q23))) 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero 
      (PEqualNP.Outside.L_lib_27553.addZero q24 (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q25)) 
      (PEqualNP.Outside.L_lib_27553.addZero (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q26) (PEqualNP.Outside.L_lib_27553.scaleZero (-1) q27))) 
      (PEqualNP.Outside.L_lib_27553.addZero q28 q29))))
    clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29
    have closed : d0 - d1 - d2 + d3 + d4 - d5 + d6 - d7 + d8 + d9 - d10 = 0 := by omega
    clear total
    have odd0 := PEqualNP.Outside.L_lib_27553.oddStep (col 14) (col 25) (Ne.symm e46)
    have odd1 := PEqualNP.Outside.L_lib_27553.oddStep (col 14) (col 27) e54
    have odd2 := PEqualNP.Outside.L_lib_27553.oddStep (col 19) (col 33) e51
    have odd3 := PEqualNP.Outside.L_lib_27553.oddStep (col 19) (col 39) e81
    have odd4 := PEqualNP.Outside.L_lib_27553.oddStep (col 25) (col 32) (Ne.symm e49)
    have odd5 := PEqualNP.Outside.L_lib_27553.oddStep (col 27) (col 40) e66
    have odd6 := PEqualNP.Outside.L_lib_27553.oddStep (col 28) (col 30) e77
    have odd7 := PEqualNP.Outside.L_lib_27553.oddStep (col 28) (col 39) e37
    have odd8 := PEqualNP.Outside.L_lib_27553.oddStep (col 30) (col 45) e83
    have odd9 := PEqualNP.Outside.L_lib_27553.oddStep (col 32) (col 33) e58
    have odd10 := PEqualNP.Outside.L_lib_27553.oddStep (col 40) (col 45) e85
    omega
  exact e88 (same0.symm.trans same1)
