import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27591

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

private theorem palette :
    ∀ a b c x : Fin 3, a ≠ b → a ≠ c → b ≠ c → x = a ∨ x = b ∨ x = c := by
  decide

private theorem block {x y k : Fin 3} (h : x ≠ y) (hy : y = k) : x ≠ k :=
  fun hx ↦ h (hx.trans hy.symm)

private theorem split0 {p q r : Prop} (h : p ∨ q ∨ r) (hp : ¬p) : q ∨ r :=
  h.resolve_left hp

private theorem split1 {p q r : Prop} (h : p ∨ q ∨ r) (hq : ¬q) : p ∨ r :=
  h.elim Or.inl fun h' ↦ Or.inr (h'.resolve_left hq)

private theorem split2 {p q r : Prop} (h : p ∨ q ∨ r) (hr : ¬r) : p ∨ q :=
  h.elim Or.inl fun h' ↦ Or.inr (h'.resolve_right hr)

private theorem force0 {p q r : Prop} (h : p ∨ q ∨ r) (hq : ¬q) (hr : ¬r) : p :=
  (split1 h hq).resolve_right hr

private theorem force1 {p q r : Prop} (h : p ∨ q ∨ r) (hp : ¬p) (hr : ¬r) : q :=
  (split0 h hp).resolve_right hr

private theorem force2 {p q r : Prop} (h : p ∨ q ∨ r) (hp : ¬p) (hq : ¬q) : r :=
  (split0 h hp).resolve_left hq

private theorem conflict {p q r : Prop} (h : p ∨ q ∨ r) (hp : ¬p) (hq : ¬q) (hr : ¬r) : False :=
  hr (force2 h hp hq)

end PEqualNP.Outside.L_lib_27591

theorem PEqualNP.Outside.L_lib_27591 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 6), (0, 9), (0, 13), (0, 30), (1, 5), (1, 8), (1, 36), (1, 46), (2, 11), (2, 22), (2, 23), (2, 25), (2, 26), (2, 27), (2, 28), (2, 32), (2, 34), (2, 37), (2, 38), (2, 40), (2, 42), (2, 46), (3, 33), (3, 37), (3, 38), (3, 44), (4, 21), (4, 26), (4, 40), (4, 45), (5, 43), (5, 44), (5, 45), (6, 10), (6, 11), (6, 22), (7, 14), (7, 29), (7, 41), (8, 18), (8, 33), (8, 44), (9, 10), (9, 12), (9, 20), (10, 19), (10, 31), (11, 19), (12, 30), (12, 34), (12, 42), (13, 22), (13, 32), (13, 47), (14, 15), (14, 41), (14, 48), (15, 24), (15, 48), (16, 26), (16, 38), (16, 44), (16, 45), (17, 21), (17, 39), (17, 43), (17, 45), (18, 25), (18, 31), (18, 46), (19, 33), (19, 37), (20, 25), (20, 31), (20, 34), (21, 35), (21, 47), (23, 28), (23, 41), (23, 48), (24, 28), (24, 29), (27, 39), (27, 43), (28, 41), (29, 36), (30, 35), (30, 47), (31, 33), (32, 39), (35, 40), (35, 42), (36, 43), (39, 47), (41, 48)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE hex
  subst E
  obtain ⟨col, proper⟩ := hex
  have e0 : col 0 ≠ col 6 :=
    proper (0, 6) (List.getElem_mem (n := 0) (by decide))
  have e1 : col 6 ≠ col 10 :=
    proper (6, 10) (List.getElem_mem (n := 33) (by decide))
  have e2 : col 10 ≠ col 9 :=
    (proper (9, 10) (List.getElem_mem (n := 42) (by decide))).symm
  have e3 : col 9 ≠ col 0 :=
    (proper (0, 9) (List.getElem_mem (n := 1) (by decide))).symm
  have e4 : col 9 ≠ col 12 :=
    proper (9, 12) (List.getElem_mem (n := 43) (by decide))
  have e5 : col 12 ≠ col 30 :=
    proper (12, 30) (List.getElem_mem (n := 48) (by decide))
  have e6 : col 30 ≠ col 0 :=
    (proper (0, 30) (List.getElem_mem (n := 3) (by decide))).symm
  have e7 : col 6 ≠ col 22 :=
    proper (6, 22) (List.getElem_mem (n := 35) (by decide))
  have e8 : col 22 ≠ col 13 :=
    (proper (13, 22) (List.getElem_mem (n := 51) (by decide))).symm
  have e9 : col 13 ≠ col 0 :=
    (proper (0, 13) (List.getElem_mem (n := 2) (by decide))).symm
  have e10 : col 13 ≠ col 47 :=
    proper (13, 47) (List.getElem_mem (n := 53) (by decide))
  have e11 : col 47 ≠ col 30 :=
    (proper (30, 47) (List.getElem_mem (n := 87) (by decide))).symm
  have e12 : col 1 ≠ col 36 :=
    proper (1, 36) (List.getElem_mem (n := 6) (by decide))
  have e13 : col 2 ≠ col 46 :=
    proper (2, 46) (List.getElem_mem (n := 21) (by decide))
  have e14 : col 46 ≠ col 1 :=
    (proper (1, 46) (List.getElem_mem (n := 7) (by decide))).symm
  have e15 : col 1 ≠ col 8 :=
    proper (1, 8) (List.getElem_mem (n := 5) (by decide))
  have e16 : col 8 ≠ col 18 :=
    proper (8, 18) (List.getElem_mem (n := 39) (by decide))
  have e17 : col 18 ≠ col 46 :=
    proper (18, 46) (List.getElem_mem (n := 69) (by decide))
  have e18 : col 1 ≠ col 5 :=
    proper (1, 5) (List.getElem_mem (n := 4) (by decide))
  have e19 : col 5 ≠ col 43 :=
    proper (5, 43) (List.getElem_mem (n := 30) (by decide))
  have e20 : col 43 ≠ col 36 :=
    (proper (36, 43) (List.getElem_mem (n := 92) (by decide))).symm
  have e21 : col 5 ≠ col 44 :=
    proper (5, 44) (List.getElem_mem (n := 31) (by decide))
  have e22 : col 44 ≠ col 8 :=
    (proper (8, 44) (List.getElem_mem (n := 41) (by decide))).symm
  have e23 : col 2 ≠ col 37 :=
    proper (2, 37) (List.getElem_mem (n := 17) (by decide))
  have e24 : col 37 ≠ col 3 :=
    (proper (3, 37) (List.getElem_mem (n := 23) (by decide))).symm
  have e25 : col 3 ≠ col 38 :=
    proper (3, 38) (List.getElem_mem (n := 24) (by decide))
  have e26 : col 38 ≠ col 2 :=
    (proper (2, 38) (List.getElem_mem (n := 18) (by decide))).symm
  have e27 : col 2 ≠ col 26 :=
    proper (2, 26) (List.getElem_mem (n := 12) (by decide))
  have e28 : col 26 ≠ col 4 :=
    (proper (4, 26) (List.getElem_mem (n := 27) (by decide))).symm
  have e29 : col 4 ≠ col 40 :=
    proper (4, 40) (List.getElem_mem (n := 28) (by decide))
  have e30 : col 40 ≠ col 2 :=
    (proper (2, 40) (List.getElem_mem (n := 19) (by decide))).symm
  have e31 : col 2 ≠ col 11 :=
    proper (2, 11) (List.getElem_mem (n := 8) (by decide))
  have e32 : col 11 ≠ col 6 :=
    (proper (6, 11) (List.getElem_mem (n := 34) (by decide))).symm
  have e33 : col 22 ≠ col 2 :=
    (proper (2, 22) (List.getElem_mem (n := 9) (by decide))).symm
  have e34 : col 2 ≠ col 34 :=
    proper (2, 34) (List.getElem_mem (n := 16) (by decide))
  have e35 : col 34 ≠ col 12 :=
    (proper (12, 34) (List.getElem_mem (n := 49) (by decide))).symm
  have e36 : col 12 ≠ col 42 :=
    proper (12, 42) (List.getElem_mem (n := 50) (by decide))
  have e37 : col 42 ≠ col 2 :=
    (proper (2, 42) (List.getElem_mem (n := 20) (by decide))).symm
  have e38 : col 13 ≠ col 32 :=
    proper (13, 32) (List.getElem_mem (n := 52) (by decide))
  have e39 : col 32 ≠ col 2 :=
    (proper (2, 32) (List.getElem_mem (n := 15) (by decide))).symm
  have e40 : col 26 ≠ col 16 :=
    (proper (16, 26) (List.getElem_mem (n := 59) (by decide))).symm
  have e41 : col 16 ≠ col 38 :=
    proper (16, 38) (List.getElem_mem (n := 60) (by decide))
  have e42 : col 2 ≠ col 25 :=
    proper (2, 25) (List.getElem_mem (n := 11) (by decide))
  have e43 : col 25 ≠ col 18 :=
    (proper (18, 25) (List.getElem_mem (n := 67) (by decide))).symm
  have e44 : col 11 ≠ col 19 :=
    proper (11, 19) (List.getElem_mem (n := 47) (by decide))
  have e45 : col 19 ≠ col 37 :=
    proper (19, 37) (List.getElem_mem (n := 71) (by decide))
  have e46 : col 25 ≠ col 20 :=
    (proper (20, 25) (List.getElem_mem (n := 72) (by decide))).symm
  have e47 : col 20 ≠ col 34 :=
    proper (20, 34) (List.getElem_mem (n := 74) (by decide))
  have e48 : col 40 ≠ col 35 :=
    (proper (35, 40) (List.getElem_mem (n := 90) (by decide))).symm
  have e49 : col 35 ≠ col 42 :=
    proper (35, 42) (List.getElem_mem (n := 91) (by decide))
  have e50 : col 2 ≠ col 27 :=
    proper (2, 27) (List.getElem_mem (n := 13) (by decide))
  have e51 : col 27 ≠ col 39 :=
    proper (27, 39) (List.getElem_mem (n := 82) (by decide))
  have e52 : col 39 ≠ col 32 :=
    (proper (32, 39) (List.getElem_mem (n := 89) (by decide))).symm
  have e53 : col 27 ≠ col 43 :=
    proper (27, 43) (List.getElem_mem (n := 83) (by decide))
  have e54 : col 3 ≠ col 33 :=
    proper (3, 33) (List.getElem_mem (n := 22) (by decide))
  have e55 : col 33 ≠ col 8 :=
    (proper (8, 33) (List.getElem_mem (n := 40) (by decide))).symm
  have e56 : col 44 ≠ col 3 :=
    (proper (3, 44) (List.getElem_mem (n := 25) (by decide))).symm
  have e57 : col 16 ≠ col 44 :=
    proper (16, 44) (List.getElem_mem (n := 61) (by decide))
  have e58 : col 33 ≠ col 19 :=
    (proper (19, 33) (List.getElem_mem (n := 70) (by decide))).symm
  have e59 : col 16 ≠ col 45 :=
    proper (16, 45) (List.getElem_mem (n := 62) (by decide))
  have e60 : col 45 ≠ col 4 :=
    (proper (4, 45) (List.getElem_mem (n := 29) (by decide))).symm
  have e61 : col 4 ≠ col 21 :=
    proper (4, 21) (List.getElem_mem (n := 26) (by decide))
  have e62 : col 21 ≠ col 17 :=
    (proper (17, 21) (List.getElem_mem (n := 63) (by decide))).symm
  have e63 : col 17 ≠ col 45 :=
    proper (17, 45) (List.getElem_mem (n := 66) (by decide))
  have e64 : col 21 ≠ col 35 :=
    proper (21, 35) (List.getElem_mem (n := 75) (by decide))
  have e65 : col 45 ≠ col 5 :=
    (proper (5, 45) (List.getElem_mem (n := 32) (by decide))).symm
  have e66 : col 43 ≠ col 17 :=
    (proper (17, 43) (List.getElem_mem (n := 65) (by decide))).symm
  have e67 : col 10 ≠ col 19 :=
    proper (10, 19) (List.getElem_mem (n := 45) (by decide))
  have e68 : col 18 ≠ col 31 :=
    proper (18, 31) (List.getElem_mem (n := 68) (by decide))
  have e69 : col 31 ≠ col 33 :=
    proper (31, 33) (List.getElem_mem (n := 88) (by decide))
  have e70 : col 10 ≠ col 31 :=
    proper (10, 31) (List.getElem_mem (n := 46) (by decide))
  have e71 : col 31 ≠ col 20 :=
    (proper (20, 31) (List.getElem_mem (n := 73) (by decide))).symm
  have e72 : col 20 ≠ col 9 :=
    (proper (9, 20) (List.getElem_mem (n := 44) (by decide))).symm
  have e73 : col 30 ≠ col 35 :=
    proper (30, 35) (List.getElem_mem (n := 86) (by decide))
  have e74 : col 39 ≠ col 47 :=
    proper (39, 47) (List.getElem_mem (n := 93) (by decide))
  have e75 : col 17 ≠ col 39 :=
    proper (17, 39) (List.getElem_mem (n := 64) (by decide))
  have e76 : col 21 ≠ col 47 :=
    proper (21, 47) (List.getElem_mem (n := 76) (by decide))
  have e77 : col 14 ≠ col 41 :=
    proper (14, 41) (List.getElem_mem (n := 55) (by decide))
  have e78 : col 14 ≠ col 48 :=
    proper (14, 48) (List.getElem_mem (n := 56) (by decide))
  have e79 : col 41 ≠ col 48 :=
    proper (41, 48) (List.getElem_mem (n := 94) (by decide))
  have e80 : col 23 ≠ col 41 :=
    proper (23, 41) (List.getElem_mem (n := 78) (by decide))
  have e81 : col 23 ≠ col 48 :=
    proper (23, 48) (List.getElem_mem (n := 79) (by decide))
  have e82 : col 28 ≠ col 23 :=
    (proper (23, 28) (List.getElem_mem (n := 77) (by decide))).symm
  have e83 : col 28 ≠ col 41 :=
    proper (28, 41) (List.getElem_mem (n := 84) (by decide))
  have e84 : col 2 ≠ col 23 :=
    proper (2, 23) (List.getElem_mem (n := 10) (by decide))
  have e85 : col 2 ≠ col 28 :=
    proper (2, 28) (List.getElem_mem (n := 14) (by decide))
  have e86 : col 7 ≠ col 14 :=
    proper (7, 14) (List.getElem_mem (n := 36) (by decide))
  have e87 : col 7 ≠ col 41 :=
    proper (7, 41) (List.getElem_mem (n := 38) (by decide))
  have e88 : col 15 ≠ col 14 :=
    (proper (14, 15) (List.getElem_mem (n := 54) (by decide))).symm
  have e89 : col 15 ≠ col 48 :=
    proper (15, 48) (List.getElem_mem (n := 58) (by decide))
  have e90 : col 24 ≠ col 15 :=
    (proper (15, 24) (List.getElem_mem (n := 57) (by decide))).symm
  have e91 : col 24 ≠ col 28 :=
    proper (24, 28) (List.getElem_mem (n := 80) (by decide))
  have e92 : col 29 ≠ col 24 :=
    (proper (24, 29) (List.getElem_mem (n := 81) (by decide))).symm
  have e93 : col 29 ≠ col 7 :=
    (proper (7, 29) (List.getElem_mem (n := 37) (by decide))).symm
  have e94 : col 36 ≠ col 29 :=
    (proper (29, 36) (List.getElem_mem (n := 85) (by decide))).symm
  have same0 : col 2 = col 36 := by
    by_contra extra0
    have q0 := PEqualNP.Outside.L_lib_27591.square (col 0) (col 6) (col 10) (col 9)
      e0 e1 e2 e3
    rw [PEqualNP.Outside.L_lib_27591.flip (col 9) (col 10),
      PEqualNP.Outside.L_lib_27591.flip (col 0) (col 9)] at q0
    have q1 := PEqualNP.Outside.L_lib_27591.square (col 0) (col 9) (col 12) (col 30)
      (Ne.symm e3) e4 e5 e6
    rw [PEqualNP.Outside.L_lib_27591.flip (col 0) (col 30)] at q1
    have q2 := PEqualNP.Outside.L_lib_27591.square (col 0) (col 6) (col 22) (col 13)
      e0 e7 e8 e9
    rw [PEqualNP.Outside.L_lib_27591.flip (col 13) (col 22),
      PEqualNP.Outside.L_lib_27591.flip (col 0) (col 13)] at q2
    have q3 := PEqualNP.Outside.L_lib_27591.square (col 0) (col 13) (col 47) (col 30)
      (Ne.symm e9) e10 e11 e6
    rw [PEqualNP.Outside.L_lib_27591.flip (col 30) (col 47),
      PEqualNP.Outside.L_lib_27591.flip (col 0) (col 30)] at q3
    have q4 := PEqualNP.Outside.L_lib_27591.square (col 1) (col 36) (col 2) (col 46)
      e12 (Ne.symm extra0) e13 e14
    rw [PEqualNP.Outside.L_lib_27591.flip (col 2) (col 36),
      PEqualNP.Outside.L_lib_27591.flip (col 1) (col 46)] at q4
    have q5 := PEqualNP.Outside.L_lib_27591.square (col 1) (col 8) (col 18) (col 46)
      e15 e16 e17 e14
    rw [PEqualNP.Outside.L_lib_27591.flip (col 1) (col 46)] at q5
    have q6 := PEqualNP.Outside.L_lib_27591.square (col 1) (col 5) (col 43) (col 36)
      e18 e19 e20 (Ne.symm e12)
    rw [PEqualNP.Outside.L_lib_27591.flip (col 36) (col 43),
      PEqualNP.Outside.L_lib_27591.flip (col 1) (col 36)] at q6
    have q7 := PEqualNP.Outside.L_lib_27591.square (col 1) (col 5) (col 44) (col 8)
      e18 e21 e22 (Ne.symm e15)
    rw [PEqualNP.Outside.L_lib_27591.flip (col 8) (col 44),
      PEqualNP.Outside.L_lib_27591.flip (col 1) (col 8)] at q7
    have q8 := PEqualNP.Outside.L_lib_27591.square (col 2) (col 37) (col 3) (col 38)
      e23 e24 e25 e26
    rw [PEqualNP.Outside.L_lib_27591.flip (col 3) (col 37),
      PEqualNP.Outside.L_lib_27591.flip (col 2) (col 38)] at q8
    have q9 := PEqualNP.Outside.L_lib_27591.square (col 2) (col 26) (col 4) (col 40)
      e27 e28 e29 e30
    rw [PEqualNP.Outside.L_lib_27591.flip (col 4) (col 26),
      PEqualNP.Outside.L_lib_27591.flip (col 2) (col 40)] at q9
    have q10 := PEqualNP.Outside.L_lib_27591.square (col 2) (col 11) (col 6) (col 22)
      e31 e32 e7 e33
    rw [PEqualNP.Outside.L_lib_27591.flip (col 6) (col 11),
      PEqualNP.Outside.L_lib_27591.flip (col 2) (col 22)] at q10
    have q11 := PEqualNP.Outside.L_lib_27591.square (col 2) (col 34) (col 12) (col 42)
      e34 e35 e36 e37
    rw [PEqualNP.Outside.L_lib_27591.flip (col 12) (col 34),
      PEqualNP.Outside.L_lib_27591.flip (col 2) (col 42)] at q11
    have q12 := PEqualNP.Outside.L_lib_27591.square (col 2) (col 22) (col 13) (col 32)
      (Ne.symm e33) e8 e38 e39
    rw [PEqualNP.Outside.L_lib_27591.flip (col 13) (col 22),
      PEqualNP.Outside.L_lib_27591.flip (col 2) (col 32)] at q12
    have q13 := PEqualNP.Outside.L_lib_27591.square (col 2) (col 26) (col 16) (col 38)
      e27 e40 e41 e26
    rw [PEqualNP.Outside.L_lib_27591.flip (col 16) (col 26),
      PEqualNP.Outside.L_lib_27591.flip (col 2) (col 38)] at q13
    have q14 := PEqualNP.Outside.L_lib_27591.square (col 2) (col 25) (col 18) (col 46)
      e42 e43 e17 (Ne.symm e13)
    rw [PEqualNP.Outside.L_lib_27591.flip (col 18) (col 25),
      PEqualNP.Outside.L_lib_27591.flip (col 2) (col 46)] at q14
    have q15 := PEqualNP.Outside.L_lib_27591.square (col 2) (col 11) (col 19) (col 37)
      e31 e44 e45 (Ne.symm e23)
    rw [PEqualNP.Outside.L_lib_27591.flip (col 2) (col 37)] at q15
    have q16 := PEqualNP.Outside.L_lib_27591.square (col 2) (col 25) (col 20) (col 34)
      e42 e46 e47 (Ne.symm e34)
    rw [PEqualNP.Outside.L_lib_27591.flip (col 20) (col 25),
      PEqualNP.Outside.L_lib_27591.flip (col 2) (col 34)] at q16
    have q17 := PEqualNP.Outside.L_lib_27591.square (col 2) (col 40) (col 35) (col 42)
      (Ne.symm e30) e48 e49 e37
    rw [PEqualNP.Outside.L_lib_27591.flip (col 35) (col 40),
      PEqualNP.Outside.L_lib_27591.flip (col 2) (col 42)] at q17
    have q18 := PEqualNP.Outside.L_lib_27591.square (col 2) (col 27) (col 39) (col 32)
      e50 e51 e52 e39
    rw [PEqualNP.Outside.L_lib_27591.flip (col 32) (col 39),
      PEqualNP.Outside.L_lib_27591.flip (col 2) (col 32)] at q18
    have q19 := PEqualNP.Outside.L_lib_27591.square (col 2) (col 27) (col 43) (col 36)
      e50 e53 e20 (Ne.symm extra0)
    rw [PEqualNP.Outside.L_lib_27591.flip (col 36) (col 43),
      PEqualNP.Outside.L_lib_27591.flip (col 2) (col 36)] at q19
    have q20 := PEqualNP.Outside.L_lib_27591.square (col 3) (col 33) (col 8) (col 44)
      e54 e55 (Ne.symm e22) e56
    rw [PEqualNP.Outside.L_lib_27591.flip (col 8) (col 33),
      PEqualNP.Outside.L_lib_27591.flip (col 3) (col 44)] at q20
    have q21 := PEqualNP.Outside.L_lib_27591.square (col 3) (col 38) (col 16) (col 44)
      e25 (Ne.symm e41) e57 e56
    rw [PEqualNP.Outside.L_lib_27591.flip (col 16) (col 38),
      PEqualNP.Outside.L_lib_27591.flip (col 3) (col 44)] at q21
    have q22 := PEqualNP.Outside.L_lib_27591.square (col 3) (col 33) (col 19) (col 37)
      e54 e58 e45 e24
    rw [PEqualNP.Outside.L_lib_27591.flip (col 19) (col 33),
      PEqualNP.Outside.L_lib_27591.flip (col 3) (col 37)] at q22
    have q23 := PEqualNP.Outside.L_lib_27591.square (col 4) (col 26) (col 16) (col 45)
      (Ne.symm e28) e40 e59 e60
    rw [PEqualNP.Outside.L_lib_27591.flip (col 16) (col 26),
      PEqualNP.Outside.L_lib_27591.flip (col 4) (col 45)] at q23
    have q24 := PEqualNP.Outside.L_lib_27591.square (col 4) (col 21) (col 17) (col 45)
      e61 e62 e63 e60
    rw [PEqualNP.Outside.L_lib_27591.flip (col 17) (col 21),
      PEqualNP.Outside.L_lib_27591.flip (col 4) (col 45)] at q24
    have q25 := PEqualNP.Outside.L_lib_27591.square (col 4) (col 21) (col 35) (col 40)
      e61 e64 (Ne.symm e48) (Ne.symm e29)
    rw [PEqualNP.Outside.L_lib_27591.flip (col 4) (col 40)] at q25
    have q26 := PEqualNP.Outside.L_lib_27591.square (col 5) (col 44) (col 16) (col 45)
      e21 (Ne.symm e57) e59 e65
    rw [PEqualNP.Outside.L_lib_27591.flip (col 16) (col 44),
      PEqualNP.Outside.L_lib_27591.flip (col 5) (col 45)] at q26
    have q27 := PEqualNP.Outside.L_lib_27591.square (col 5) (col 43) (col 17) (col 45)
      e19 e66 e63 e65
    rw [PEqualNP.Outside.L_lib_27591.flip (col 17) (col 43),
      PEqualNP.Outside.L_lib_27591.flip (col 5) (col 45)] at q27
    have q28 := PEqualNP.Outside.L_lib_27591.square (col 6) (col 10) (col 19) (col 11)
      e1 e67 (Ne.symm e44) e32
    rw [PEqualNP.Outside.L_lib_27591.flip (col 11) (col 19),
      PEqualNP.Outside.L_lib_27591.flip (col 6) (col 11)] at q28
    have q29 := PEqualNP.Outside.L_lib_27591.square (col 8) (col 18) (col 31) (col 33)
      e16 e68 e69 e55
    rw [PEqualNP.Outside.L_lib_27591.flip (col 8) (col 33)] at q29
    have q30 := PEqualNP.Outside.L_lib_27591.square (col 9) (col 10) (col 31) (col 20)
      (Ne.symm e2) e70 e71 e72
    rw [PEqualNP.Outside.L_lib_27591.flip (col 20) (col 31),
      PEqualNP.Outside.L_lib_27591.flip (col 9) (col 20)] at q30
    have q31 := PEqualNP.Outside.L_lib_27591.square (col 9) (col 12) (col 34) (col 20)
      e4 (Ne.symm e35) (Ne.symm e47) e72
    rw [PEqualNP.Outside.L_lib_27591.flip (col 20) (col 34),
      PEqualNP.Outside.L_lib_27591.flip (col 9) (col 20)] at q31
    have q32 := PEqualNP.Outside.L_lib_27591.square (col 10) (col 19) (col 33) (col 31)
      e67 (Ne.symm e58) (Ne.symm e69) (Ne.symm e70)
    rw [PEqualNP.Outside.L_lib_27591.flip (col 31) (col 33),
      PEqualNP.Outside.L_lib_27591.flip (col 10) (col 31)] at q32
    have q33 := PEqualNP.Outside.L_lib_27591.square (col 12) (col 30) (col 35) (col 42)
      e5 e73 e49 (Ne.symm e36)
    rw [PEqualNP.Outside.L_lib_27591.flip (col 12) (col 42)] at q33
    have q34 := PEqualNP.Outside.L_lib_27591.square (col 13) (col 32) (col 39) (col 47)
      e38 (Ne.symm e52) e74 (Ne.symm e10)
    rw [PEqualNP.Outside.L_lib_27591.flip (col 13) (col 47)] at q34
    have q35 := PEqualNP.Outside.L_lib_27591.square (col 17) (col 39) (col 27) (col 43)
      e75 (Ne.symm e51) e53 e66
    rw [PEqualNP.Outside.L_lib_27591.flip (col 27) (col 39),
      PEqualNP.Outside.L_lib_27591.flip (col 17) (col 43)] at q35
    have q36 := PEqualNP.Outside.L_lib_27591.square (col 17) (col 21) (col 47) (col 39)
      (Ne.symm e62) e76 (Ne.symm e74) (Ne.symm e75)
    rw [PEqualNP.Outside.L_lib_27591.flip (col 39) (col 47),
      PEqualNP.Outside.L_lib_27591.flip (col 17) (col 39)] at q36
    have q37 := PEqualNP.Outside.L_lib_27591.square (col 18) (col 25) (col 20) (col 31)
      (Ne.symm e43) e46 (Ne.symm e71) (Ne.symm e68)
    rw [PEqualNP.Outside.L_lib_27591.flip (col 20) (col 25),
      PEqualNP.Outside.L_lib_27591.flip (col 18) (col 31)] at q37
    have q38 := PEqualNP.Outside.L_lib_27591.square (col 21) (col 35) (col 30) (col 47)
      e64 (Ne.symm e73) (Ne.symm e11) (Ne.symm e76)
    rw [PEqualNP.Outside.L_lib_27591.flip (col 30) (col 35),
      PEqualNP.Outside.L_lib_27591.flip (col 21) (col 47)] at q38
    let d0 := PEqualNP.Outside.L_lib_27591.step (col 8) (col 33)
    let d1 := PEqualNP.Outside.L_lib_27591.step (col 8) (col 44)
    let d2 := PEqualNP.Outside.L_lib_27591.step (col 12) (col 34)
    let d3 := PEqualNP.Outside.L_lib_27591.step (col 12) (col 42)
    let d4 := PEqualNP.Outside.L_lib_27591.step (col 16) (col 44)
    let d5 := PEqualNP.Outside.L_lib_27591.step (col 16) (col 45)
    let d6 := PEqualNP.Outside.L_lib_27591.step (col 17) (col 43)
    let d7 := PEqualNP.Outside.L_lib_27591.step (col 17) (col 45)
    let d8 := PEqualNP.Outside.L_lib_27591.step (col 20) (col 31)
    let d9 := PEqualNP.Outside.L_lib_27591.step (col 20) (col 34)
    let d10 := PEqualNP.Outside.L_lib_27591.step (col 27) (col 39)
    let d11 := PEqualNP.Outside.L_lib_27591.step (col 27) (col 43)
    let d12 := PEqualNP.Outside.L_lib_27591.step (col 30) (col 35)
    let d13 := PEqualNP.Outside.L_lib_27591.step (col 30) (col 47)
    let d14 := PEqualNP.Outside.L_lib_27591.step (col 31) (col 33)
    let d15 := PEqualNP.Outside.L_lib_27591.step (col 35) (col 42)
    let d16 := PEqualNP.Outside.L_lib_27591.step (col 39) (col 47)
    have total := 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero q0 q1) 
      (PEqualNP.Outside.L_lib_27591.addZero (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q2) (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q3))) 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q4) q5) 
      (PEqualNP.Outside.L_lib_27591.addZero (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q6) q7))) 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q8) (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q9)) 
      (PEqualNP.Outside.L_lib_27591.addZero q10 q11)) 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero q12 q13) 
      (PEqualNP.Outside.L_lib_27591.addZero (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q14) (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q15))))) 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero q16 (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q17)) 
      (PEqualNP.Outside.L_lib_27591.addZero (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q18) q19)) 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q20) q21) 
      (PEqualNP.Outside.L_lib_27591.addZero q22 (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q23)))) 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero q24 (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q25)) 
      (PEqualNP.Outside.L_lib_27591.addZero (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q26) q27)) 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q28) (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q29)) 
      (PEqualNP.Outside.L_lib_27591.addZero q30 (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q31)))))) 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero q32 (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q33)) 
      (PEqualNP.Outside.L_lib_27591.addZero (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q34) q35)) 
      (PEqualNP.Outside.L_lib_27591.addZero 
      (PEqualNP.Outside.L_lib_27591.addZero q36 (PEqualNP.Outside.L_lib_27591.scaleZero (-1) q37)) q38)))
    clear q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 q32 q33 q34 q35 q36 q37 q38
    have closed : d0 - d1 - d2 + d3 + d4 - d5 - d6 + d7 - d8 + d9 - d10 + d11 - d12 + d13 - d14 - d15
      - d16 = 0 := by omega
    clear total
    have odd0 := PEqualNP.Outside.L_lib_27591.oddStep (col 8) (col 33) (Ne.symm e55)
    have odd1 := PEqualNP.Outside.L_lib_27591.oddStep (col 8) (col 44) (Ne.symm e22)
    have odd2 := PEqualNP.Outside.L_lib_27591.oddStep (col 12) (col 34) (Ne.symm e35)
    have odd3 := PEqualNP.Outside.L_lib_27591.oddStep (col 12) (col 42) e36
    have odd4 := PEqualNP.Outside.L_lib_27591.oddStep (col 16) (col 44) e57
    have odd5 := PEqualNP.Outside.L_lib_27591.oddStep (col 16) (col 45) e59
    have odd6 := PEqualNP.Outside.L_lib_27591.oddStep (col 17) (col 43) (Ne.symm e66)
    have odd7 := PEqualNP.Outside.L_lib_27591.oddStep (col 17) (col 45) e63
    have odd8 := PEqualNP.Outside.L_lib_27591.oddStep (col 20) (col 31) (Ne.symm e71)
    have odd9 := PEqualNP.Outside.L_lib_27591.oddStep (col 20) (col 34) e47
    have odd10 := PEqualNP.Outside.L_lib_27591.oddStep (col 27) (col 39) e51
    have odd11 := PEqualNP.Outside.L_lib_27591.oddStep (col 27) (col 43) e53
    have odd12 := PEqualNP.Outside.L_lib_27591.oddStep (col 30) (col 35) e73
    have odd13 := PEqualNP.Outside.L_lib_27591.oddStep (col 30) (col 47) (Ne.symm e11)
    have odd14 := PEqualNP.Outside.L_lib_27591.oddStep (col 31) (col 33) e69
    have odd15 := PEqualNP.Outside.L_lib_27591.oddStep (col 35) (col 42) e49
    have odd16 := PEqualNP.Outside.L_lib_27591.oddStep (col 39) (col 47) e74
    omega
  have same1 : col 2 = col 29 := by
    by_contra extra0
    have h48 : col 48 = col 48 := rfl
    have h14 : col 14 = col 14 := rfl
    have h41 : col 41 = col 41 := rfl
    have p (v : ℕ) := PEqualNP.Outside.L_lib_27591.palette (col 14) (col 41) (col 48)
      (col v) e77 e78 e79
    let b := @PEqualNP.Outside.L_lib_27591.block
    let f0 := @PEqualNP.Outside.L_lib_27591.force0
    let f2 := @PEqualNP.Outside.L_lib_27591.force2
    let f1 := @PEqualNP.Outside.L_lib_27591.force1
    let c := @PEqualNP.Outside.L_lib_27591.conflict
    have h23 := f0 (p 23) (b e80 h41) (b e81 h48)
    have h28 := f2 (p 28) (b e82 h23) (b e83 h41)
    have h2 := f1 (p 2) (b e84 h23) (b e85 h28)
    have h7 := f2 (p 7) (b e86 h14) (b e87 h41)
    have h15 := f1 (p 15) (b e88 h14) (b e89 h48)
    have h24 := f0 (p 24) (b e90 h15) (b e91 h28)
    exact c (p 29) (b e92 h24) (b (Ne.symm extra0) h2) (b e93 h7)
  exact e94 (same0.symm.trans same1)
