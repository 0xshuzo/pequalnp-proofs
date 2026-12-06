import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27664

def delta (a b : Fin 3) : ℤ :=
  if a = b then 0 else if (a.val + 1) % 3 = b.val then 1 else -1

theorem skew : ∀ a b : Fin 3, delta b a = -delta a b := by decide +kernel

theorem square : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → c ≠ d → d ≠ a →
    delta a b + delta b c + delta c d + delta d a = 0 := by decide +kernel

theorem step_odd (a b : Fin 3) (h : a ≠ b) : ∃ k : ℤ, delta a b = 2*k+1 := by
  fin_cases a <;> fin_cases b <;> first
    | exact False.elim (h rfl)
    | exact ⟨0, by decide⟩
    | exact ⟨-1, by decide⟩

end PEqualNP.Outside.L_lib_27664

open PEqualNP.Outside.L_lib_27664 in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_lib_27664 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 44), (0, 53), (0, 55), (1, 9), (1, 10), (1, 42), (1, 47), (2, 32), (2, 40), (2, 43), (2, 46), (3, 12), (3, 21), (3, 29), (4, 10), (4, 18), (4, 38), (4, 42), (5, 10), (5, 47), (5, 48), (5, 51), (6, 8), (6, 14), (6, 31), (6, 39), (7, 13), (7, 14), (7, 39), (7, 55), (8, 20), (8, 24), (9, 15), (9, 16), (9, 26), (10, 30), (11, 27), (11, 37), (11, 51), (11, 53), (12, 19), (12, 33), (12, 44), (13, 24), (13, 49), (14, 28), (14, 54), (15, 22), (15, 42), (15, 46), (16, 22), (16, 28), (16, 54), (17, 25), (17, 40), (17, 41), (17, 43), (18, 24), (18, 34), (19, 21), (19, 41), (19, 43), (20, 31), (20, 45), (20, 52), (21, 48), (21, 50), (22, 33), (22, 44), (23, 25), (23, 41), (23, 45), (23, 52), (24, 25), (24, 27), (24, 32), (24, 37), (24, 38), (24, 39), (24, 40), (24, 52), (26, 35), (26, 47), (26, 54), (27, 30), (28, 44), (28, 55), (29, 48), (29, 51), (29, 53), (30, 38), (30, 51), (31, 35), (31, 54), (32, 34), (33, 43), (33, 46), (34, 42), (34, 46), (35, 36), (35, 45), (36, 47), (36, 48), (36, 50), (37, 49), (41, 50), (45, 50), (49, 53), (49, 55)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst E
  rintro ⟨col, hcol⟩
  have e0 : col 0 ≠ col 3 := hcol (0, 3) (by decide)
  have e1 : col 0 ≠ col 44 := hcol (0, 44) (by decide)
  have e2 : col 0 ≠ col 53 := hcol (0, 53) (by decide)
  have e3 : col 0 ≠ col 55 := hcol (0, 55) (by decide)
  have e4 : col 1 ≠ col 9 := hcol (1, 9) (by decide)
  have e5 : col 1 ≠ col 10 := hcol (1, 10) (by decide)
  have e6 : col 1 ≠ col 42 := hcol (1, 42) (by decide)
  have e7 : col 1 ≠ col 47 := hcol (1, 47) (by decide)
  have e8 : col 2 ≠ col 32 := hcol (2, 32) (by decide)
  have e9 : col 2 ≠ col 40 := hcol (2, 40) (by decide)
  have e10 : col 2 ≠ col 43 := hcol (2, 43) (by decide)
  have e11 : col 2 ≠ col 46 := hcol (2, 46) (by decide)
  have e12 : col 3 ≠ col 12 := hcol (3, 12) (by decide)
  have e13 : col 3 ≠ col 21 := hcol (3, 21) (by decide)
  have e14 : col 3 ≠ col 29 := hcol (3, 29) (by decide)
  have e15 : col 4 ≠ col 10 := hcol (4, 10) (by decide)
  have e16 : col 4 ≠ col 18 := hcol (4, 18) (by decide)
  have e17 : col 4 ≠ col 38 := hcol (4, 38) (by decide)
  have e18 : col 4 ≠ col 42 := hcol (4, 42) (by decide)
  have e19 : col 5 ≠ col 10 := hcol (5, 10) (by decide)
  have e20 : col 5 ≠ col 47 := hcol (5, 47) (by decide)
  have e21 : col 5 ≠ col 48 := hcol (5, 48) (by decide)
  have e22 : col 5 ≠ col 51 := hcol (5, 51) (by decide)
  have e23 : col 6 ≠ col 8 := hcol (6, 8) (by decide)
  have e24 : col 6 ≠ col 14 := hcol (6, 14) (by decide)
  have e25 : col 6 ≠ col 31 := hcol (6, 31) (by decide)
  have e26 : col 6 ≠ col 39 := hcol (6, 39) (by decide)
  have e27 : col 7 ≠ col 13 := hcol (7, 13) (by decide)
  have e28 : col 7 ≠ col 14 := hcol (7, 14) (by decide)
  have e29 : col 7 ≠ col 39 := hcol (7, 39) (by decide)
  have e30 : col 7 ≠ col 55 := hcol (7, 55) (by decide)
  have e31 : col 8 ≠ col 20 := hcol (8, 20) (by decide)
  have e32 : col 8 ≠ col 24 := hcol (8, 24) (by decide)
  have e33 : col 9 ≠ col 15 := hcol (9, 15) (by decide)
  have e34 : col 9 ≠ col 16 := hcol (9, 16) (by decide)
  have e35 : col 9 ≠ col 26 := hcol (9, 26) (by decide)
  have e36 : col 10 ≠ col 30 := hcol (10, 30) (by decide)
  have e37 : col 11 ≠ col 27 := hcol (11, 27) (by decide)
  have e38 : col 11 ≠ col 37 := hcol (11, 37) (by decide)
  have e39 : col 11 ≠ col 51 := hcol (11, 51) (by decide)
  have e40 : col 11 ≠ col 53 := hcol (11, 53) (by decide)
  have e41 : col 12 ≠ col 19 := hcol (12, 19) (by decide)
  have e42 : col 12 ≠ col 33 := hcol (12, 33) (by decide)
  have e43 : col 12 ≠ col 44 := hcol (12, 44) (by decide)
  have e44 : col 13 ≠ col 24 := hcol (13, 24) (by decide)
  have e45 : col 13 ≠ col 49 := hcol (13, 49) (by decide)
  have e46 : col 14 ≠ col 28 := hcol (14, 28) (by decide)
  have e47 : col 14 ≠ col 54 := hcol (14, 54) (by decide)
  have e48 : col 15 ≠ col 22 := hcol (15, 22) (by decide)
  have e49 : col 15 ≠ col 42 := hcol (15, 42) (by decide)
  have e50 : col 15 ≠ col 46 := hcol (15, 46) (by decide)
  have e51 : col 16 ≠ col 22 := hcol (16, 22) (by decide)
  have e52 : col 16 ≠ col 28 := hcol (16, 28) (by decide)
  have e53 : col 16 ≠ col 54 := hcol (16, 54) (by decide)
  have e54 : col 17 ≠ col 25 := hcol (17, 25) (by decide)
  have e55 : col 17 ≠ col 40 := hcol (17, 40) (by decide)
  have e56 : col 17 ≠ col 41 := hcol (17, 41) (by decide)
  have e57 : col 17 ≠ col 43 := hcol (17, 43) (by decide)
  have e58 : col 18 ≠ col 24 := hcol (18, 24) (by decide)
  have e59 : col 18 ≠ col 34 := hcol (18, 34) (by decide)
  have e60 : col 19 ≠ col 21 := hcol (19, 21) (by decide)
  have e61 : col 19 ≠ col 41 := hcol (19, 41) (by decide)
  have e62 : col 19 ≠ col 43 := hcol (19, 43) (by decide)
  have e63 : col 20 ≠ col 31 := hcol (20, 31) (by decide)
  have e64 : col 20 ≠ col 45 := hcol (20, 45) (by decide)
  have e65 : col 20 ≠ col 52 := hcol (20, 52) (by decide)
  have e66 : col 21 ≠ col 48 := hcol (21, 48) (by decide)
  have e67 : col 21 ≠ col 50 := hcol (21, 50) (by decide)
  have e68 : col 22 ≠ col 33 := hcol (22, 33) (by decide)
  have e69 : col 22 ≠ col 44 := hcol (22, 44) (by decide)
  have e70 : col 23 ≠ col 25 := hcol (23, 25) (by decide)
  have e71 : col 23 ≠ col 41 := hcol (23, 41) (by decide)
  have e72 : col 23 ≠ col 45 := hcol (23, 45) (by decide)
  have e73 : col 23 ≠ col 52 := hcol (23, 52) (by decide)
  have e74 : col 24 ≠ col 25 := hcol (24, 25) (by decide)
  have e75 : col 24 ≠ col 27 := hcol (24, 27) (by decide)
  have e76 : col 24 ≠ col 32 := hcol (24, 32) (by decide)
  have e77 : col 24 ≠ col 37 := hcol (24, 37) (by decide)
  have e78 : col 24 ≠ col 38 := hcol (24, 38) (by decide)
  have e79 : col 24 ≠ col 39 := hcol (24, 39) (by decide)
  have e80 : col 24 ≠ col 40 := hcol (24, 40) (by decide)
  have e81 : col 24 ≠ col 52 := hcol (24, 52) (by decide)
  have e82 : col 26 ≠ col 35 := hcol (26, 35) (by decide)
  have e83 : col 26 ≠ col 47 := hcol (26, 47) (by decide)
  have e84 : col 26 ≠ col 54 := hcol (26, 54) (by decide)
  have e85 : col 27 ≠ col 30 := hcol (27, 30) (by decide)
  have e86 : col 28 ≠ col 44 := hcol (28, 44) (by decide)
  have e87 : col 28 ≠ col 55 := hcol (28, 55) (by decide)
  have e88 : col 29 ≠ col 48 := hcol (29, 48) (by decide)
  have e89 : col 29 ≠ col 51 := hcol (29, 51) (by decide)
  have e90 : col 29 ≠ col 53 := hcol (29, 53) (by decide)
  have e91 : col 30 ≠ col 38 := hcol (30, 38) (by decide)
  have e92 : col 30 ≠ col 51 := hcol (30, 51) (by decide)
  have e93 : col 31 ≠ col 35 := hcol (31, 35) (by decide)
  have e94 : col 31 ≠ col 54 := hcol (31, 54) (by decide)
  have e95 : col 32 ≠ col 34 := hcol (32, 34) (by decide)
  have e96 : col 33 ≠ col 43 := hcol (33, 43) (by decide)
  have e97 : col 33 ≠ col 46 := hcol (33, 46) (by decide)
  have e98 : col 34 ≠ col 42 := hcol (34, 42) (by decide)
  have e99 : col 34 ≠ col 46 := hcol (34, 46) (by decide)
  have e100 : col 35 ≠ col 36 := hcol (35, 36) (by decide)
  have e101 : col 35 ≠ col 45 := hcol (35, 45) (by decide)
  have e102 : col 36 ≠ col 47 := hcol (36, 47) (by decide)
  have e103 : col 36 ≠ col 48 := hcol (36, 48) (by decide)
  have e104 : col 36 ≠ col 50 := hcol (36, 50) (by decide)
  have e105 : col 37 ≠ col 49 := hcol (37, 49) (by decide)
  have e106 : col 41 ≠ col 50 := hcol (41, 50) (by decide)
  have e107 : col 45 ≠ col 50 := hcol (45, 50) (by decide)
  have e108 : col 49 ≠ col 53 := hcol (49, 53) (by decide)
  have e109 : col 49 ≠ col 55 := hcol (49, 55) (by decide)
  have q0 := square (col 3) (col 12) (col 44) (col 0) e12 e43 (Ne.symm e1) e0
  have q1 := square (col 12) (col 44) (col 22) (col 33) e43 (Ne.symm e69) e68 (Ne.symm e42)
  have q2 := square (col 44) (col 22) (col 16) (col 28) (Ne.symm e69) (Ne.symm e51) e52 e86
  have q3 := square (col 22) (col 16) (col 9) (col 15) (Ne.symm e51) (Ne.symm e34) e33 e48
  have q4 := square (col 16) (col 9) (col 26) (col 54) (Ne.symm e34) e35 e84 (Ne.symm e53)
  have q5 := square (col 9) (col 26) (col 47) (col 1) e35 e83 (Ne.symm e7) e4
  have q6 := square (col 26) (col 47) (col 36) (col 35) e83 (Ne.symm e102) (Ne.symm e100) (Ne.symm e82)
  have q7 := square (col 47) (col 36) (col 48) (col 5) (Ne.symm e102) e103 (Ne.symm e21) e20
  have q8 := square (col 36) (col 48) (col 21) (col 50) e103 (Ne.symm e66) e67 (Ne.symm e104)
  have q9 := square (col 48) (col 21) (col 3) (col 29) (Ne.symm e66) (Ne.symm e13) e14 e88
  have q10 := square (col 21) (col 3) (col 12) (col 19) (Ne.symm e13) e12 e41 e60
  have q11 := square (col 3) (col 0) (col 53) (col 29) (Ne.symm e0) e2 (Ne.symm e90) (Ne.symm e14)
  have q12 := square (col 12) (col 33) (col 43) (col 19) e42 e96 (Ne.symm e62) (Ne.symm e41)
  have q13 := square (col 44) (col 28) (col 55) (col 0) (Ne.symm e86) e87 (Ne.symm e3) e1
  have q14 := square (col 22) (col 15) (col 46) (col 33) (Ne.symm e48) e50 (Ne.symm e97) (Ne.symm e68)
  have q15 := square (col 16) (col 54) (col 14) (col 28) e53 (Ne.symm e47) e46 (Ne.symm e52)
  have q16 := square (col 9) (col 1) (col 42) (col 15) (Ne.symm e4) e6 (Ne.symm e49) (Ne.symm e33)
  have q17 := square (col 26) (col 35) (col 31) (col 54) e82 (Ne.symm e93) e94 (Ne.symm e84)
  have q18 := square (col 47) (col 5) (col 10) (col 1) (Ne.symm e20) e19 (Ne.symm e5) e7
  have q19 := square (col 36) (col 50) (col 45) (col 35) e104 (Ne.symm e107) (Ne.symm e101) e100
  have q20 := square (col 48) (col 29) (col 51) (col 5) (Ne.symm e88) e89 (Ne.symm e22) e21
  have q21 := square (col 21) (col 19) (col 41) (col 50) (Ne.symm e60) e61 e106 (Ne.symm e67)
  have q22 := square (col 19) (col 43) (col 17) (col 41) e62 (Ne.symm e57) e56 (Ne.symm e61)
  have q23 := square (col 0) (col 55) (col 49) (col 53) e3 (Ne.symm e109) e108 (Ne.symm e2)
  have q24 := square (col 33) (col 46) (col 2) (col 43) e97 (Ne.symm e11) e10 (Ne.symm e96)
  have q25 := square (col 28) (col 14) (col 7) (col 55) (Ne.symm e46) (Ne.symm e28) e30 (Ne.symm e87)
  have q26 := square (col 15) (col 42) (col 34) (col 46) e49 (Ne.symm e98) e99 (Ne.symm e50)
  have q27 := square (col 54) (col 31) (col 6) (col 14) (Ne.symm e94) (Ne.symm e25) e24 e47
  have q28 := square (col 1) (col 10) (col 4) (col 42) e5 (Ne.symm e15) e18 (Ne.symm e6)
  have q29 := square (col 35) (col 45) (col 20) (col 31) e101 (Ne.symm e64) e63 e93
  have q30 := square (col 5) (col 51) (col 30) (col 10) e22 (Ne.symm e92) (Ne.symm e36) (Ne.symm e19)
  have q31 := square (col 50) (col 41) (col 23) (col 45) (Ne.symm e106) (Ne.symm e71) e72 e107
  have q32 := square (col 29) (col 53) (col 11) (col 51) e90 (Ne.symm e40) e39 (Ne.symm e89)
  have q33 := square (col 53) (col 49) (col 37) (col 11) (Ne.symm e108) (Ne.symm e105) (Ne.symm e38) e40
  have q34 := square (col 43) (col 2) (col 40) (col 17) (Ne.symm e10) e9 (Ne.symm e55) e57
  have q35 := square (col 55) (col 7) (col 13) (col 49) (Ne.symm e30) e27 e45 e109
  have q36 := square (col 46) (col 34) (col 32) (col 2) (Ne.symm e99) (Ne.symm e95) (Ne.symm e8) e11
  have q37 := square (col 14) (col 6) (col 39) (col 7) (Ne.symm e24) e26 (Ne.symm e29) e28
  have q38 := square (col 42) (col 4) (col 18) (col 34) (Ne.symm e18) e16 e59 e98
  have q39 := square (col 31) (col 20) (col 8) (col 6) (Ne.symm e63) (Ne.symm e31) (Ne.symm e23) e25
  have q40 := square (col 10) (col 30) (col 38) (col 4) e36 e91 (Ne.symm e17) e15
  have q41 := square (col 45) (col 23) (col 52) (col 20) (Ne.symm e72) e73 (Ne.symm e65) e64
  have q42 := square (col 51) (col 11) (col 27) (col 30) (Ne.symm e39) e37 e85 e92
  have q43 := square (col 41) (col 17) (col 25) (col 23) (Ne.symm e56) e54 (Ne.symm e70) e71
  have q44 := square (col 17) (col 40) (col 24) (col 25) e55 (Ne.symm e80) e74 (Ne.symm e54)
  have q45 := square (col 49) (col 13) (col 24) (col 37) (Ne.symm e45) e44 e77 e105
  have q46 := square (col 2) (col 32) (col 24) (col 40) e8 (Ne.symm e76) e80 (Ne.symm e9)
  have q47 := square (col 7) (col 39) (col 24) (col 13) e29 (Ne.symm e79) (Ne.symm e44) (Ne.symm e27)
  have q48 := square (col 34) (col 18) (col 24) (col 32) (Ne.symm e59) e58 e76 e95
  have q49 := square (col 6) (col 8) (col 24) (col 39) e23 e32 e79 (Ne.symm e26)
  have q50 := square (col 4) (col 38) (col 24) (col 18) e17 (Ne.symm e78) (Ne.symm e58) (Ne.symm e16)
  have q51 := square (col 20) (col 52) (col 24) (col 8) e65 (Ne.symm e81) (Ne.symm e32) e31
  have q52 := square (col 30) (col 27) (col 24) (col 38) (Ne.symm e85) (Ne.symm e75) e78 (Ne.symm e91)
  have q53 := square (col 23) (col 25) (col 24) (col 52) e70 (Ne.symm e74) e81 (Ne.symm e73)
  have q54 := square (col 11) (col 37) (col 24) (col 27) e38 (Ne.symm e77) e75 (Ne.symm e37)
  have r0 := skew (col 0) (col 3)
  have r1 := skew (col 0) (col 44)
  have r2 := skew (col 0) (col 53)
  have r3 := skew (col 0) (col 55)
  have r4 := skew (col 1) (col 9)
  have r5 := skew (col 1) (col 10)
  have r6 := skew (col 1) (col 42)
  have r7 := skew (col 1) (col 47)
  have r8 := skew (col 2) (col 32)
  have r9 := skew (col 2) (col 40)
  have r10 := skew (col 2) (col 43)
  have r11 := skew (col 2) (col 46)
  have r12 := skew (col 3) (col 12)
  have r13 := skew (col 3) (col 21)
  have r14 := skew (col 3) (col 29)
  have r15 := skew (col 4) (col 10)
  have r16 := skew (col 4) (col 18)
  have r17 := skew (col 4) (col 38)
  have r18 := skew (col 4) (col 42)
  have r19 := skew (col 5) (col 10)
  have r20 := skew (col 5) (col 47)
  have r21 := skew (col 5) (col 48)
  have r22 := skew (col 5) (col 51)
  have r23 := skew (col 6) (col 8)
  have r24 := skew (col 6) (col 14)
  have r25 := skew (col 6) (col 31)
  have r26 := skew (col 6) (col 39)
  have r27 := skew (col 7) (col 13)
  have r28 := skew (col 7) (col 14)
  have r29 := skew (col 7) (col 39)
  have r30 := skew (col 7) (col 55)
  have r31 := skew (col 8) (col 20)
  have r32 := skew (col 8) (col 24)
  have r33 := skew (col 9) (col 15)
  have r34 := skew (col 9) (col 16)
  have r35 := skew (col 9) (col 26)
  have r36 := skew (col 10) (col 30)
  have r37 := skew (col 11) (col 27)
  have r38 := skew (col 11) (col 37)
  have r39 := skew (col 11) (col 51)
  have r40 := skew (col 11) (col 53)
  have r41 := skew (col 12) (col 19)
  have r42 := skew (col 12) (col 33)
  have r43 := skew (col 12) (col 44)
  have r44 := skew (col 13) (col 24)
  have r45 := skew (col 13) (col 49)
  have r46 := skew (col 14) (col 28)
  have r47 := skew (col 14) (col 54)
  have r48 := skew (col 15) (col 22)
  have r49 := skew (col 15) (col 42)
  have r50 := skew (col 15) (col 46)
  have r51 := skew (col 16) (col 22)
  have r52 := skew (col 16) (col 28)
  have r53 := skew (col 16) (col 54)
  have r54 := skew (col 17) (col 25)
  have r55 := skew (col 17) (col 40)
  have r56 := skew (col 17) (col 41)
  have r57 := skew (col 17) (col 43)
  have r58 := skew (col 18) (col 24)
  have r59 := skew (col 18) (col 34)
  have r60 := skew (col 19) (col 21)
  have r61 := skew (col 19) (col 41)
  have r62 := skew (col 19) (col 43)
  have r63 := skew (col 20) (col 31)
  have r64 := skew (col 20) (col 45)
  have r65 := skew (col 20) (col 52)
  have r66 := skew (col 21) (col 48)
  have r67 := skew (col 21) (col 50)
  have r68 := skew (col 22) (col 33)
  have r69 := skew (col 22) (col 44)
  have r70 := skew (col 23) (col 25)
  have r71 := skew (col 23) (col 41)
  have r72 := skew (col 23) (col 45)
  have r73 := skew (col 23) (col 52)
  have r74 := skew (col 24) (col 25)
  have r75 := skew (col 24) (col 27)
  have r76 := skew (col 24) (col 32)
  have r77 := skew (col 24) (col 37)
  have r78 := skew (col 24) (col 38)
  have r79 := skew (col 24) (col 39)
  have r80 := skew (col 24) (col 40)
  have r81 := skew (col 24) (col 52)
  have r82 := skew (col 26) (col 35)
  have r83 := skew (col 26) (col 47)
  have r84 := skew (col 26) (col 54)
  have r85 := skew (col 27) (col 30)
  have r86 := skew (col 28) (col 44)
  have r87 := skew (col 28) (col 55)
  have r88 := skew (col 29) (col 48)
  have r89 := skew (col 29) (col 51)
  have r90 := skew (col 29) (col 53)
  have r91 := skew (col 30) (col 38)
  have r92 := skew (col 30) (col 51)
  have r93 := skew (col 31) (col 35)
  have r94 := skew (col 31) (col 54)
  have r95 := skew (col 32) (col 34)
  have r96 := skew (col 33) (col 43)
  have r97 := skew (col 33) (col 46)
  have r98 := skew (col 34) (col 42)
  have r99 := skew (col 34) (col 46)
  have r100 := skew (col 35) (col 36)
  have r101 := skew (col 35) (col 45)
  have r102 := skew (col 36) (col 47)
  have r103 := skew (col 36) (col 48)
  have r104 := skew (col 36) (col 50)
  have r105 := skew (col 37) (col 49)
  have r106 := skew (col 41) (col 50)
  have r107 := skew (col 45) (col 50)
  have r108 := skew (col 49) (col 53)
  have r109 := skew (col 49) (col 55)
  simp only [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63, r64, r65, r66, r67, r68, r69, r70, r71, r72, r73, r74, r75, r76, r77, r78, r79, r80, r81, r82, r83, r84, r85, r86, r87, r88, r89, r90, r91, r92, r93, r94, r95, r96, r97, r98, r99, r100, r101, r102, r103, r104, r105, r106, r107, r108, r109] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 q29 q30 q31 q32 q33 q34 q35 q36 q37 q38 q39 q40 q41 q42 q43 q44 q45 q46 q47 q48 q49 q50 q51 q52 q53 q54
  have total : 2 * (delta (col 3) (col 12) + delta (col 12) (col 44) + delta (col 44) (col 22) + delta (col 22) (col 16) + delta (col 16) (col 9) + delta (col 9) (col 26) + delta (col 26) (col 47) + delta (col 47) (col 36) + delta (col 36) (col 48) + delta (col 48) (col 21) + delta (col 21) (col 3)) = 0 := by
    simp only [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63, r64, r65, r66, r67, r68, r69, r70, r71, r72, r73, r74, r75, r76, r77, r78, r79, r80, r81, r82, r83, r84, r85, r86, r87, r88, r89, r90, r91, r92, r93, r94, r95, r96, r97, r98, r99, r100, r101, r102, r103, r104, r105, r106, r107, r108, r109]
    linear_combination q0 + q1 + q2 + q3 + q4 + q5 + q6 + q7 + q8 + q9 + q10 + q11 + q12 + q13 + q14 + q15 + q16 + q17 + q18 + q19 + q20 + q21 + q22 + q23 + q24 + q25 + q26 + q27 + q28 + q29 + q30 + q31 + q32 + q33 + q34 + q35 + q36 + q37 + q38 + q39 + q40 + q41 + q42 + q43 + q44 + q45 + q46 + q47 + q48 + q49 + q50 + q51 + q52 + q53 + q54
  obtain ⟨k0, hk0⟩ := step_odd (col 3) (col 12) e12
  obtain ⟨k1, hk1⟩ := step_odd (col 12) (col 44) e43
  obtain ⟨k2, hk2⟩ := step_odd (col 44) (col 22) (Ne.symm e69)
  obtain ⟨k3, hk3⟩ := step_odd (col 22) (col 16) (Ne.symm e51)
  obtain ⟨k4, hk4⟩ := step_odd (col 16) (col 9) (Ne.symm e34)
  obtain ⟨k5, hk5⟩ := step_odd (col 9) (col 26) e35
  obtain ⟨k6, hk6⟩ := step_odd (col 26) (col 47) e83
  obtain ⟨k7, hk7⟩ := step_odd (col 47) (col 36) (Ne.symm e102)
  obtain ⟨k8, hk8⟩ := step_odd (col 36) (col 48) e103
  obtain ⟨k9, hk9⟩ := step_odd (col 48) (col 21) (Ne.symm e66)
  obtain ⟨k10, hk10⟩ := step_odd (col 21) (col 3) (Ne.symm e13)
  omega
