import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27445

def d (a b : Fin 3) : ℤ := if b = a + 1 then 1 else if a = b + 1 then -1 else 0

theorem d_anti : ∀ a b : Fin 3, d b a = - d a b := by decide

theorem d_pm : ∀ a b : Fin 3, a ≠ b → d a b = 1 ∨ d a b = -1 := by decide

theorem d_odd (a b : Fin 3) (h : a ≠ b) : ∃ t : ℤ, d a b = 2 * t + 1 := by
  rcases d_pm a b h with h1 | h1
  · exact ⟨0, by rw [h1]; norm_num⟩
  · exact ⟨-1, by rw [h1]; norm_num⟩

theorem quad : ∀ a b c e : Fin 3, a ≠ b → b ≠ c → c ≠ e → e ≠ a →
    d a b + d b c + d c e + d e a = 0 := by decide

end PEqualNP.Outside.L_lib_27445

theorem PEqualNP.Outside.L_lib_27445 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 3), (0, 8), (0, 21), (0, 36), (1, 9), (1, 23), (1, 28), (2, 11), (2, 12), (2, 14), (2, 28), (3, 4), (3, 11), (3, 25), (3, 33), (4, 8), (4, 17), (4, 19), (5, 6), (5, 18), (5, 30), (5, 31), (6, 9), (6, 23), (7, 9), (7, 10), (7, 24), (8, 22), (8, 32), (9, 13), (9, 15), (9, 26), (9, 31), (10, 16), (10, 30), (10, 31), (11, 19), (11, 35), (12, 13), (12, 15), (12, 19), (13, 34), (14, 22), (14, 27), (14, 35), (15, 28), (16, 20), (16, 24), (16, 32), (17, 24), (17, 32), (17, 34), (18, 21), (18, 23), (18, 36), (19, 34), (20, 25), (20, 29), (20, 30), (21, 25), (21, 30), (22, 29), (22, 33), (22, 36), (23, 27), (24, 26), (25, 35), (26, 34), (27, 28), (27, 36), (29, 32), (29, 35), (33, 35)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  rintro ⟨col, hc⟩
  subst hE
  have e0 : col 0 ≠ col 3 := hc (0, 3) (by simp)
  have e1 : col 0 ≠ col 8 := hc (0, 8) (by simp)
  have e2 : col 0 ≠ col 21 := hc (0, 21) (by simp)
  have e3 : col 0 ≠ col 36 := hc (0, 36) (by simp)
  have e4 : col 1 ≠ col 9 := hc (1, 9) (by simp)
  have e5 : col 1 ≠ col 23 := hc (1, 23) (by simp)
  have e6 : col 1 ≠ col 28 := hc (1, 28) (by simp)
  have e7 : col 2 ≠ col 11 := hc (2, 11) (by simp)
  have e8 : col 2 ≠ col 12 := hc (2, 12) (by simp)
  have e9 : col 2 ≠ col 14 := hc (2, 14) (by simp)
  have e10 : col 2 ≠ col 28 := hc (2, 28) (by simp)
  have e11 : col 3 ≠ col 4 := hc (3, 4) (by simp)
  have e12 : col 3 ≠ col 11 := hc (3, 11) (by simp)
  have e13 : col 3 ≠ col 25 := hc (3, 25) (by simp)
  have e15 : col 4 ≠ col 8 := hc (4, 8) (by simp)
  have e16 : col 4 ≠ col 17 := hc (4, 17) (by simp)
  have e17 : col 4 ≠ col 19 := hc (4, 19) (by simp)
  have e18 : col 5 ≠ col 6 := hc (5, 6) (by simp)
  have e19 : col 5 ≠ col 18 := hc (5, 18) (by simp)
  have e20 : col 5 ≠ col 30 := hc (5, 30) (by simp)
  have e21 : col 5 ≠ col 31 := hc (5, 31) (by simp)
  have e22 : col 6 ≠ col 9 := hc (6, 9) (by simp)
  have e23 : col 6 ≠ col 23 := hc (6, 23) (by simp)
  have e24 : col 7 ≠ col 9 := hc (7, 9) (by simp)
  have e25 : col 7 ≠ col 10 := hc (7, 10) (by simp)
  have e26 : col 7 ≠ col 24 := hc (7, 24) (by simp)
  have e27 : col 8 ≠ col 22 := hc (8, 22) (by simp)
  have e28 : col 8 ≠ col 32 := hc (8, 32) (by simp)
  have e29 : col 9 ≠ col 13 := hc (9, 13) (by simp)
  have e30 : col 9 ≠ col 15 := hc (9, 15) (by simp)
  have e31 : col 9 ≠ col 26 := hc (9, 26) (by simp)
  have e32 : col 9 ≠ col 31 := hc (9, 31) (by simp)
  have e33 : col 10 ≠ col 16 := hc (10, 16) (by simp)
  have e34 : col 10 ≠ col 30 := hc (10, 30) (by simp)
  have e35 : col 10 ≠ col 31 := hc (10, 31) (by simp)
  have e36 : col 11 ≠ col 19 := hc (11, 19) (by simp)
  have e37 : col 11 ≠ col 35 := hc (11, 35) (by simp)
  have e38 : col 12 ≠ col 13 := hc (12, 13) (by simp)
  have e39 : col 12 ≠ col 15 := hc (12, 15) (by simp)
  have e40 : col 12 ≠ col 19 := hc (12, 19) (by simp)
  have e41 : col 13 ≠ col 34 := hc (13, 34) (by simp)
  have e42 : col 14 ≠ col 22 := hc (14, 22) (by simp)
  have e43 : col 14 ≠ col 27 := hc (14, 27) (by simp)
  have e44 : col 14 ≠ col 35 := hc (14, 35) (by simp)
  have e45 : col 15 ≠ col 28 := hc (15, 28) (by simp)
  have e46 : col 16 ≠ col 20 := hc (16, 20) (by simp)
  have e47 : col 16 ≠ col 24 := hc (16, 24) (by simp)
  have e48 : col 16 ≠ col 32 := hc (16, 32) (by simp)
  have e49 : col 17 ≠ col 24 := hc (17, 24) (by simp)
  have e50 : col 17 ≠ col 32 := hc (17, 32) (by simp)
  have e51 : col 17 ≠ col 34 := hc (17, 34) (by simp)
  have e52 : col 18 ≠ col 21 := hc (18, 21) (by simp)
  have e53 : col 18 ≠ col 23 := hc (18, 23) (by simp)
  have e54 : col 18 ≠ col 36 := hc (18, 36) (by simp)
  have e55 : col 19 ≠ col 34 := hc (19, 34) (by simp)
  have e56 : col 20 ≠ col 25 := hc (20, 25) (by simp)
  have e57 : col 20 ≠ col 29 := hc (20, 29) (by simp)
  have e58 : col 20 ≠ col 30 := hc (20, 30) (by simp)
  have e59 : col 21 ≠ col 25 := hc (21, 25) (by simp)
  have e60 : col 21 ≠ col 30 := hc (21, 30) (by simp)
  have e61 : col 22 ≠ col 29 := hc (22, 29) (by simp)
  have e63 : col 22 ≠ col 36 := hc (22, 36) (by simp)
  have e64 : col 23 ≠ col 27 := hc (23, 27) (by simp)
  have e65 : col 24 ≠ col 26 := hc (24, 26) (by simp)
  have e66 : col 25 ≠ col 35 := hc (25, 35) (by simp)
  have e67 : col 26 ≠ col 34 := hc (26, 34) (by simp)
  have e68 : col 27 ≠ col 28 := hc (27, 28) (by simp)
  have e69 : col 27 ≠ col 36 := hc (27, 36) (by simp)
  have e70 : col 29 ≠ col 32 := hc (29, 32) (by simp)
  have e71 : col 29 ≠ col 35 := hc (29, 35) (by simp)
  have q0 := PEqualNP.Outside.L_lib_27445.quad (col 0) (col 3) (col 4) (col 8) e0 e11 e15 e1.symm
  have q1 := PEqualNP.Outside.L_lib_27445.quad (col 0) (col 21) (col 18) (col 36) e2 e52.symm e54 e3.symm
  have q2 := PEqualNP.Outside.L_lib_27445.quad (col 0) (col 8) (col 22) (col 36) e1 e27 e63 e3.symm
  have q3 := PEqualNP.Outside.L_lib_27445.quad (col 0) (col 3) (col 25) (col 21) e0 e13 e59.symm e2.symm
  have q4 := PEqualNP.Outside.L_lib_27445.quad (col 1) (col 9) (col 6) (col 23) e4 e22.symm e23 e5.symm
  have q5 := PEqualNP.Outside.L_lib_27445.quad (col 1) (col 9) (col 15) (col 28) e4 e30 e45 e6.symm
  have q6 := PEqualNP.Outside.L_lib_27445.quad (col 1) (col 23) (col 27) (col 28) e5 e64 e68 e6.symm
  have q7 := PEqualNP.Outside.L_lib_27445.quad (col 2) (col 12) (col 15) (col 28) e8 e39 e45 e10.symm
  have q8 := PEqualNP.Outside.L_lib_27445.quad (col 2) (col 11) (col 19) (col 12) e7 e36 e40.symm e8.symm
  have q9 := PEqualNP.Outside.L_lib_27445.quad (col 2) (col 14) (col 27) (col 28) e9 e43 e68 e10.symm
  have q10 := PEqualNP.Outside.L_lib_27445.quad (col 2) (col 11) (col 35) (col 14) e7 e37 e44.symm e9.symm
  have q11 := PEqualNP.Outside.L_lib_27445.quad (col 3) (col 4) (col 19) (col 11) e11 e17 e36.symm e12.symm
  have q12 := PEqualNP.Outside.L_lib_27445.quad (col 3) (col 11) (col 35) (col 25) e12 e37 e66.symm e13.symm
  have q13 := PEqualNP.Outside.L_lib_27445.quad (col 4) (col 8) (col 32) (col 17) e15 e28 e50.symm e16.symm
  have q14 := PEqualNP.Outside.L_lib_27445.quad (col 4) (col 17) (col 34) (col 19) e16 e51 e55.symm e17.symm
  have q15 := PEqualNP.Outside.L_lib_27445.quad (col 5) (col 6) (col 9) (col 31) e18 e22 e32 e21.symm
  have q16 := PEqualNP.Outside.L_lib_27445.quad (col 5) (col 30) (col 10) (col 31) e20 e34.symm e35 e21.symm
  have q17 := PEqualNP.Outside.L_lib_27445.quad (col 5) (col 18) (col 21) (col 30) e19 e52 e60 e20.symm
  have q18 := PEqualNP.Outside.L_lib_27445.quad (col 5) (col 6) (col 23) (col 18) e18 e23 e53.symm e19.symm
  have q19 := PEqualNP.Outside.L_lib_27445.quad (col 7) (col 10) (col 16) (col 24) e25 e33 e47 e26.symm
  have q20 := PEqualNP.Outside.L_lib_27445.quad (col 7) (col 9) (col 26) (col 24) e24 e31 e65.symm e26.symm
  have q21 := PEqualNP.Outside.L_lib_27445.quad (col 7) (col 9) (col 31) (col 10) e24 e32 e35.symm e25.symm
  have q22 := PEqualNP.Outside.L_lib_27445.quad (col 8) (col 22) (col 29) (col 32) e27 e61 e70 e28.symm
  have q23 := PEqualNP.Outside.L_lib_27445.quad (col 9) (col 13) (col 12) (col 15) e29 e38.symm e39 e30.symm
  have q24 := PEqualNP.Outside.L_lib_27445.quad (col 9) (col 13) (col 34) (col 26) e29 e41 e67.symm e31.symm
  have q25 := PEqualNP.Outside.L_lib_27445.quad (col 10) (col 16) (col 20) (col 30) e33 e46 e58 e34.symm
  have q26 := PEqualNP.Outside.L_lib_27445.quad (col 12) (col 13) (col 34) (col 19) e38 e41 e55.symm e40.symm
  have q27 := PEqualNP.Outside.L_lib_27445.quad (col 14) (col 22) (col 29) (col 35) e42 e61 e71 e44.symm
  have q28 := PEqualNP.Outside.L_lib_27445.quad (col 14) (col 22) (col 36) (col 27) e42 e63 e69.symm e43.symm
  have q29 := PEqualNP.Outside.L_lib_27445.quad (col 16) (col 24) (col 17) (col 32) e47 e49.symm e50 e48.symm
  have q30 := PEqualNP.Outside.L_lib_27445.quad (col 16) (col 20) (col 29) (col 32) e46 e57 e70 e48.symm
  have q31 := PEqualNP.Outside.L_lib_27445.quad (col 17) (col 24) (col 26) (col 34) e49 e65 e67 e51.symm
  have q32 := PEqualNP.Outside.L_lib_27445.quad (col 18) (col 23) (col 27) (col 36) e53 e64 e69 e54.symm
  have q33 := PEqualNP.Outside.L_lib_27445.quad (col 20) (col 25) (col 21) (col 30) e56 e59.symm e60 e58.symm
  have q34 := PEqualNP.Outside.L_lib_27445.quad (col 20) (col 25) (col 35) (col 29) e56 e66 e71.symm e57.symm
  have a1 := PEqualNP.Outside.L_lib_27445.d_anti (col 0) (col 8)
  have a2 := PEqualNP.Outside.L_lib_27445.d_anti (col 0) (col 21)
  have a3 := PEqualNP.Outside.L_lib_27445.d_anti (col 0) (col 36)
  have a5 := PEqualNP.Outside.L_lib_27445.d_anti (col 1) (col 23)
  have a6 := PEqualNP.Outside.L_lib_27445.d_anti (col 1) (col 28)
  have a8 := PEqualNP.Outside.L_lib_27445.d_anti (col 2) (col 12)
  have a9 := PEqualNP.Outside.L_lib_27445.d_anti (col 2) (col 14)
  have a10 := PEqualNP.Outside.L_lib_27445.d_anti (col 2) (col 28)
  have a12 := PEqualNP.Outside.L_lib_27445.d_anti (col 3) (col 11)
  have a13 := PEqualNP.Outside.L_lib_27445.d_anti (col 3) (col 25)
  have a16 := PEqualNP.Outside.L_lib_27445.d_anti (col 4) (col 17)
  have a17 := PEqualNP.Outside.L_lib_27445.d_anti (col 4) (col 19)
  have a19 := PEqualNP.Outside.L_lib_27445.d_anti (col 5) (col 18)
  have a20 := PEqualNP.Outside.L_lib_27445.d_anti (col 5) (col 30)
  have a21 := PEqualNP.Outside.L_lib_27445.d_anti (col 5) (col 31)
  have a22 := PEqualNP.Outside.L_lib_27445.d_anti (col 6) (col 9)
  have a25 := PEqualNP.Outside.L_lib_27445.d_anti (col 7) (col 10)
  have a26 := PEqualNP.Outside.L_lib_27445.d_anti (col 7) (col 24)
  have a28 := PEqualNP.Outside.L_lib_27445.d_anti (col 8) (col 32)
  have a30 := PEqualNP.Outside.L_lib_27445.d_anti (col 9) (col 15)
  have a31 := PEqualNP.Outside.L_lib_27445.d_anti (col 9) (col 26)
  have a34 := PEqualNP.Outside.L_lib_27445.d_anti (col 10) (col 30)
  have a35 := PEqualNP.Outside.L_lib_27445.d_anti (col 10) (col 31)
  have a36 := PEqualNP.Outside.L_lib_27445.d_anti (col 11) (col 19)
  have a38 := PEqualNP.Outside.L_lib_27445.d_anti (col 12) (col 13)
  have a40 := PEqualNP.Outside.L_lib_27445.d_anti (col 12) (col 19)
  have a43 := PEqualNP.Outside.L_lib_27445.d_anti (col 14) (col 27)
  have a44 := PEqualNP.Outside.L_lib_27445.d_anti (col 14) (col 35)
  have a48 := PEqualNP.Outside.L_lib_27445.d_anti (col 16) (col 32)
  have a49 := PEqualNP.Outside.L_lib_27445.d_anti (col 17) (col 24)
  have a50 := PEqualNP.Outside.L_lib_27445.d_anti (col 17) (col 32)
  have a51 := PEqualNP.Outside.L_lib_27445.d_anti (col 17) (col 34)
  have a52 := PEqualNP.Outside.L_lib_27445.d_anti (col 18) (col 21)
  have a53 := PEqualNP.Outside.L_lib_27445.d_anti (col 18) (col 23)
  have a54 := PEqualNP.Outside.L_lib_27445.d_anti (col 18) (col 36)
  have a55 := PEqualNP.Outside.L_lib_27445.d_anti (col 19) (col 34)
  have a57 := PEqualNP.Outside.L_lib_27445.d_anti (col 20) (col 29)
  have a58 := PEqualNP.Outside.L_lib_27445.d_anti (col 20) (col 30)
  have a59 := PEqualNP.Outside.L_lib_27445.d_anti (col 21) (col 25)
  have a65 := PEqualNP.Outside.L_lib_27445.d_anti (col 24) (col 26)
  have a66 := PEqualNP.Outside.L_lib_27445.d_anti (col 25) (col 35)
  have a67 := PEqualNP.Outside.L_lib_27445.d_anti (col 26) (col 34)
  have a69 := PEqualNP.Outside.L_lib_27445.d_anti (col 27) (col 36)
  have a71 := PEqualNP.Outside.L_lib_27445.d_anti (col 29) (col 35)
  obtain ⟨t0, ht0⟩ := PEqualNP.Outside.L_lib_27445.d_odd (col 0) (col 3) e0
  obtain ⟨t2, ht2⟩ := PEqualNP.Outside.L_lib_27445.d_odd (col 0) (col 21) e2
  obtain ⟨t5, ht5⟩ := PEqualNP.Outside.L_lib_27445.d_odd (col 1) (col 23) e5
  obtain ⟨t6, ht6⟩ := PEqualNP.Outside.L_lib_27445.d_odd (col 1) (col 28) e6
  obtain ⟨t7, ht7⟩ := PEqualNP.Outside.L_lib_27445.d_odd (col 2) (col 11) e7
  obtain ⟨t10, ht10⟩ := PEqualNP.Outside.L_lib_27445.d_odd (col 2) (col 28) e10
  obtain ⟨t12, ht12⟩ := PEqualNP.Outside.L_lib_27445.d_odd (col 3) (col 11) e12
  obtain ⟨t52, ht52⟩ := PEqualNP.Outside.L_lib_27445.d_odd (col 18) (col 21) e52
  obtain ⟨t53, ht53⟩ := PEqualNP.Outside.L_lib_27445.d_odd (col 18) (col 23) e53
  omega
