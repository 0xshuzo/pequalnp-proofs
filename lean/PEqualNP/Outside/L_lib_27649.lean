import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27649

def d (a b : Fin 3) : ℤ := if b = a + 1 then 1 else if a = b + 1 then -1 else 0

theorem d_anti : ∀ a b : Fin 3, d b a = - d a b := by decide

theorem d_pm : ∀ a b : Fin 3, a ≠ b → d a b = 1 ∨ d a b = -1 := by decide

theorem d_odd (a b : Fin 3) (h : a ≠ b) : ∃ t : ℤ, d a b = 2 * t + 1 := by
  rcases d_pm a b h with h1 | h1
  · exact ⟨0, by rw [h1]; norm_num⟩
  · exact ⟨-1, by rw [h1]; norm_num⟩

theorem quad : ∀ a b c e : Fin 3, a ≠ b → b ≠ c → c ≠ e → e ≠ a →
    d a b + d b c + d c e + d e a = 0 := by decide

end PEqualNP.Outside.L_lib_27649

theorem PEqualNP.Outside.L_lib_27649 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 6), (0, 16), (0, 19), (0, 33), (1, 4), (1, 27), (1, 42), (1, 54), (2, 22), (2, 45), (2, 51), (2, 54), (3, 6), (3, 19), (3, 34), (3, 50), (4, 10), (4, 17), (4, 20), (4, 39), (4, 43), (5, 9), (5, 11), (5, 37), (5, 38), (6, 12), (6, 44), (7, 29), (7, 37), (7, 53), (8, 28), (8, 31), (8, 39), (8, 43), (9, 16), (9, 19), (9, 25), (10, 15), (10, 31), (10, 39), (11, 22), (11, 47), (11, 54), (12, 34), (12, 45), (12, 51), (13, 24), (13, 30), (13, 37), (14, 18), (14, 20), (14, 23), (14, 41), (15, 28), (15, 31), (15, 32), (16, 30), (17, 37), (17, 53), (18, 32), (18, 53), (19, 38), (20, 42), (20, 48), (21, 27), (21, 29), (21, 37), (21, 40), (22, 34), (22, 50), (23, 35), (23, 36), (23, 48), (24, 26), (24, 45), (24, 54), (25, 30), (25, 37), (26, 30), (26, 44), (27, 36), (27, 48), (28, 49), (29, 46), (29, 52), (30, 33), (31, 39), (32, 49), (33, 44), (34, 47), (35, 41), (35, 46), (35, 52), (36, 42), (36, 46), (38, 47), (38, 50), (40, 42), (40, 46), (40, 48), (41, 53), (43, 49), (44, 45), (47, 51), (50, 51), (52, 53)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  rintro ⟨col, hc⟩
  subst hE
  simp only [List.forall_mem_cons] at hc
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57, e58, e59, e60, e61, e62, e63, e64, e65, e66, e67, e68, e69, e70, e71, e72, e73, e74, e75, e76, e77, e78, e79, e80, e81, e82, e83, e84, e85, e86, e87, e88, e89, e90, e91, e92, e93, e94, e95, e96, e97, e98, e99, e100, e101, e102, e103, e104, e105, -⟩ := hc
  by_cases s1 : col 4 = col 8
  · have x2 : col 4 ≠ col 28 := by rw [s1]; exact e30
    have x3 : col 4 ≠ col 31 := by rw [s1]; exact e31
    have x4 : col 8 ≠ col 1 := by rw [← s1]; exact e4.symm
    have x5 : col 8 ≠ col 10 := by rw [← s1]; exact e16
    have x6 : col 8 ≠ col 17 := by rw [← s1]; exact e17
    have x7 : col 8 ≠ col 20 := by rw [← s1]; exact e18
    have q8 := PEqualNP.Outside.L_lib_27649.quad (col 4) (col 31) (col 10) (col 39) x3 e38.symm e39 e19.symm
    have q9 := PEqualNP.Outside.L_lib_27649.quad (col 4) (col 10) (col 31) (col 39) e16 e38 e86 e19.symm
    have q10 := PEqualNP.Outside.L_lib_27649.quad (col 4) (col 10) (col 39) (col 31) e16 e39 e86.symm x3.symm
    have a11 := PEqualNP.Outside.L_lib_27649.d_anti (col 4) (col 31)
    have a12 := PEqualNP.Outside.L_lib_27649.d_anti (col 4) (col 39)
    have a13 := PEqualNP.Outside.L_lib_27649.d_anti (col 10) (col 31)
    have a14 := PEqualNP.Outside.L_lib_27649.d_anti (col 31) (col 39)
    obtain ⟨t15, ht15⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 4) (col 10) e16
    obtain ⟨t16, ht16⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 4) (col 31) x3
    obtain ⟨t17, ht17⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 10) (col 31) e38
    omega
  · by_cases s18 : col 1 = col 37
    · have x19 : col 1 ≠ col 5 := by rw [s18]; exact e23.symm
      have x20 : col 1 ≠ col 7 := by rw [s18]; exact e28.symm
      have x21 : col 1 ≠ col 13 := by rw [s18]; exact e48.symm
      have x22 : col 1 ≠ col 17 := by rw [s18]; exact e57.symm
      have x23 : col 1 ≠ col 21 := by rw [s18]; exact e66.symm
      have x24 : col 1 ≠ col 25 := by rw [s18]; exact e77.symm
      have x25 : col 37 ≠ col 4 := by rw [← s18]; exact e4
      have x26 : col 37 ≠ col 27 := by rw [← s18]; exact e5
      have x27 : col 37 ≠ col 42 := by rw [← s18]; exact e6
      have x28 : col 37 ≠ col 54 := by rw [← s18]; exact e7
      have q29 := PEqualNP.Outside.L_lib_27649.quad (col 0) (col 6) (col 3) (col 19) e0 e12.symm e13 e2.symm
      have q30 := PEqualNP.Outside.L_lib_27649.quad (col 0) (col 16) (col 9) (col 19) e1 e34.symm e35 e2.symm
      have q31 := PEqualNP.Outside.L_lib_27649.quad (col 0) (col 16) (col 30) (col 33) e1 e56 e85 e3.symm
      have q32 := PEqualNP.Outside.L_lib_27649.quad (col 0) (col 6) (col 44) (col 33) e0 e26 e88.symm e3.symm
      have q33 := PEqualNP.Outside.L_lib_27649.quad (col 1) (col 5) (col 9) (col 25) x19 e21 e36 x24.symm
      have q34 := PEqualNP.Outside.L_lib_27649.quad (col 1) (col 5) (col 11) (col 54) x19 e22 e42 e7.symm
      have q35 := PEqualNP.Outside.L_lib_27649.quad (col 1) (col 13) (col 24) (col 54) x21 e46 e75 e7.symm
      have q36 := PEqualNP.Outside.L_lib_27649.quad (col 1) (col 13) (col 30) (col 25) x21 e47 e76.symm x24.symm
      have q37 := PEqualNP.Outside.L_lib_27649.quad (col 2) (col 22) (col 11) (col 54) e8 e40.symm e42 e11.symm
      have q38 := PEqualNP.Outside.L_lib_27649.quad (col 2) (col 45) (col 12) (col 51) e9 e44.symm e45 e10.symm
      have q39 := PEqualNP.Outside.L_lib_27649.quad (col 2) (col 45) (col 24) (col 54) e9 e74.symm e75 e11.symm
      have q40 := PEqualNP.Outside.L_lib_27649.quad (col 2) (col 22) (col 50) (col 51) e8 e69 e104 e10.symm
      have q41 := PEqualNP.Outside.L_lib_27649.quad (col 3) (col 6) (col 12) (col 34) e12 e25 e43 e14.symm
      have q42 := PEqualNP.Outside.L_lib_27649.quad (col 3) (col 34) (col 22) (col 50) e14 e68.symm e69 e15.symm
      have q43 := PEqualNP.Outside.L_lib_27649.quad (col 3) (col 19) (col 38) (col 50) e13 e61 e96 e15.symm
      have q44 := PEqualNP.Outside.L_lib_27649.quad (col 5) (col 9) (col 19) (col 38) e21 e35 e61 e24.symm
      have q45 := PEqualNP.Outside.L_lib_27649.quad (col 5) (col 11) (col 47) (col 38) e22 e41 e95.symm e24.symm
      have q46 := PEqualNP.Outside.L_lib_27649.quad (col 6) (col 12) (col 45) (col 44) e25 e44 e102.symm e26.symm
      have q47 := PEqualNP.Outside.L_lib_27649.quad (col 9) (col 16) (col 30) (col 25) e34 e56 e76.symm e36.symm
      have q48 := PEqualNP.Outside.L_lib_27649.quad (col 11) (col 22) (col 34) (col 47) e40 e68 e89 e41.symm
      have q49 := PEqualNP.Outside.L_lib_27649.quad (col 12) (col 34) (col 47) (col 51) e43 e89 e103 e45.symm
      have q50 := PEqualNP.Outside.L_lib_27649.quad (col 13) (col 24) (col 26) (col 30) e46 e73 e78 e47.symm
      have q51 := PEqualNP.Outside.L_lib_27649.quad (col 24) (col 26) (col 44) (col 45) e73 e79 e102 e74.symm
      have q52 := PEqualNP.Outside.L_lib_27649.quad (col 26) (col 30) (col 33) (col 44) e78 e85 e88 e79.symm
      have q53 := PEqualNP.Outside.L_lib_27649.quad (col 38) (col 47) (col 51) (col 50) e95 e103 e104.symm e96.symm
      have a54 := PEqualNP.Outside.L_lib_27649.d_anti (col 0) (col 19)
      have a55 := PEqualNP.Outside.L_lib_27649.d_anti (col 0) (col 33)
      have a56 := PEqualNP.Outside.L_lib_27649.d_anti (col 1) (col 25)
      have a57 := PEqualNP.Outside.L_lib_27649.d_anti (col 1) (col 54)
      have a58 := PEqualNP.Outside.L_lib_27649.d_anti (col 2) (col 51)
      have a59 := PEqualNP.Outside.L_lib_27649.d_anti (col 2) (col 54)
      have a60 := PEqualNP.Outside.L_lib_27649.d_anti (col 3) (col 6)
      have a61 := PEqualNP.Outside.L_lib_27649.d_anti (col 3) (col 34)
      have a62 := PEqualNP.Outside.L_lib_27649.d_anti (col 3) (col 50)
      have a63 := PEqualNP.Outside.L_lib_27649.d_anti (col 5) (col 38)
      have a64 := PEqualNP.Outside.L_lib_27649.d_anti (col 6) (col 44)
      have a65 := PEqualNP.Outside.L_lib_27649.d_anti (col 9) (col 16)
      have a66 := PEqualNP.Outside.L_lib_27649.d_anti (col 9) (col 25)
      have a67 := PEqualNP.Outside.L_lib_27649.d_anti (col 11) (col 22)
      have a68 := PEqualNP.Outside.L_lib_27649.d_anti (col 11) (col 47)
      have a69 := PEqualNP.Outside.L_lib_27649.d_anti (col 12) (col 45)
      have a70 := PEqualNP.Outside.L_lib_27649.d_anti (col 12) (col 51)
      have a71 := PEqualNP.Outside.L_lib_27649.d_anti (col 13) (col 30)
      have a72 := PEqualNP.Outside.L_lib_27649.d_anti (col 22) (col 34)
      have a73 := PEqualNP.Outside.L_lib_27649.d_anti (col 24) (col 45)
      have a74 := PEqualNP.Outside.L_lib_27649.d_anti (col 25) (col 30)
      have a75 := PEqualNP.Outside.L_lib_27649.d_anti (col 26) (col 44)
      have a76 := PEqualNP.Outside.L_lib_27649.d_anti (col 33) (col 44)
      have a77 := PEqualNP.Outside.L_lib_27649.d_anti (col 38) (col 47)
      have a78 := PEqualNP.Outside.L_lib_27649.d_anti (col 38) (col 50)
      have a79 := PEqualNP.Outside.L_lib_27649.d_anti (col 44) (col 45)
      have a80 := PEqualNP.Outside.L_lib_27649.d_anti (col 50) (col 51)
      obtain ⟨t81, ht81⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 0) (col 6) e0
      obtain ⟨t82, ht82⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 0) (col 19) e2
      obtain ⟨t83, ht83⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 3) (col 6) e12
      obtain ⟨t84, ht84⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 3) (col 34) e14
      obtain ⟨t85, ht85⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 19) (col 38) e61
      obtain ⟨t86, ht86⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 34) (col 47) e89
      obtain ⟨t87, ht87⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 38) (col 47) e95
      omega
    · by_cases s88 : col 4 = col 18
      · have x89 : col 4 ≠ col 14 := by rw [s88]; exact e49.symm
        have x90 : col 4 ≠ col 32 := by rw [s88]; exact e59
        have x91 : col 4 ≠ col 53 := by rw [s88]; exact e60
        have x92 : col 18 ≠ col 1 := by rw [← s88]; exact e4.symm
        have x93 : col 18 ≠ col 8 := by rw [← s88]; exact s1
        have x94 : col 18 ≠ col 10 := by rw [← s88]; exact e16
        have x95 : col 18 ≠ col 17 := by rw [← s88]; exact e17
        have x96 : col 18 ≠ col 20 := by rw [← s88]; exact e18
        have x97 : col 18 ≠ col 39 := by rw [← s88]; exact e19
        have x98 : col 18 ≠ col 43 := by rw [← s88]; exact e20
        have q99 := PEqualNP.Outside.L_lib_27649.quad (col 4) (col 39) (col 8) (col 43) e19 e32.symm e33 e20.symm
        have q100 := PEqualNP.Outside.L_lib_27649.quad (col 4) (col 10) (col 15) (col 32) e16 e37 e55 x90.symm
        have q101 := PEqualNP.Outside.L_lib_27649.quad (col 4) (col 8) (col 31) (col 39) s1 e31 e86 e19.symm
        have q102 := PEqualNP.Outside.L_lib_27649.quad (col 4) (col 8) (col 39) (col 10) s1 e32 e39.symm e16.symm
        have q103 := PEqualNP.Outside.L_lib_27649.quad (col 4) (col 32) (col 49) (col 43) x90 e87 e101.symm e20.symm
        have q104 := PEqualNP.Outside.L_lib_27649.quad (col 8) (col 28) (col 15) (col 31) e30 e53.symm e54 e31.symm
        have q105 := PEqualNP.Outside.L_lib_27649.quad (col 8) (col 28) (col 49) (col 43) e30 e82 e101.symm e33.symm
        have q106 := PEqualNP.Outside.L_lib_27649.quad (col 10) (col 15) (col 31) (col 39) e37 e54 e86 e39.symm
        have q107 := PEqualNP.Outside.L_lib_27649.quad (col 15) (col 28) (col 49) (col 32) e53 e82 e87.symm e55.symm
        have a108 := PEqualNP.Outside.L_lib_27649.d_anti (col 4) (col 10)
        have a109 := PEqualNP.Outside.L_lib_27649.d_anti (col 4) (col 32)
        have a110 := PEqualNP.Outside.L_lib_27649.d_anti (col 4) (col 39)
        have a111 := PEqualNP.Outside.L_lib_27649.d_anti (col 4) (col 43)
        have a112 := PEqualNP.Outside.L_lib_27649.d_anti (col 8) (col 31)
        have a113 := PEqualNP.Outside.L_lib_27649.d_anti (col 8) (col 39)
        have a114 := PEqualNP.Outside.L_lib_27649.d_anti (col 8) (col 43)
        have a115 := PEqualNP.Outside.L_lib_27649.d_anti (col 10) (col 39)
        have a116 := PEqualNP.Outside.L_lib_27649.d_anti (col 15) (col 28)
        have a117 := PEqualNP.Outside.L_lib_27649.d_anti (col 15) (col 32)
        have a118 := PEqualNP.Outside.L_lib_27649.d_anti (col 32) (col 49)
        have a119 := PEqualNP.Outside.L_lib_27649.d_anti (col 43) (col 49)
        obtain ⟨t120, ht120⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 4) (col 8) s1
        obtain ⟨t121, ht121⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 4) (col 39) e19
        obtain ⟨t122, ht122⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 8) (col 39) e32
        omega
      · have q123 := PEqualNP.Outside.L_lib_27649.quad (col 1) (col 4) (col 17) (col 37) e4 e17 e57 (Ne.symm s18)
        have q124 := PEqualNP.Outside.L_lib_27649.quad (col 1) (col 4) (col 20) (col 42) e4 e18 e62 e6.symm
        have q125 := PEqualNP.Outside.L_lib_27649.quad (col 1) (col 27) (col 21) (col 37) e5 e64.symm e66 (Ne.symm s18)
        have q126 := PEqualNP.Outside.L_lib_27649.quad (col 1) (col 27) (col 36) (col 42) e5 e80 e93 e6.symm
        have q127 := PEqualNP.Outside.L_lib_27649.quad (col 4) (col 18) (col 14) (col 20) s88 e49.symm e50 e18.symm
        have q128 := PEqualNP.Outside.L_lib_27649.quad (col 4) (col 17) (col 53) (col 18) e17 e58 e60.symm (Ne.symm s88)
        have q129 := PEqualNP.Outside.L_lib_27649.quad (col 7) (col 37) (col 17) (col 53) e28 e57.symm e58 e29.symm
        have q130 := PEqualNP.Outside.L_lib_27649.quad (col 7) (col 29) (col 21) (col 37) e27 e65.symm e66 e28.symm
        have q131 := PEqualNP.Outside.L_lib_27649.quad (col 7) (col 29) (col 52) (col 53) e27 e84 e105 e29.symm
        have q132 := PEqualNP.Outside.L_lib_27649.quad (col 14) (col 23) (col 35) (col 41) e51 e70 e90 e52.symm
        have q133 := PEqualNP.Outside.L_lib_27649.quad (col 14) (col 20) (col 48) (col 23) e50 e63 e72.symm e51.symm
        have q134 := PEqualNP.Outside.L_lib_27649.quad (col 14) (col 18) (col 53) (col 41) e49 e60 e100.symm e52.symm
        have q135 := PEqualNP.Outside.L_lib_27649.quad (col 20) (col 42) (col 40) (col 48) e62 e97.symm e99 e63.symm
        have q136 := PEqualNP.Outside.L_lib_27649.quad (col 21) (col 29) (col 46) (col 40) e65 e83 e98.symm e67.symm
        have q137 := PEqualNP.Outside.L_lib_27649.quad (col 21) (col 27) (col 48) (col 40) e64 e81 e99.symm e67.symm
        have q138 := PEqualNP.Outside.L_lib_27649.quad (col 23) (col 36) (col 27) (col 48) e71 e80.symm e81 e72.symm
        have q139 := PEqualNP.Outside.L_lib_27649.quad (col 23) (col 35) (col 46) (col 36) e70 e91 e94.symm e71.symm
        have q140 := PEqualNP.Outside.L_lib_27649.quad (col 29) (col 46) (col 35) (col 52) e83 e91.symm e92 e84.symm
        have q141 := PEqualNP.Outside.L_lib_27649.quad (col 35) (col 41) (col 53) (col 52) e90 e100 e105.symm e92.symm
        have q142 := PEqualNP.Outside.L_lib_27649.quad (col 36) (col 42) (col 40) (col 46) e93 e97.symm e98 e94.symm
        have a143 := PEqualNP.Outside.L_lib_27649.d_anti (col 1) (col 37)
        have a144 := PEqualNP.Outside.L_lib_27649.d_anti (col 1) (col 42)
        have a145 := PEqualNP.Outside.L_lib_27649.d_anti (col 4) (col 18)
        have a146 := PEqualNP.Outside.L_lib_27649.d_anti (col 4) (col 20)
        have a147 := PEqualNP.Outside.L_lib_27649.d_anti (col 7) (col 37)
        have a148 := PEqualNP.Outside.L_lib_27649.d_anti (col 7) (col 53)
        have a149 := PEqualNP.Outside.L_lib_27649.d_anti (col 14) (col 18)
        have a150 := PEqualNP.Outside.L_lib_27649.d_anti (col 14) (col 23)
        have a151 := PEqualNP.Outside.L_lib_27649.d_anti (col 14) (col 41)
        have a152 := PEqualNP.Outside.L_lib_27649.d_anti (col 17) (col 37)
        have a153 := PEqualNP.Outside.L_lib_27649.d_anti (col 18) (col 53)
        have a154 := PEqualNP.Outside.L_lib_27649.d_anti (col 20) (col 48)
        have a155 := PEqualNP.Outside.L_lib_27649.d_anti (col 21) (col 27)
        have a156 := PEqualNP.Outside.L_lib_27649.d_anti (col 21) (col 29)
        have a157 := PEqualNP.Outside.L_lib_27649.d_anti (col 21) (col 40)
        have a158 := PEqualNP.Outside.L_lib_27649.d_anti (col 23) (col 36)
        have a159 := PEqualNP.Outside.L_lib_27649.d_anti (col 23) (col 48)
        have a160 := PEqualNP.Outside.L_lib_27649.d_anti (col 27) (col 36)
        have a161 := PEqualNP.Outside.L_lib_27649.d_anti (col 29) (col 52)
        have a162 := PEqualNP.Outside.L_lib_27649.d_anti (col 35) (col 46)
        have a163 := PEqualNP.Outside.L_lib_27649.d_anti (col 35) (col 52)
        have a164 := PEqualNP.Outside.L_lib_27649.d_anti (col 36) (col 46)
        have a165 := PEqualNP.Outside.L_lib_27649.d_anti (col 40) (col 42)
        have a166 := PEqualNP.Outside.L_lib_27649.d_anti (col 40) (col 46)
        have a167 := PEqualNP.Outside.L_lib_27649.d_anti (col 40) (col 48)
        have a168 := PEqualNP.Outside.L_lib_27649.d_anti (col 41) (col 53)
        have a169 := PEqualNP.Outside.L_lib_27649.d_anti (col 52) (col 53)
        obtain ⟨t170, ht170⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 21) (col 27) e64
        obtain ⟨t171, ht171⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 21) (col 29) e65
        obtain ⟨t172, ht172⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 27) (col 36) e80
        obtain ⟨t173, ht173⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 29) (col 46) e83
        obtain ⟨t174, ht174⟩ := PEqualNP.Outside.L_lib_27649.d_odd (col 36) (col 46) e94
        omega
