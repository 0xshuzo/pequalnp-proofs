import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_27475 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 5), (0, 9), (0, 25), (0, 29), (1, 9), (1, 13), (1, 17), (1, 18), (2, 18), (2, 24), (2, 26), (2, 31), (3, 5), (3, 25), (3, 38), (4, 12), (4, 19), (4, 22), (4, 31), (5, 8), (5, 11), (6, 16), (6, 20), (6, 23), (6, 38), (7, 13), (7, 18), (7, 26), (7, 33), (8, 15), (8, 38), (9, 11), (9, 16), (10, 13), (10, 15), (10, 25), (10, 28), (10, 33), (11, 13), (11, 15), (12, 21), (12, 30), (14, 22), (14, 30), (14, 31), (14, 34), (15, 32), (16, 17), (16, 27), (16, 29), (17, 20), (17, 23), (18, 23), (19, 30), (19, 34), (19, 35), (20, 27), (20, 37), (21, 22), (21, 34), (21, 35), (21, 36), (23, 24), (24, 38), (25, 26), (25, 36), (26, 29), (27, 28), (27, 33), (28, 32), (28, 37), (29, 33), (30, 36), (31, 35), (32, 38), (36, 38), (37, 38)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨c, h⟩
  have f : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have X : ∀ {a b k : Fin 3}, a = k → b = k → a ≠ b → False := fun ha hb hne => hne (ha.trans hb.symm)
  have h0 : c 0 ≠ c 5 := h (0, 5) (by simp)
  have h1 : c 0 ≠ c 9 := h (0, 9) (by simp)
  have h2 : c 0 ≠ c 25 := h (0, 25) (by simp)
  have h3 : c 0 ≠ c 29 := h (0, 29) (by simp)
  have h4 : c 1 ≠ c 9 := h (1, 9) (by simp)
  have h5 : c 1 ≠ c 13 := h (1, 13) (by simp)
  have h6 : c 1 ≠ c 17 := h (1, 17) (by simp)
  have h7 : c 1 ≠ c 18 := h (1, 18) (by simp)
  have h8 : c 2 ≠ c 18 := h (2, 18) (by simp)
  have h9 : c 2 ≠ c 24 := h (2, 24) (by simp)
  have h10 : c 2 ≠ c 26 := h (2, 26) (by simp)
  have h11 : c 2 ≠ c 31 := h (2, 31) (by simp)
  have h12 : c 3 ≠ c 5 := h (3, 5) (by simp)
  have h13 : c 3 ≠ c 25 := h (3, 25) (by simp)
  have h14 : c 3 ≠ c 38 := h (3, 38) (by simp)
  have h15 : c 4 ≠ c 12 := h (4, 12) (by simp)
  have h16 : c 4 ≠ c 19 := h (4, 19) (by simp)
  have h17 : c 4 ≠ c 22 := h (4, 22) (by simp)
  have h18 : c 4 ≠ c 31 := h (4, 31) (by simp)
  have h19 : c 5 ≠ c 8 := h (5, 8) (by simp)
  have h20 : c 5 ≠ c 11 := h (5, 11) (by simp)
  have h21 : c 6 ≠ c 16 := h (6, 16) (by simp)
  have h22 : c 6 ≠ c 20 := h (6, 20) (by simp)
  have h23 : c 6 ≠ c 23 := h (6, 23) (by simp)
  have h24 : c 6 ≠ c 38 := h (6, 38) (by simp)
  have h25 : c 7 ≠ c 13 := h (7, 13) (by simp)
  have h26 : c 7 ≠ c 18 := h (7, 18) (by simp)
  have h27 : c 7 ≠ c 26 := h (7, 26) (by simp)
  have h28 : c 7 ≠ c 33 := h (7, 33) (by simp)
  have h29 : c 8 ≠ c 15 := h (8, 15) (by simp)
  have h30 : c 8 ≠ c 38 := h (8, 38) (by simp)
  have h31 : c 9 ≠ c 11 := h (9, 11) (by simp)
  have h32 : c 9 ≠ c 16 := h (9, 16) (by simp)
  have h33 : c 10 ≠ c 13 := h (10, 13) (by simp)
  have h34 : c 10 ≠ c 15 := h (10, 15) (by simp)
  have h35 : c 10 ≠ c 25 := h (10, 25) (by simp)
  have h36 : c 10 ≠ c 28 := h (10, 28) (by simp)
  have h37 : c 10 ≠ c 33 := h (10, 33) (by simp)
  have h38 : c 11 ≠ c 13 := h (11, 13) (by simp)
  have h39 : c 11 ≠ c 15 := h (11, 15) (by simp)
  have h40 : c 12 ≠ c 21 := h (12, 21) (by simp)
  have h41 : c 12 ≠ c 30 := h (12, 30) (by simp)
  have h42 : c 14 ≠ c 22 := h (14, 22) (by simp)
  have h43 : c 14 ≠ c 30 := h (14, 30) (by simp)
  have h44 : c 14 ≠ c 31 := h (14, 31) (by simp)
  have h45 : c 14 ≠ c 34 := h (14, 34) (by simp)
  have h46 : c 15 ≠ c 32 := h (15, 32) (by simp)
  have h47 : c 16 ≠ c 17 := h (16, 17) (by simp)
  have h48 : c 16 ≠ c 27 := h (16, 27) (by simp)
  have h49 : c 16 ≠ c 29 := h (16, 29) (by simp)
  have h50 : c 17 ≠ c 20 := h (17, 20) (by simp)
  have h51 : c 17 ≠ c 23 := h (17, 23) (by simp)
  have h52 : c 18 ≠ c 23 := h (18, 23) (by simp)
  have h53 : c 19 ≠ c 30 := h (19, 30) (by simp)
  have h54 : c 19 ≠ c 34 := h (19, 34) (by simp)
  have h55 : c 19 ≠ c 35 := h (19, 35) (by simp)
  have h56 : c 20 ≠ c 27 := h (20, 27) (by simp)
  have h57 : c 20 ≠ c 37 := h (20, 37) (by simp)
  have h58 : c 21 ≠ c 22 := h (21, 22) (by simp)
  have h59 : c 21 ≠ c 34 := h (21, 34) (by simp)
  have h60 : c 21 ≠ c 35 := h (21, 35) (by simp)
  have h61 : c 21 ≠ c 36 := h (21, 36) (by simp)
  have h62 : c 23 ≠ c 24 := h (23, 24) (by simp)
  have h63 : c 24 ≠ c 38 := h (24, 38) (by simp)
  have h64 : c 25 ≠ c 26 := h (25, 26) (by simp)
  have h65 : c 25 ≠ c 36 := h (25, 36) (by simp)
  have h66 : c 26 ≠ c 29 := h (26, 29) (by simp)
  have h67 : c 27 ≠ c 28 := h (27, 28) (by simp)
  have h68 : c 27 ≠ c 33 := h (27, 33) (by simp)
  have h69 : c 28 ≠ c 32 := h (28, 32) (by simp)
  have h70 : c 28 ≠ c 37 := h (28, 37) (by simp)
  have h71 : c 29 ≠ c 33 := h (29, 33) (by simp)
  have h72 : c 30 ≠ c 36 := h (30, 36) (by simp)
  have h73 : c 31 ≠ c 35 := h (31, 35) (by simp)
  have h74 : c 32 ≠ c 38 := h (32, 38) (by simp)
  have h75 : c 36 ≠ c 38 := h (36, 38) (by simp)
  have h76 : c 37 ≠ c 38 := h (37, 38) (by simp)
  have e1 : c 36 = c 2 := by
    by_contra g
    rcases f (c 38) with c38|c38|c38
    rcases f (c 6) with c6|c6|c6
    exact X c6 c38 h24
    rcases f (c 16) with c16|c16|c16
    rcases f (c 9) with c9|c9|c9
    exact X c9 c16 h32
    rcases f (c 0) with c0|c0|c0
    rcases f (c 25) with c25|c25|c25
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    exact X c3 c25 h13
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c29 c33 h71
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 18) with c18|c18|c18
    rcases f (c 1) with c1|c1|c1
    exact X c1 c18 h7
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c1 c17 h6
    exact X c2 c18 h8
    exact X c7 c18 h26
    exact X c7 c13 h25
    exact X c36 c2 g
    exact X c25 c26 h64
    exact X c26 c29 h66
    exact X c27 c33 h68
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c28 c32 h69
    exact X c8 c15 h29
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c26 c29 h66
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c2 c26 h10
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c26 c29 h66
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c7 c13 h25
    exact X c7 c18 h26
    exact X c36 c2 g
    exact X c10 c13 h33
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c26 c29 h66
    exact X c1 c13 h5
    exact X c7 c18 h26
    exact X c7 c26 h27
    exact X c1 c18 h7
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c36 c2 g
    exact X c1 c17 h6
    exact X c3 c5 h12
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    exact X c3 c5 h12
    rcases f (c 11) with c11|c11|c11
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c27 c33 h68
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c36 c2 g
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c7 c13 h25
    rcases f (c 1) with c1|c1|c1
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c2 c18 h8
    exact X c1 c9 h4
    exact X c1 c13 h5
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c25 c26 h64
    exact X c29 c33 h71
    exact X c27 c28 h67
    rcases f (c 13) with c13|c13|c13
    exact X c11 c13 h38
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c7 c13 h25
    exact X c25 c26 h64
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c7 c13 h25
    exact X c2 c18 h8
    exact X c1 c9 h4
    exact X c1 c13 h5
    exact X c10 c15 h34
    exact X c25 c36 h65
    exact X c15 c32 h46
    exact X c5 c8 h19
    exact X c9 c11 h31
    exact X c5 c11 h20
    exact X c3 c25 h13
    exact X c0 c9 h1
    rcases f (c 29) with c29|c29|c29
    exact X c16 c29 h49
    rcases f (c 25) with c25|c25|c25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c26 c29 h66
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 11) with c11|c11|c11
    rcases f (c 5) with c5|c5|c5
    exact X c5 c11 h20
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c10 c15 h34
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c8 c15 h29
    exact X c0 c5 h0
    exact X c9 c11 h31
    exact X c11 c13 h38
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    exact X c9 c11 h31
    rcases f (c 15) with c15|c15|c15
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c1 c17 h6
    exact X c10 c15 h34
    exact X c11 c15 h39
    exact X c7 c26 h27
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 33) with c33|c33|c33
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    exact X c1 c9 h4
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    exact X c9 c11 h31
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c1 c17 h6
    exact X c7 c13 h25
    exact X c10 c13 h33
    exact X c7 c26 h27
    exact X c29 c33 h71
    exact X c10 c33 h37
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    exact X c3 c25 h13
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c15 c32 h46
    rcases f (c 11) with c11|c11|c11
    rcases f (c 5) with c5|c5|c5
    exact X c5 c11 h20
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c8 c15 h29
    exact X c0 c5 h0
    exact X c9 c11 h31
    exact X c11 c15 h39
    exact X c28 c32 h69
    exact X c27 c33 h68
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c36 c2 g
    exact X c7 c18 h26
    exact X c10 c13 h33
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c1 c18 h7
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c36 c2 g
    exact X c1 c17 h6
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c0 c25 h2
    exact X c0 c29 h3
    rcases f (c 0) with c0|c0|c0
    rcases f (c 25) with c25|c25|c25
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    exact X c3 c25 h13
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c15 c32 h46
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c29 c33 h71
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c7 c18 h26
    exact X c1 c13 h5
    exact X c1 c9 h4
    exact X c7 c13 h25
    exact X c36 c2 g
    exact X c25 c26 h64
    exact X c26 c29 h66
    exact X c27 c33 h68
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c28 c32 h69
    exact X c10 c15 h34
    rcases f (c 13) with c13|c13|c13
    exact X c11 c13 h38
    rcases f (c 1) with c1|c1|c1
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c26 c29 h66
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c2 c26 h10
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c26 c29 h66
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c7 c13 h25
    exact X c7 c18 h26
    exact X c36 c2 g
    exact X c1 c13 h5
    exact X c1 c9 h4
    exact X c10 c13 h33
    exact X c8 c15 h29
    exact X c5 c11 h20
    exact X c9 c11 h31
    exact X c3 c5 h12
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    exact X c3 c5 h12
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c27 c33 h68
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c36 c2 g
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 1) with c1|c1|c1
    exact X c1 c18 h7
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c1 c9 h4
    exact X c7 c18 h26
    exact X c2 c18 h8
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c25 c26 h64
    exact X c29 c33 h71
    exact X c27 c28 h67
    exact X c15 c32 h46
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c7 c13 h25
    exact X c25 c26 h64
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c7 c13 h25
    exact X c2 c18 h8
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 20) with c20|c20|c20
    rcases f (c 23) with c23|c23|c23
    rcases f (c 18) with c18|c18|c18
    exact X c18 c23 h52
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    exact X c1 c13 h5
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c7 c18 h26
    exact X c25 c26 h64
    exact X c36 c2 g
    exact X c2 c18 h8
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c6 c20 h22
    exact X c17 c20 h50
    exact X c1 c9 h4
    exact X c10 c25 h35
    exact X c25 c36 h65
    exact X c5 c8 h19
    exact X c3 c25 h13
    rcases f (c 29) with c29|c29|c29
    exact X c16 c29 h49
    exact X c0 c29 h3
    rcases f (c 25) with c25|c25|c25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c9 c11 h31
    exact X c1 c9 h4
    exact X c10 c13 h33
    exact X c7 c13 h25
    exact X c10 c33 h37
    exact X c29 c33 h71
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    rcases f (c 5) with c5|c5|c5
    exact X c5 c11 h20
    exact X c0 c5 h0
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c8 c15 h29
    exact X c5 c8 h19
    exact X c10 c15 h34
    exact X c11 c13 h38
    exact X c9 c11 h31
    exact X c10 c13 h33
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    rcases f (c 15) with c15|c15|c15
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c11 c15 h39
    exact X c10 c15 h34
    exact X c9 c11 h31
    exact X c1 c13 h5
    exact X c10 c13 h33
    exact X c1 c9 h4
    exact X c26 c29 h66
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c28 c32 h69
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 11) with c11|c11|c11
    rcases f (c 5) with c5|c5|c5
    exact X c5 c11 h20
    exact X c0 c5 h0
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c8 c15 h29
    exact X c5 c8 h19
    exact X c11 c15 h39
    exact X c9 c11 h31
    exact X c15 c32 h46
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c29 c33 h71
    rcases f (c 33) with c33|c33|c33
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c36 c2 g
    exact X c2 c18 h8
    exact X c7 c13 h25
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 20) with c20|c20|c20
    rcases f (c 23) with c23|c23|c23
    rcases f (c 18) with c18|c18|c18
    exact X c18 c23 h52
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c7 c18 h26
    exact X c36 c2 g
    exact X c2 c18 h8
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c6 c20 h22
    exact X c17 c20 h50
    exact X c1 c9 h4
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c10 c25 h35
    exact X c25 c36 h65
    exact X c3 c25 h13
    exact X c0 c9 h1
    exact X c6 c16 h21
    rcases f (c 9) with c9|c9|c9
    rcases f (c 0) with c0|c0|c0
    exact X c0 c9 h1
    rcases f (c 29) with c29|c29|c29
    rcases f (c 25) with c25|c25|c25
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    rcases f (c 20) with c20|c20|c20
    exact X c17 c20 h50
    exact X c6 c20 h22
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c6 c23 h23
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c26 h10
    exact X c7 c33 h28
    exact X c1 c18 h7
    exact X c18 c23 h52
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c7 c33 h28
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c10 c33 h37
    exact X c0 c25 h2
    rcases f (c 26) with c26|c26|c26
    exact X c26 c29 h66
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c11 c15 h39
    rcases f (c 17) with c17|c17|c17
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c1 c17 h6
    exact X c16 c17 h47
    exact X c11 c13 h38
    exact X c7 c26 h27
    exact X c7 c13 h25
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c11 c13 h38
    rcases f (c 5) with c5|c5|c5
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c16 c27 h48
    exact X c28 c32 h69
    exact X c11 c15 h39
    exact X c0 c5 h0
    exact X c5 c11 h20
    exact X c1 c13 h5
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 17) with c17|c17|c17
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c1 c17 h6
    exact X c16 c17 h47
    exact X c11 c13 h38
    exact X c1 c13 h5
    exact X c7 c26 h27
    exact X c7 c33 h28
    exact X c10 c25 h35
    exact X c25 c36 h65
    exact X c3 c25 h13
    exact X c25 c26 h64
    exact X c0 c29 h3
    exact X c16 c29 h49
    rcases f (c 25) with c25|c25|c25
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    rcases f (c 20) with c20|c20|c20
    exact X c17 c20 h50
    exact X c6 c20 h22
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c6 c23 h23
    rcases f (c 18) with c18|c18|c18
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c2 c24 h9
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c1 c13 h5
    exact X c7 c13 h25
    exact X c2 c26 h10
    exact X c23 c24 h62
    exact X c1 c18 h7
    exact X c18 c23 h52
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 13) with c13|c13|c13
    rcases f (c 5) with c5|c5|c5
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c5 c11 h20
    rcases f (c 15) with c15|c15|c15
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    exact X c3 c5 h12
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c5 c8 h19
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    exact X c10 c15 h34
    exact X c11 c15 h39
    exact X c0 c5 h0
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 17) with c17|c17|c17
    rcases f (c 20) with c20|c20|c20
    exact X c17 c20 h50
    exact X c6 c20 h22
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c6 c23 h23
    rcases f (c 18) with c18|c18|c18
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c2 c24 h9
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c2 c26 h10
    exact X c23 c24 h62
    exact X c1 c18 h7
    exact X c18 c23 h52
    exact X c1 c17 h6
    exact X c16 c17 h47
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    rcases f (c 15) with c15|c15|c15
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    exact X c11 c15 h39
    exact X c10 c15 h34
    exact X c11 c13 h38
    exact X c1 c13 h5
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c10 c33 h37
    exact X c1 c18 h7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c5 c11 h20
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    exact X c3 c5 h12
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c10 c33 h37
    exact X c1 c18 h7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    exact X c1 c13 h5
    exact X c0 c5 h0
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    exact X c3 c25 h13
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 5) with c5|c5|c5
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c11 c15 h39
    rcases f (c 17) with c17|c17|c17
    rcases f (c 20) with c20|c20|c20
    exact X c17 c20 h50
    exact X c6 c20 h22
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c6 c23 h23
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c36 c2 g
    exact X c1 c18 h7
    exact X c18 c23 h52
    exact X c1 c17 h6
    exact X c16 c17 h47
    exact X c5 c11 h20
    exact X c0 c5 h0
    exact X c11 c13 h38
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c11 c13 h38
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c16 c27 h48
    exact X c28 c32 h69
    exact X c11 c15 h39
    exact X c1 c13 h5
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 17) with c17|c17|c17
    rcases f (c 20) with c20|c20|c20
    exact X c17 c20 h50
    exact X c6 c20 h22
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c6 c23 h23
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c36 c2 g
    exact X c1 c18 h7
    exact X c18 c23 h52
    exact X c1 c17 h6
    exact X c16 c17 h47
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c11 c13 h38
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c10 c33 h37
    exact X c1 c13 h5
    exact X c7 c18 h26
    exact X c7 c26 h27
    exact X c1 c18 h7
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c36 c2 g
    exact X c0 c25 h2
    rcases f (c 0) with c0|c0|c0
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 25) with c25|c25|c25
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    exact X c3 c25 h13
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c16 c27 h48
    exact X c28 c32 h69
    exact X c8 c15 h29
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 28) with c28|c28|c28
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    exact X c7 c13 h25
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c36 c2 g
    exact X c7 c18 h26
    exact X c16 c17 h47
    exact X c10 c13 h33
    exact X c1 c9 h4
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c1 c18 h7
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c36 c2 g
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c3 c5 h12
    rcases f (c 26) with c26|c26|c26
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    exact X c3 c5 h12
    rcases f (c 11) with c11|c11|c11
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c36 c2 g
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    rcases f (c 10) with c10|c10|c10
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c7 c13 h25
    rcases f (c 1) with c1|c1|c1
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c2 c18 h8
    exact X c1 c9 h4
    exact X c1 c13 h5
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    exact X c11 c13 h38
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c2 c18 h8
    exact X c7 c13 h25
    exact X c1 c9 h4
    exact X c1 c13 h5
    exact X c10 c15 h34
    exact X c2 c24 h9
    exact X c25 c36 h65
    exact X c15 c32 h46
    exact X c5 c8 h19
    exact X c9 c11 h31
    exact X c5 c11 h20
    exact X c3 c25 h13
    exact X c26 c29 h66
    exact X c25 c26 h64
    exact X c16 c29 h49
    exact X c0 c9 h1
    rcases f (c 25) with c25|c25|c25
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 11) with c11|c11|c11
    rcases f (c 5) with c5|c5|c5
    exact X c5 c11 h20
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c10 c15 h34
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c8 c15 h29
    exact X c0 c5 h0
    exact X c9 c11 h31
    exact X c11 c13 h38
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    exact X c9 c11 h31
    rcases f (c 15) with c15|c15|c15
    rcases f (c 5) with c5|c5|c5
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    exact X c3 c5 h12
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c5 c8 h19
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    exact X c0 c5 h0
    exact X c10 c15 h34
    exact X c11 c15 h39
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 7) with c7|c7|c7
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c10 c33 h37
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    exact X c7 c18 h26
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    exact X c3 c5 h12
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    rcases f (c 7) with c7|c7|c7
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c10 c33 h37
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    exact X c7 c18 h26
    exact X c0 c5 h0
    exact X c16 c17 h47
    exact X c10 c13 h33
    exact X c1 c9 h4
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c10 c33 h37
    exact X c1 c18 h7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    exact X c1 c13 h5
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    exact X c3 c5 h12
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    rcases f (c 11) with c11|c11|c11
    rcases f (c 13) with c13|c13|c13
    exact X c11 c13 h38
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c15 c32 h46
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c10 c33 h37
    exact X c1 c18 h7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    exact X c8 c15 h29
    exact X c1 c13 h5
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c10 c33 h37
    exact X c1 c18 h7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    exact X c1 c13 h5
    exact X c0 c5 h0
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    exact X c3 c25 h13
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c16 c27 h48
    exact X c28 c32 h69
    exact X c11 c15 h39
    exact X c7 c13 h25
    exact X c7 c26 h27
    exact X c11 c13 h38
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c16 c27 h48
    exact X c28 c32 h69
    exact X c8 c15 h29
    exact X c0 c5 h0
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c2 c26 h10
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c16 c27 h48
    exact X c28 c32 h69
    exact X c11 c15 h39
    exact X c7 c13 h25
    exact X c7 c18 h26
    exact X c11 c13 h38
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c16 c27 h48
    exact X c28 c32 h69
    exact X c8 c15 h29
    exact X c0 c5 h0
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c36 c2 g
    exact X c16 c17 h47
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c16 c27 h48
    exact X c28 c32 h69
    exact X c11 c15 h39
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c16 c27 h48
    exact X c28 c32 h69
    exact X c8 c15 h29
    exact X c0 c5 h0
    exact X c7 c13 h25
    exact X c7 c26 h27
    exact X c1 c18 h7
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    exact X c7 c13 h25
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c36 c2 g
    exact X c1 c13 h5
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c10 c33 h37
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c2 c26 h10
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c10 c33 h37
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c7 c13 h25
    exact X c7 c18 h26
    exact X c36 c2 g
    exact X c16 c17 h47
    exact X c10 c13 h33
    exact X c1 c9 h4
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c10 c33 h37
    exact X c1 c13 h5
    exact X c7 c18 h26
    exact X c7 c26 h27
    exact X c1 c18 h7
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c36 c2 g
    exact X c0 c25 h2
    exact X c9 c16 h32
    rcases f (c 16) with c16|c16|c16
    rcases f (c 9) with c9|c9|c9
    exact X c9 c16 h32
    rcases f (c 0) with c0|c0|c0
    rcases f (c 25) with c25|c25|c25
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    exact X c3 c25 h13
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c28 h67
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c29 c33 h71
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 18) with c18|c18|c18
    rcases f (c 1) with c1|c1|c1
    exact X c1 c18 h7
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c1 c17 h6
    exact X c2 c18 h8
    exact X c7 c18 h26
    exact X c7 c13 h25
    exact X c36 c2 g
    exact X c25 c26 h64
    exact X c26 c29 h66
    exact X c27 c33 h68
    exact X c28 c32 h69
    exact X c8 c15 h29
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c26 c29 h66
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c2 c26 h10
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c26 c29 h66
    exact X c7 c13 h25
    exact X c7 c18 h26
    exact X c36 c2 g
    exact X c10 c13 h33
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 20) with c20|c20|c20
    rcases f (c 23) with c23|c23|c23
    rcases f (c 18) with c18|c18|c18
    exact X c18 c23 h52
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c26 c29 h66
    exact X c1 c13 h5
    exact X c7 c18 h26
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c36 c2 g
    exact X c1 c18 h7
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c17 c20 h50
    exact X c6 c20 h22
    exact X c1 c17 h6
    exact X c3 c5 h12
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    exact X c3 c5 h12
    rcases f (c 11) with c11|c11|c11
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c27 c33 h68
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c36 c2 g
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c7 c13 h25
    rcases f (c 1) with c1|c1|c1
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c2 c18 h8
    exact X c1 c9 h4
    exact X c1 c13 h5
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c25 c26 h64
    exact X c29 c33 h71
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c28 h67
    rcases f (c 13) with c13|c13|c13
    exact X c11 c13 h38
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c7 c13 h25
    exact X c25 c26 h64
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c2 c26 h10
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c7 c18 h26
    exact X c7 c13 h25
    exact X c2 c18 h8
    exact X c1 c9 h4
    exact X c1 c13 h5
    exact X c10 c15 h34
    exact X c25 c36 h65
    exact X c15 c32 h46
    exact X c5 c8 h19
    exact X c9 c11 h31
    exact X c5 c11 h20
    exact X c3 c25 h13
    exact X c0 c9 h1
    rcases f (c 29) with c29|c29|c29
    exact X c16 c29 h49
    rcases f (c 25) with c25|c25|c25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c26 c29 h66
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 11) with c11|c11|c11
    rcases f (c 5) with c5|c5|c5
    exact X c5 c11 h20
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c10 c15 h34
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c8 c15 h29
    exact X c0 c5 h0
    exact X c9 c11 h31
    exact X c11 c13 h38
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    exact X c9 c11 h31
    rcases f (c 15) with c15|c15|c15
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c1 c17 h6
    exact X c10 c15 h34
    exact X c11 c15 h39
    exact X c7 c26 h27
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 33) with c33|c33|c33
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    exact X c1 c9 h4
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    exact X c9 c11 h31
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c1 c17 h6
    exact X c7 c13 h25
    exact X c10 c13 h33
    exact X c7 c26 h27
    exact X c29 c33 h71
    exact X c10 c33 h37
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    exact X c3 c25 h13
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c15 c32 h46
    rcases f (c 11) with c11|c11|c11
    rcases f (c 5) with c5|c5|c5
    exact X c5 c11 h20
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c8 c15 h29
    exact X c0 c5 h0
    exact X c9 c11 h31
    exact X c11 c15 h39
    exact X c28 c32 h69
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c36 c2 g
    exact X c7 c18 h26
    exact X c10 c13 h33
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 20) with c20|c20|c20
    rcases f (c 23) with c23|c23|c23
    rcases f (c 18) with c18|c18|c18
    exact X c18 c23 h52
    rcases f (c 2) with c2|c2|c2
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c36 c2 g
    exact X c1 c18 h7
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c17 c20 h50
    exact X c6 c20 h22
    exact X c1 c17 h6
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c0 c25 h2
    exact X c0 c29 h3
    rcases f (c 0) with c0|c0|c0
    rcases f (c 25) with c25|c25|c25
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    exact X c3 c25 h13
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c15 c32 h46
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c28 h67
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c29 c33 h71
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c7 c18 h26
    exact X c1 c13 h5
    exact X c1 c9 h4
    exact X c7 c13 h25
    exact X c36 c2 g
    exact X c25 c26 h64
    exact X c26 c29 h66
    exact X c27 c33 h68
    exact X c28 c32 h69
    exact X c10 c15 h34
    rcases f (c 13) with c13|c13|c13
    exact X c11 c13 h38
    rcases f (c 1) with c1|c1|c1
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c26 c29 h66
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c2 c26 h10
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c26 c29 h66
    exact X c7 c13 h25
    exact X c7 c18 h26
    exact X c36 c2 g
    exact X c1 c13 h5
    exact X c1 c9 h4
    exact X c10 c13 h33
    exact X c8 c15 h29
    exact X c5 c11 h20
    exact X c9 c11 h31
    exact X c3 c5 h12
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    exact X c3 c5 h12
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c27 c33 h68
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c36 c2 g
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 1) with c1|c1|c1
    exact X c1 c18 h7
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c6 c23 h23
    exact X c1 c9 h4
    exact X c7 c18 h26
    exact X c2 c18 h8
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c25 c26 h64
    exact X c29 c33 h71
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c28 h67
    exact X c15 c32 h46
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c7 c13 h25
    exact X c25 c26 h64
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c2 c26 h10
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c7 c18 h26
    exact X c7 c13 h25
    exact X c2 c18 h8
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    exact X c1 c13 h5
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c7 c18 h26
    exact X c25 c26 h64
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c9 h4
    exact X c10 c25 h35
    exact X c25 c36 h65
    exact X c5 c8 h19
    exact X c3 c25 h13
    rcases f (c 29) with c29|c29|c29
    exact X c16 c29 h49
    exact X c0 c29 h3
    rcases f (c 25) with c25|c25|c25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c2 c26 h10
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c9 c11 h31
    exact X c1 c9 h4
    exact X c10 c13 h33
    exact X c7 c13 h25
    exact X c10 c33 h37
    exact X c29 c33 h71
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    rcases f (c 5) with c5|c5|c5
    exact X c5 c11 h20
    exact X c0 c5 h0
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c8 c15 h29
    exact X c5 c8 h19
    exact X c10 c15 h34
    exact X c11 c13 h38
    exact X c9 c11 h31
    exact X c10 c13 h33
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    rcases f (c 15) with c15|c15|c15
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c2 c26 h10
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c11 c15 h39
    exact X c10 c15 h34
    exact X c9 c11 h31
    exact X c1 c13 h5
    exact X c10 c13 h33
    exact X c1 c9 h4
    exact X c26 c29 h66
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c28 c32 h69
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 11) with c11|c11|c11
    rcases f (c 5) with c5|c5|c5
    exact X c5 c11 h20
    exact X c0 c5 h0
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c8 c15 h29
    exact X c5 c8 h19
    exact X c11 c15 h39
    exact X c9 c11 h31
    exact X c15 c32 h46
    exact X c27 c28 h67
    exact X c29 c33 h71
    rcases f (c 33) with c33|c33|c33
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c36 c2 g
    exact X c2 c18 h8
    exact X c7 c13 h25
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c7 c18 h26
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c9 h4
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c10 c25 h35
    exact X c25 c36 h65
    exact X c3 c25 h13
    exact X c0 c9 h1
    rcases f (c 9) with c9|c9|c9
    rcases f (c 0) with c0|c0|c0
    exact X c0 c9 h1
    rcases f (c 25) with c25|c25|c25
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c7 c26 h27
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c13 h25
    rcases f (c 13) with c13|c13|c13
    rcases f (c 15) with c15|c15|c15
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c7 c26 h27
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c10 c15 h34
    exact X c11 c15 h39
    exact X c1 c13 h5
    exact X c11 c13 h38
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c7 c26 h27
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c13 h25
    exact X c5 c8 h19
    exact X c3 c5 h12
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    rcases f (c 17) with c17|c17|c17
    rcases f (c 20) with c20|c20|c20
    exact X c17 c20 h50
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    rcases f (c 18) with c18|c18|c18
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c26 h27
    exact X c2 c24 h9
    exact X c18 c23 h52
    exact X c1 c18 h7
    exact X c6 c23 h23
    exact X c6 c20 h22
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 5) with c5|c5|c5
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c7 c26 h27
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 15) with c15|c15|c15
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c7 c26 h27
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c5 c8 h19
    exact X c3 c5 h12
    exact X c11 c15 h39
    exact X c10 c15 h34
    exact X c5 c11 h20
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 17) with c17|c17|c17
    rcases f (c 20) with c20|c20|c20
    exact X c17 c20 h50
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    rcases f (c 18) with c18|c18|c18
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    rcases f (c 13) with c13|c13|c13
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c13 h25
    exact X c1 c13 h5
    exact X c7 c26 h27
    exact X c2 c24 h9
    exact X c18 c23 h52
    exact X c1 c18 h7
    exact X c6 c23 h23
    exact X c6 c20 h22
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c11 c15 h39
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c28 h67
    exact X c15 c32 h46
    exact X c8 c15 h29
    exact X c11 c13 h38
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c11 c13 h38
    rcases f (c 5) with c5|c5|c5
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 17) with c17|c17|c17
    rcases f (c 20) with c20|c20|c20
    exact X c17 c20 h50
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c36 c2 g
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c18 c23 h52
    exact X c1 c18 h7
    exact X c6 c23 h23
    exact X c6 c20 h22
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c11 c15 h39
    exact X c0 c5 h0
    exact X c5 c11 h20
    exact X c1 c13 h5
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c11 c13 h38
    exact X c7 c26 h27
    exact X c7 c18 h26
    exact X c25 c26 h64
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 13) with c13|c13|c13
    rcases f (c 17) with c17|c17|c17
    rcases f (c 20) with c20|c20|c20
    exact X c17 c20 h50
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c36 c2 g
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c18 c23 h52
    exact X c1 c18 h7
    exact X c6 c23 h23
    exact X c6 c20 h22
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c10 c13 h33
    exact X c1 c13 h5
    exact X c10 c25 h35
    exact X c25 c36 h65
    exact X c3 c25 h13
    rcases f (c 29) with c29|c29|c29
    rcases f (c 25) with c25|c25|c25
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c33 h28
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c7 c26 h27
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 17) with c17|c17|c17
    rcases f (c 20) with c20|c20|c20
    exact X c17 c20 h50
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    exact X c7 c33 h28
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c7 c26 h27
    exact X c18 c23 h52
    exact X c1 c18 h7
    exact X c6 c23 h23
    exact X c6 c20 h22
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c10 c33 h37
    rcases f (c 26) with c26|c26|c26
    exact X c26 c29 h66
    exact X c25 c26 h64
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    exact X c3 c25 h13
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 5) with c5|c5|c5
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c11 c15 h39
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c28 h67
    exact X c15 c32 h46
    exact X c8 c15 h29
    exact X c5 c11 h20
    exact X c0 c5 h0
    exact X c11 c13 h38
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 7) with c7|c7|c7
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c11 c13 h38
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 17) with c17|c17|c17
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c11 c15 h39
    exact X c7 c13 h25
    exact X c7 c26 h27
    exact X c1 c13 h5
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c11 c13 h38
    rcases f (c 17) with c17|c17|c17
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c10 c13 h33
    exact X c7 c33 h28
    exact X c7 c26 h27
    exact X c10 c33 h37
    exact X c0 c25 h2
    exact X c16 c29 h49
    exact X c0 c29 h3
    exact X c9 c16 h32
    rcases f (c 0) with c0|c0|c0
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c16 c29 h49
    rcases f (c 25) with c25|c25|c25
    exact X c0 c25 h2
    rcases f (c 26) with c26|c26|c26
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    exact X c3 c25 h13
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c5 c8 h19
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    exact X c15 c32 h46
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    exact X c25 c36 h65
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c2 c24 h9
    rcases f (c 10) with c10|c10|c10
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c7 c18 h26
    exact X c1 c13 h5
    exact X c1 c9 h4
    exact X c7 c13 h25
    exact X c29 c33 h71
    exact X c28 c32 h69
    exact X c10 c15 h34
    rcases f (c 13) with c13|c13|c13
    exact X c11 c13 h38
    rcases f (c 1) with c1|c1|c1
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c7 c18 h26
    exact X c1 c13 h5
    exact X c1 c9 h4
    exact X c10 c13 h33
    exact X c36 c2 g
    exact X c8 c15 h29
    exact X c5 c11 h20
    exact X c9 c11 h31
    exact X c3 c5 h12
    exact X c25 c26 h64
    exact X c26 c29 h66
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    exact X c3 c5 h12
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c8 c15 h29
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c28 h67
    exact X c15 c32 h46
    exact X c29 c33 h71
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 28) with c28|c28|c28
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c36 c2 g
    exact X c2 c18 h8
    exact X c7 c13 h25
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c7 c18 h26
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c9 h4
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c10 c25 h35
    exact X c25 c36 h65
    exact X c5 c8 h19
    exact X c3 c25 h13
    rcases f (c 25) with c25|c25|c25
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    rcases f (c 7) with c7|c7|c7
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c13 h25
    exact X c9 c11 h31
    exact X c0 c5 h0
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    rcases f (c 7) with c7|c7|c7
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c13 h25
    exact X c5 c8 h19
    exact X c3 c5 h12
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c7 c26 h27
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c13 h25
    exact X c9 c11 h31
    exact X c0 c5 h0
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    rcases f (c 11) with c11|c11|c11
    rcases f (c 13) with c13|c13|c13
    exact X c11 c13 h38
    exact X c1 c13 h5
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c13 h25
    exact X c15 c32 h46
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c7 c26 h27
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c13 h25
    exact X c5 c11 h20
    exact X c5 c8 h19
    exact X c3 c5 h12
    exact X c1 c9 h4
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    rcases f (c 5) with c5|c5|c5
    exact X c5 c11 h20
    exact X c0 c5 h0
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    exact X c8 c15 h29
    exact X c5 c8 h19
    exact X c10 c15 h34
    exact X c11 c13 h38
    exact X c9 c11 h31
    exact X c10 c13 h33
    rcases f (c 13) with c13|c13|c13
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    rcases f (c 15) with c15|c15|c15
    rcases f (c 5) with c5|c5|c5
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c7 c26 h27
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c0 c5 h0
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c7 c26 h27
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c5 c8 h19
    exact X c3 c5 h12
    exact X c11 c15 h39
    exact X c10 c15 h34
    exact X c9 c11 h31
    exact X c1 c13 h5
    exact X c10 c13 h33
    exact X c1 c9 h4
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    exact X c3 c38 h14
    rcases f (c 36) with c36|c36|c36
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c11 c13 h38
    rcases f (c 7) with c7|c7|c7
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c11 c15 h39
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c28 h67
    exact X c15 c32 h46
    exact X c8 c15 h29
    exact X c7 c26 h27
    exact X c7 c13 h25
    exact X c9 c11 h31
    exact X c0 c5 h0
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c28 h67
    exact X c15 c32 h46
    exact X c5 c8 h19
    exact X c25 c26 h64
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c11 c13 h38
    rcases f (c 7) with c7|c7|c7
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c11 c15 h39
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c28 h67
    exact X c15 c32 h46
    exact X c8 c15 h29
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c7 c13 h25
    exact X c9 c11 h31
    exact X c0 c5 h0
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c28 h67
    exact X c15 c32 h46
    exact X c5 c8 h19
    exact X c2 c24 h9
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c2 c18 h8
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c11 c15 h39
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c28 h67
    exact X c15 c32 h46
    exact X c8 c15 h29
    exact X c9 c11 h31
    exact X c0 c5 h0
    rcases f (c 8) with c8|c8|c8
    exact X c8 c38 h30
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c28 h67
    exact X c15 c32 h46
    exact X c5 c8 h19
    exact X c7 c26 h27
    exact X c7 c13 h25
    exact X c25 c26 h64
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c6 c23 h23
    exact X c7 c13 h25
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c9 h4
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c7 c26 h27
    exact X c7 c13 h25
    exact X c25 c26 h64
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c2 c26 h10
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c7 c18 h26
    exact X c7 c13 h25
    exact X c2 c18 h8
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    exact X c1 c13 h5
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    exact X c7 c26 h27
    exact X c7 c18 h26
    exact X c25 c26 h64
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c9 h4
    exact X c10 c25 h35
    exact X c25 c36 h65
    exact X c3 c25 h13
    exact X c0 c9 h1
    exact X c6 c16 h21
    rcases f (c 6) with c6|c6|c6
    rcases f (c 16) with c16|c16|c16
    exact X c6 c16 h21
    rcases f (c 9) with c9|c9|c9
    rcases f (c 0) with c0|c0|c0
    exact X c0 c9 h1
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    exact X c3 c38 h14
    rcases f (c 5) with c5|c5|c5
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 33) with c33|c33|c33
    rcases f (c 29) with c29|c29|c29
    exact X c29 c33 h71
    exact X c0 c29 h3
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    exact X c1 c18 h7
    rcases f (c 17) with c17|c17|c17
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c7 c18 h26
    exact X c10 c13 h33
    exact X c7 c13 h25
    exact X c2 c26 h10
    exact X c36 c2 g
    exact X c26 c29 h66
    exact X c10 c33 h37
    exact X c27 c33 h68
    exact X c20 c27 h56
    exact X c10 c28 h36
    exact X c28 c32 h69
    exact X c10 c15 h34
    exact X c8 c15 h29
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c18 c23 h52
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c26 h27
    exact X c36 c2 g
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 17) with c17|c17|c17
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c1 c18 h7
    rcases f (c 18) with c18|c18|c18
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    rcases f (c 13) with c13|c13|c13
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c13 h25
    exact X c1 c13 h5
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c36 c2 g
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c0 c5 h0
    exact X c3 c5 h12
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    rcases f (c 5) with c5|c5|c5
    exact X c3 c5 h12
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 8) with c8|c8|c8
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    exact X c11 c15 h39
    rcases f (c 32) with c32|c32|c32
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c11 c13 h38
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c13 h25
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c7 c13 h25
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c13 h5
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    rcases f (c 33) with c33|c33|c33
    exact X c27 c33 h68
    exact X c10 c33 h37
    rcases f (c 29) with c29|c29|c29
    rcases f (c 26) with c26|c26|c26
    exact X c26 c29 h66
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c13 h5
    exact X c7 c26 h27
    exact X c7 c33 h28
    exact X c25 c26 h64
    exact X c0 c29 h3
    exact X c29 c33 h71
    exact X c16 c27 h48
    exact X c27 c28 h67
    exact X c10 c15 h34
    exact X c36 c38 h75
    exact X c25 c36 h65
    exact X c32 c38 h74
    exact X c15 c32 h46
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c5 c11 h20
    exact X c3 c38 h14
    exact X c3 c25 h13
    rcases f (c 29) with c29|c29|c29
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    exact X c3 c38 h14
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 32) with c32|c32|c32
    rcases f (c 15) with c15|c15|c15
    exact X c15 c32 h46
    exact X c10 c15 h34
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 5) with c5|c5|c5
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c8 c15 h29
    exact X c5 c11 h20
    exact X c0 c5 h0
    exact X c11 c15 h39
    exact X c32 c38 h74
    exact X c28 c32 h69
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c33 h28
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c36 c2 g
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 17) with c17|c17|c17
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c1 c18 h7
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    exact X c7 c33 h28
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c36 c2 g
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c10 c33 h37
    rcases f (c 26) with c26|c26|c26
    exact X c26 c29 h66
    exact X c25 c26 h64
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 5) with c5|c5|c5
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c11 c15 h39
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c8 c15 h29
    exact X c5 c11 h20
    exact X c0 c5 h0
    exact X c11 c13 h38
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 7) with c7|c7|c7
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c11 c13 h38
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 17) with c17|c17|c17
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 2) with c2|c2|c2
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c11 c15 h39
    exact X c7 c13 h25
    exact X c7 c26 h27
    exact X c1 c13 h5
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c11 c13 h38
    rcases f (c 17) with c17|c17|c17
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 2) with c2|c2|c2
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c10 c13 h33
    exact X c7 c33 h28
    exact X c7 c26 h27
    exact X c10 c33 h37
    exact X c0 c25 h2
    exact X c16 c29 h49
    exact X c0 c29 h3
    exact X c9 c16 h32
    rcases f (c 0) with c0|c0|c0
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c16 c29 h49
    rcases f (c 25) with c25|c25|c25
    exact X c0 c25 h2
    rcases f (c 26) with c26|c26|c26
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    rcases f (c 11) with c11|c11|c11
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c17 c23 h51
    exact X c7 c18 h26
    exact X c11 c13 h38
    exact X c9 c11 h31
    exact X c1 c13 h5
    exact X c1 c9 h4
    exact X c7 c13 h25
    exact X c29 c33 h71
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c13 h25
    rcases f (c 11) with c11|c11|c11
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c17 c23 h51
    exact X c7 c18 h26
    exact X c10 c15 h34
    exact X c11 c13 h38
    exact X c9 c11 h31
    exact X c10 c13 h33
    rcases f (c 13) with c13|c13|c13
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    exact X c5 c11 h20
    rcases f (c 15) with c15|c15|c15
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c11 c15 h39
    exact X c10 c15 h34
    exact X c9 c11 h31
    exact X c1 c13 h5
    exact X c10 c13 h33
    exact X c1 c9 h4
    exact X c25 c26 h64
    exact X c26 c29 h66
    rcases f (c 3) with c3|c3|c3
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c18 c23 h52
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c25 c26 h64
    exact X c7 c33 h28
    exact X c7 c18 h26
    exact X c2 c18 h8
    exact X c17 c23 h51
    exact X c17 c20 h50
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c25 c26 h64
    exact X c2 c18 h8
    exact X c7 c33 h28
    exact X c7 c13 h25
    exact X c1 c9 h4
    exact X c29 c33 h71
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 32) with c32|c32|c32
    exact X c28 c32 h69
    exact X c32 c38 h74
    rcases f (c 15) with c15|c15|c15
    rcases f (c 11) with c11|c11|c11
    exact X c11 c15 h39
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    exact X c5 c11 h20
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c9 c11 h31
    exact X c10 c15 h34
    exact X c15 c32 h46
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c10 c25 h35
    exact X c36 c38 h75
    exact X c25 c36 h65
    exact X c3 c38 h14
    exact X c3 c25 h13
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    exact X c3 c38 h14
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    exact X c32 c38 h74
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    exact X c10 c15 h34
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 33) with c33|c33|c33
    rcases f (c 29) with c29|c29|c29
    exact X c29 c33 h71
    exact X c0 c29 h3
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c1 c9 h4
    exact X c10 c13 h33
    exact X c7 c13 h25
    exact X c2 c26 h10
    exact X c36 c2 g
    exact X c26 c29 h66
    exact X c10 c33 h37
    exact X c27 c33 h68
    exact X c20 c27 h56
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c18 c23 h52
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c26 h27
    exact X c36 c2 g
    exact X c1 c9 h4
    exact X c11 c13 h38
    exact X c10 c13 h33
    exact X c11 c15 h39
    exact X c8 c15 h29
    exact X c9 c11 h31
    exact X c0 c5 h0
    exact X c3 c5 h12
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    rcases f (c 5) with c5|c5|c5
    exact X c3 c5 h12
    exact X c0 c5 h0
    rcases f (c 8) with c8|c8|c8
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c18 c23 h52
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c7 c13 h25
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c18 h26
    exact X c2 c26 h10
    exact X c25 c26 h64
    exact X c2 c18 h8
    exact X c17 c23 h51
    exact X c17 c20 h50
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c13 h25
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c7 c13 h25
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c9 h4
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    exact X c10 c15 h34
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    rcases f (c 33) with c33|c33|c33
    exact X c27 c33 h68
    exact X c10 c33 h37
    rcases f (c 29) with c29|c29|c29
    rcases f (c 26) with c26|c26|c26
    exact X c26 c29 h66
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    exact X c10 c13 h33
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c17 c23 h51
    exact X c1 c18 h7
    exact X c1 c9 h4
    exact X c2 c18 h8
    exact X c7 c26 h27
    exact X c7 c33 h28
    exact X c25 c26 h64
    exact X c0 c29 h3
    exact X c29 c33 h71
    exact X c16 c27 h48
    exact X c27 c28 h67
    exact X c32 c38 h74
    exact X c15 c32 h46
    exact X c10 c25 h35
    exact X c36 c38 h75
    exact X c25 c36 h65
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c3 c38 h14
    exact X c3 c25 h13
    exact X c0 c9 h1
    rcases f (c 9) with c9|c9|c9
    rcases f (c 0) with c0|c0|c0
    exact X c0 c9 h1
    rcases f (c 29) with c29|c29|c29
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    exact X c3 c38 h14
    rcases f (c 5) with c5|c5|c5
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 15) with c15|c15|c15
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c16 c27 h48
    exact X c10 c28 h36
    exact X c28 c32 h69
    exact X c10 c15 h34
    exact X c8 c15 h29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c33 h28
    rcases f (c 17) with c17|c17|c17
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c36 c2 g
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c1 c17 h6
    exact X c16 c17 h47
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c1 c18 h7
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    exact X c7 c33 h28
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c36 c2 g
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c10 c33 h37
    exact X c0 c5 h0
    exact X c3 c5 h12
    exact X c0 c25 h2
    rcases f (c 26) with c26|c26|c26
    exact X c26 c29 h66
    rcases f (c 3) with c3|c3|c3
    rcases f (c 5) with c5|c5|c5
    exact X c3 c5 h12
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 8) with c8|c8|c8
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    exact X c11 c15 h39
    rcases f (c 32) with c32|c32|c32
    rcases f (c 36) with c36|c36|c36
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    rcases f (c 10) with c10|c10|c10
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c11 c13 h38
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c7 c26 h27
    exact X c7 c13 h25
    exact X c1 c13 h5
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    exact X c10 c28 h36
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c13 h5
    exact X c7 c26 h27
    exact X c7 c33 h28
    exact X c10 c15 h34
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c36 c38 h75
    exact X c25 c36 h65
    exact X c32 c38 h74
    exact X c15 c32 h46
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c5 c11 h20
    exact X c3 c38 h14
    exact X c3 c25 h13
    exact X c25 c26 h64
    exact X c0 c29 h3
    exact X c16 c29 h49
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    exact X c3 c38 h14
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    rcases f (c 5) with c5|c5|c5
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c16 c27 h48
    exact X c10 c28 h36
    exact X c28 c32 h69
    exact X c10 c15 h34
    exact X c8 c15 h29
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 15) with c15|c15|c15
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c7 c26 h27
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c5 c8 h19
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c16 c27 h48
    exact X c10 c28 h36
    exact X c28 c32 h69
    exact X c10 c15 h34
    exact X c11 c15 h39
    exact X c7 c18 h26
    exact X c1 c13 h5
    exact X c11 c13 h38
    exact X c0 c5 h0
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    rcases f (c 5) with c5|c5|c5
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c16 c27 h48
    exact X c10 c28 h36
    exact X c28 c32 h69
    exact X c10 c15 h34
    exact X c8 c15 h29
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 15) with c15|c15|c15
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c5 c8 h19
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c16 c27 h48
    exact X c10 c28 h36
    exact X c28 c32 h69
    exact X c10 c15 h34
    exact X c11 c15 h39
    exact X c7 c26 h27
    exact X c1 c13 h5
    exact X c11 c13 h38
    exact X c0 c5 h0
    exact X c36 c2 g
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 13) with c13|c13|c13
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c1 c18 h7
    rcases f (c 18) with c18|c18|c18
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 5) with c5|c5|c5
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c16 c27 h48
    exact X c10 c28 h36
    exact X c28 c32 h69
    exact X c10 c15 h34
    exact X c8 c15 h29
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c5 c11 h20
    rcases f (c 15) with c15|c15|c15
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c5 c8 h19
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c16 c27 h48
    exact X c10 c28 h36
    exact X c28 c32 h69
    exact X c10 c15 h34
    exact X c11 c15 h39
    exact X c0 c5 h0
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c36 c2 g
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 17) with c17|c17|c17
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c7 c26 h27
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c18 c23 h52
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c7 c26 h27
    exact X c36 c2 g
    exact X c1 c17 h6
    exact X c16 c17 h47
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c1 c18 h7
    rcases f (c 18) with c18|c18|c18
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    rcases f (c 13) with c13|c13|c13
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c7 c13 h25
    exact X c1 c13 h5
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c36 c2 g
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 5) with c5|c5|c5
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c11 c15 h39
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c8 c15 h29
    exact X c5 c11 h20
    exact X c0 c5 h0
    exact X c11 c13 h38
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c11 c13 h38
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 5) with c5|c5|c5
    rcases f (c 3) with c3|c3|c3
    exact X c3 c5 h12
    exact X c3 c25 h13
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c15 h29
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c0 c5 h0
    exact X c11 c15 h39
    exact X c1 c13 h5
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 17) with c17|c17|c17
    rcases f (c 5) with c5|c5|c5
    rcases f (c 3) with c3|c3|c3
    exact X c3 c5 h12
    exact X c3 c25 h13
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c10 c33 h37
    rcases f (c 18) with c18|c18|c18
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c5 c11 h20
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c10 c33 h37
    rcases f (c 18) with c18|c18|c18
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c0 c5 h0
    exact X c1 c17 h6
    exact X c16 c17 h47
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 5) with c5|c5|c5
    rcases f (c 3) with c3|c3|c3
    exact X c3 c5 h12
    exact X c3 c25 h13
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    exact X c32 c38 h74
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c11 c15 h39
    exact X c8 c15 h29
    exact X c11 c13 h38
    exact X c1 c13 h5
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c1 c13 h5
    exact X c0 c5 h0
    exact X c0 c25 h2
    rcases f (c 0) with c0|c0|c0
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 25) with c25|c25|c25
    exact X c0 c25 h2
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c17 c20 h50
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c17 c23 h51
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c7 c33 h28
    exact X c18 c23 h52
    exact X c16 c17 h47
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c7 c13 h25
    exact X c7 c33 h28
    exact X c1 c13 h5
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c10 c33 h37
    rcases f (c 26) with c26|c26|c26
    rcases f (c 3) with c3|c3|c3
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c7 c13 h25
    rcases f (c 1) with c1|c1|c1
    rcases f (c 11) with c11|c11|c11
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c18 c23 h52
    exact X c16 c17 h47
    exact X c9 c11 h31
    exact X c11 c13 h38
    exact X c1 c9 h4
    exact X c1 c13 h5
    exact X c7 c33 h28
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 11) with c11|c11|c11
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c10 c15 h34
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c18 c23 h52
    exact X c16 c17 h47
    exact X c9 c11 h31
    exact X c11 c13 h38
    exact X c7 c13 h25
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    exact X c9 c11 h31
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 15) with c15|c15|c15
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c5 c8 h19
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c16 c27 h48
    exact X c10 c28 h36
    exact X c28 c32 h69
    exact X c10 c15 h34
    exact X c11 c15 h39
    exact X c5 c11 h20
    exact X c10 c13 h33
    exact X c1 c13 h5
    exact X c10 c25 h35
    exact X c36 c38 h75
    exact X c25 c36 h65
    exact X c3 c38 h14
    exact X c3 c25 h13
    exact X c26 c29 h66
    exact X c25 c26 h64
    exact X c16 c29 h49
    exact X c0 c9 h1
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    exact X c3 c38 h14
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 11) with c11|c11|c11
    rcases f (c 5) with c5|c5|c5
    exact X c5 c11 h20
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c10 c15 h34
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c17 c20 h50
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c17 c23 h51
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c36 c2 g
    exact X c18 c23 h52
    exact X c16 c17 h47
    exact X c0 c5 h0
    exact X c9 c11 h31
    exact X c11 c13 h38
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    exact X c9 c11 h31
    rcases f (c 15) with c15|c15|c15
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c8 c38 h30
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c16 c27 h48
    exact X c10 c28 h36
    exact X c28 c32 h69
    exact X c10 c15 h34
    exact X c11 c15 h39
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c17 c20 h50
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c17 c23 h51
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c36 c2 g
    exact X c18 c23 h52
    exact X c16 c17 h47
    exact X c10 c13 h33
    exact X c1 c9 h4
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c1 c18 h7
    rcases f (c 18) with c18|c18|c18
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    rcases f (c 13) with c13|c13|c13
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    exact X c9 c11 h31
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c7 c13 h25
    exact X c1 c13 h5
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c36 c2 g
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c17 c20 h50
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c17 c23 h51
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 24) with c24|c24|c24
    rcases f (c 2) with c2|c2|c2
    exact X c2 c24 h9
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c18 h26
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c7 c13 h25
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c18 c23 h52
    exact X c16 c17 h47
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 3) with c3|c3|c3
    exact X c3 c5 h12
    exact X c3 c25 h13
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c15 h29
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c11 c15 h39
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c0 c5 h0
    exact X c1 c13 h5
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c17 c20 h50
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c17 c23 h51
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 24) with c24|c24|c24
    rcases f (c 2) with c2|c2|c2
    exact X c2 c24 h9
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c13 h25
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c18 c23 h52
    exact X c16 c17 h47
    exact X c10 c13 h33
    exact X c1 c9 h4
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 3) with c3|c3|c3
    exact X c3 c5 h12
    exact X c3 c25 h13
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    rcases f (c 13) with c13|c13|c13
    exact X c11 c13 h38
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c10 c15 h34
    exact X c1 c13 h5
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c7 c26 h27
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c20 c37 h57
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c1 c13 h5
    exact X c0 c5 h0
    exact X c0 c25 h2
    exact X c9 c16 h32
    exact X c6 c38 h24
    rcases f (c 16) with c16|c16|c16
    rcases f (c 9) with c9|c9|c9
    exact X c9 c16 h32
    rcases f (c 0) with c0|c0|c0
    rcases f (c 25) with c25|c25|c25
    exact X c0 c25 h2
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c26 c29 h66
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c7 c18 h26
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c26 c29 h66
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c7 c13 h25
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c26 c29 h66
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c7 c18 h26
    exact X c11 c15 h39
    exact X c11 c13 h38
    rcases f (c 11) with c11|c11|c11
    rcases f (c 3) with c3|c3|c3
    rcases f (c 8) with c8|c8|c8
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c26 c29 h66
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c7 c18 h26
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c26 c29 h66
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c7 c13 h25
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c3 c25 h13
    exact X c3 c5 h12
    exact X c9 c11 h31
    exact X c5 c11 h20
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 20) with c20|c20|c20
    rcases f (c 23) with c23|c23|c23
    rcases f (c 18) with c18|c18|c18
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c27 c33 h68
    exact X c26 c29 h66
    exact X c7 c13 h25
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c2 c24 h9
    exact X c1 c18 h7
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c17 c20 h50
    exact X c6 c20 h22
    exact X c1 c17 h6
    exact X c1 c13 h5
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c26 c29 h66
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c7 c18 h26
    rcases f (c 11) with c11|c11|c11
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 3) with c3|c3|c3
    rcases f (c 8) with c8|c8|c8
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c26 c29 h66
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c7 c18 h26
    exact X c8 c15 h29
    exact X c5 c8 h19
    exact X c3 c25 h13
    exact X c3 c5 h12
    exact X c10 c15 h34
    exact X c9 c11 h31
    exact X c5 c11 h20
    exact X c10 c13 h33
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 20) with c20|c20|c20
    rcases f (c 23) with c23|c23|c23
    rcases f (c 18) with c18|c18|c18
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c26 c29 h66
    exact X c1 c13 h5
    exact X c7 c18 h26
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c2 c24 h9
    exact X c1 c18 h7
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c17 c20 h50
    exact X c6 c20 h22
    exact X c1 c17 h6
    rcases f (c 3) with c3|c3|c3
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c7 c13 h25
    rcases f (c 11) with c11|c11|c11
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c9 c11 h31
    exact X c11 c13 h38
    exact X c7 c18 h26
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c2 c18 h8
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 20) with c20|c20|c20
    rcases f (c 23) with c23|c23|c23
    rcases f (c 18) with c18|c18|c18
    exact X c18 c23 h52
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c1 c18 h7
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c17 c20 h50
    exact X c6 c20 h22
    exact X c1 c17 h6
    exact X c1 c13 h5
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 11) with c11|c11|c11
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c10 c15 h34
    rcases f (c 8) with c8|c8|c8
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c28 h67
    exact X c32 c38 h74
    exact X c15 c32 h46
    exact X c8 c38 h30
    exact X c8 c15 h29
    exact X c9 c11 h31
    exact X c11 c13 h38
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    exact X c9 c11 h31
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 15) with c15|c15|c15
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 20) with c20|c20|c20
    rcases f (c 23) with c23|c23|c23
    rcases f (c 18) with c18|c18|c18
    exact X c18 c23 h52
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c1 c18 h7
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c17 c20 h50
    exact X c6 c20 h22
    exact X c1 c17 h6
    exact X c10 c15 h34
    exact X c11 c15 h39
    exact X c5 c11 h20
    exact X c10 c13 h33
    exact X c1 c13 h5
    exact X c10 c25 h35
    exact X c36 c38 h75
    exact X c25 c36 h65
    exact X c3 c38 h14
    exact X c3 c25 h13
    exact X c0 c9 h1
    rcases f (c 29) with c29|c29|c29
    exact X c16 c29 h49
    rcases f (c 25) with c25|c25|c25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c26 c29 h66
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    exact X c3 c38 h14
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 11) with c11|c11|c11
    rcases f (c 5) with c5|c5|c5
    exact X c5 c11 h20
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c10 c15 h34
    rcases f (c 8) with c8|c8|c8
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c28 h67
    exact X c32 c38 h74
    exact X c15 c32 h46
    exact X c5 c8 h19
    exact X c8 c15 h29
    exact X c0 c5 h0
    exact X c9 c11 h31
    exact X c11 c13 h38
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    exact X c9 c11 h31
    rcases f (c 15) with c15|c15|c15
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c1 c17 h6
    exact X c10 c15 h34
    exact X c11 c15 h39
    exact X c7 c26 h27
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 33) with c33|c33|c33
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    exact X c1 c9 h4
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    exact X c9 c11 h31
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c1 c17 h6
    exact X c7 c13 h25
    exact X c10 c13 h33
    exact X c7 c26 h27
    exact X c29 c33 h71
    exact X c10 c33 h37
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c7 c18 h26
    exact X c10 c13 h33
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 20) with c20|c20|c20
    rcases f (c 23) with c23|c23|c23
    rcases f (c 18) with c18|c18|c18
    exact X c18 c23 h52
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c1 c18 h7
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c17 c20 h50
    exact X c6 c20 h22
    exact X c1 c17 h6
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c0 c25 h2
    exact X c0 c29 h3
    rcases f (c 0) with c0|c0|c0
    rcases f (c 25) with c25|c25|c25
    exact X c0 c25 h2
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c26 c29 h66
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c7 c18 h26
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c26 c29 h66
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c7 c13 h25
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 3) with c3|c3|c3
    rcases f (c 8) with c8|c8|c8
    rcases f (c 11) with c11|c11|c11
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c26 c29 h66
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c7 c18 h26
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c26 c29 h66
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c7 c13 h25
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c11 c13 h38
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    exact X c11 c15 h39
    rcases f (c 32) with c32|c32|c32
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c26 c29 h66
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c7 c13 h25
    exact X c32 c38 h74
    exact X c15 c32 h46
    exact X c5 c11 h20
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c3 c25 h13
    exact X c3 c5 h12
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c7 c13 h25
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 3) with c3|c3|c3
    rcases f (c 8) with c8|c8|c8
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c7 c13 h25
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c3 c25 h13
    exact X c3 c5 h12
    exact X c1 c9 h4
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c26 c29 h66
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c7 c18 h26
    rcases f (c 3) with c3|c3|c3
    rcases f (c 8) with c8|c8|c8
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c26 c29 h66
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c2 c18 h8
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c7 c18 h26
    exact X c8 c15 h29
    exact X c5 c8 h19
    exact X c3 c25 h13
    exact X c3 c5 h12
    exact X c10 c15 h34
    exact X c11 c13 h38
    exact X c9 c11 h31
    exact X c10 c13 h33
    rcases f (c 13) with c13|c13|c13
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    exact X c5 c11 h20
    rcases f (c 15) with c15|c15|c15
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c11 c15 h39
    exact X c10 c15 h34
    exact X c9 c11 h31
    exact X c1 c13 h5
    exact X c10 c13 h33
    exact X c1 c9 h4
    rcases f (c 3) with c3|c3|c3
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c7 c13 h25
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c7 c18 h26
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c2 c18 h8
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c7 c13 h25
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c33 h68
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c6 c23 h23
    exact X c7 c13 h25
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c9 h4
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c10 c15 h34
    rcases f (c 8) with c8|c8|c8
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c28 h67
    exact X c32 c38 h74
    exact X c15 c32 h46
    exact X c5 c8 h19
    exact X c8 c15 h29
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 8) with c8|c8|c8
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    exact X c10 c15 h34
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c28 h67
    exact X c32 c38 h74
    exact X c15 c32 h46
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c7 c13 h25
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c7 c18 h26
    exact X c7 c13 h25
    exact X c2 c18 h8
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    rcases f (c 13) with c13|c13|c13
    exact X c11 c13 h38
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c10 c15 h34
    rcases f (c 8) with c8|c8|c8
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c28 h67
    exact X c32 c38 h74
    exact X c15 c32 h46
    exact X c5 c8 h19
    exact X c8 c15 h29
    exact X c7 c13 h25
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 8) with c8|c8|c8
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    exact X c10 c15 h34
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c28 h67
    exact X c32 c38 h74
    exact X c15 c32 h46
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    rcases f (c 13) with c13|c13|c13
    exact X c11 c13 h38
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c10 c15 h34
    rcases f (c 26) with c26|c26|c26
    rcases f (c 8) with c8|c8|c8
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c28 h67
    exact X c32 c38 h74
    exact X c15 c32 h46
    exact X c5 c8 h19
    exact X c8 c15 h29
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c7 c13 h25
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 8) with c8|c8|c8
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    exact X c10 c15 h34
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c28 h67
    exact X c32 c38 h74
    exact X c15 c32 h46
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c9 h4
    exact X c10 c25 h35
    exact X c36 c38 h75
    exact X c25 c36 h65
    exact X c3 c38 h14
    exact X c3 c25 h13
    rcases f (c 29) with c29|c29|c29
    exact X c16 c29 h49
    exact X c0 c29 h3
    rcases f (c 25) with c25|c25|c25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    exact X c3 c38 h14
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    exact X c32 c38 h74
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    exact X c36 c38 h75
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c24 c38 h63
    rcases f (c 10) with c10|c10|c10
    exact X c10 c15 h34
    rcases f (c 28) with c28|c28|c28
    rcases f (c 33) with c33|c33|c33
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c1 c9 h4
    exact X c10 c13 h33
    exact X c7 c13 h25
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c1 c9 h4
    exact X c11 c13 h38
    exact X c10 c13 h33
    exact X c2 c26 h10
    exact X c36 c2 g
    exact X c11 c15 h39
    exact X c8 c15 h29
    exact X c9 c11 h31
    exact X c0 c5 h0
    exact X c3 c5 h12
    exact X c26 c29 h66
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    rcases f (c 5) with c5|c5|c5
    exact X c3 c5 h12
    exact X c0 c5 h0
    rcases f (c 8) with c8|c8|c8
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 1) with c1|c1|c1
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c25 c26 h64
    exact X c7 c33 h28
    exact X c7 c18 h26
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c2 c18 h8
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c25 c26 h64
    exact X c2 c18 h8
    exact X c7 c33 h28
    exact X c7 c13 h25
    exact X c1 c9 h4
    exact X c27 c28 h67
    exact X c29 c33 h71
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    exact X c10 c15 h34
    rcases f (c 33) with c33|c33|c33
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c28 c37 h70
    exact X c20 c27 h56
    exact X c6 c20 h22
    exact X c27 c28 h67
    exact X c32 c38 h74
    exact X c15 c32 h46
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c10 c25 h35
    exact X c36 c38 h75
    exact X c25 c36 h65
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c3 c38 h14
    exact X c3 c25 h13
    exact X c0 c9 h1
    rcases f (c 9) with c9|c9|c9
    rcases f (c 0) with c0|c0|c0
    exact X c0 c9 h1
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    exact X c3 c38 h14
    rcases f (c 5) with c5|c5|c5
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    exact X c32 c38 h74
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    exact X c16 c27 h48
    rcases f (c 33) with c33|c33|c33
    rcases f (c 29) with c29|c29|c29
    exact X c29 c33 h71
    exact X c0 c29 h3
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    exact X c1 c18 h7
    rcases f (c 17) with c17|c17|c17
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c7 c18 h26
    exact X c10 c13 h33
    exact X c7 c13 h25
    exact X c2 c26 h10
    exact X c36 c2 g
    exact X c26 c29 h66
    exact X c10 c33 h37
    exact X c27 c33 h68
    exact X c10 c28 h36
    exact X c28 c32 h69
    exact X c10 c15 h34
    exact X c8 c15 h29
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c26 h27
    exact X c36 c2 g
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 17) with c17|c17|c17
    rcases f (c 20) with c20|c20|c20
    exact X c17 c20 h50
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    rcases f (c 13) with c13|c13|c13
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c13 h25
    exact X c1 c13 h5
    exact X c7 c26 h27
    exact X c36 c2 g
    exact X c18 c23 h52
    exact X c1 c18 h7
    exact X c6 c23 h23
    exact X c6 c20 h22
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c0 c5 h0
    exact X c3 c5 h12
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    rcases f (c 5) with c5|c5|c5
    exact X c3 c5 h12
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 8) with c8|c8|c8
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    exact X c11 c15 h39
    rcases f (c 32) with c32|c32|c32
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c11 c13 h38
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c13 h25
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c6 c23 h23
    exact X c7 c13 h25
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c13 h5
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 33) with c33|c33|c33
    exact X c27 c33 h68
    exact X c10 c33 h37
    rcases f (c 29) with c29|c29|c29
    rcases f (c 26) with c26|c26|c26
    exact X c26 c29 h66
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c13 h5
    exact X c7 c26 h27
    exact X c7 c33 h28
    exact X c25 c26 h64
    exact X c0 c29 h3
    exact X c29 c33 h71
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c28 h67
    exact X c10 c15 h34
    exact X c36 c38 h75
    exact X c25 c36 h65
    exact X c32 c38 h74
    exact X c15 c32 h46
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c5 c11 h20
    exact X c3 c38 h14
    exact X c3 c25 h13
    rcases f (c 29) with c29|c29|c29
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    exact X c3 c38 h14
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 32) with c32|c32|c32
    rcases f (c 15) with c15|c15|c15
    exact X c15 c32 h46
    exact X c10 c15 h34
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 5) with c5|c5|c5
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c8 c15 h29
    exact X c5 c11 h20
    exact X c0 c5 h0
    exact X c11 c15 h39
    exact X c32 c38 h74
    exact X c28 c32 h69
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c33 h28
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c36 c2 g
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 17) with c17|c17|c17
    rcases f (c 20) with c20|c20|c20
    exact X c17 c20 h50
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    exact X c7 c33 h28
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c36 c2 g
    exact X c18 c23 h52
    exact X c1 c18 h7
    exact X c6 c23 h23
    exact X c6 c20 h22
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c10 c33 h37
    rcases f (c 26) with c26|c26|c26
    exact X c26 c29 h66
    exact X c25 c26 h64
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 5) with c5|c5|c5
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c11 c15 h39
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c8 c15 h29
    exact X c5 c11 h20
    exact X c0 c5 h0
    exact X c11 c13 h38
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 7) with c7|c7|c7
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c11 c13 h38
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 17) with c17|c17|c17
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c11 c15 h39
    exact X c7 c13 h25
    exact X c7 c26 h27
    exact X c1 c13 h5
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c11 c13 h38
    rcases f (c 17) with c17|c17|c17
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c10 c13 h33
    exact X c7 c33 h28
    exact X c7 c26 h27
    exact X c10 c33 h37
    exact X c0 c25 h2
    exact X c16 c29 h49
    exact X c0 c29 h3
    exact X c9 c16 h32
    rcases f (c 0) with c0|c0|c0
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c16 c29 h49
    rcases f (c 25) with c25|c25|c25
    exact X c0 c25 h2
    rcases f (c 26) with c26|c26|c26
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    rcases f (c 11) with c11|c11|c11
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c2 c18 h8
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c7 c18 h26
    exact X c11 c13 h38
    exact X c9 c11 h31
    exact X c1 c13 h5
    exact X c1 c9 h4
    exact X c7 c13 h25
    exact X c29 c33 h71
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c13 h25
    rcases f (c 11) with c11|c11|c11
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    exact X c2 c18 h8
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c7 c18 h26
    exact X c10 c15 h34
    exact X c11 c13 h38
    exact X c9 c11 h31
    exact X c10 c13 h33
    rcases f (c 13) with c13|c13|c13
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    exact X c5 c11 h20
    rcases f (c 15) with c15|c15|c15
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c11 c15 h39
    exact X c10 c15 h34
    exact X c9 c11 h31
    exact X c1 c13 h5
    exact X c10 c13 h33
    exact X c1 c9 h4
    exact X c25 c26 h64
    exact X c26 c29 h66
    rcases f (c 3) with c3|c3|c3
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c25 c26 h64
    exact X c7 c33 h28
    exact X c7 c18 h26
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c2 c18 h8
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c25 c26 h64
    exact X c2 c18 h8
    exact X c7 c33 h28
    exact X c7 c13 h25
    exact X c1 c9 h4
    exact X c29 c33 h71
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 28) with c28|c28|c28
    rcases f (c 32) with c32|c32|c32
    exact X c28 c32 h69
    exact X c32 c38 h74
    rcases f (c 15) with c15|c15|c15
    rcases f (c 11) with c11|c11|c11
    exact X c11 c15 h39
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    exact X c5 c11 h20
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c9 c11 h31
    exact X c10 c15 h34
    exact X c15 c32 h46
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c10 c25 h35
    exact X c36 c38 h75
    exact X c25 c36 h65
    exact X c3 c38 h14
    exact X c3 c25 h13
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    exact X c3 c38 h14
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c38 h30
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    exact X c32 c38 h74
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    exact X c36 c38 h75
    rcases f (c 10) with c10|c10|c10
    exact X c10 c15 h34
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    exact X c16 c27 h48
    rcases f (c 33) with c33|c33|c33
    rcases f (c 29) with c29|c29|c29
    exact X c29 c33 h71
    exact X c0 c29 h3
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c1 c9 h4
    exact X c10 c13 h33
    exact X c7 c13 h25
    exact X c2 c26 h10
    exact X c36 c2 g
    exact X c26 c29 h66
    exact X c10 c33 h37
    exact X c27 c33 h68
    exact X c10 c28 h36
    exact X c28 c32 h69
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c0 c29 h3
    exact X c26 c29 h66
    exact X c7 c26 h27
    exact X c36 c2 g
    exact X c1 c9 h4
    exact X c11 c13 h38
    exact X c10 c13 h33
    exact X c11 c15 h39
    exact X c8 c15 h29
    exact X c9 c11 h31
    exact X c0 c5 h0
    exact X c3 c5 h12
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    rcases f (c 5) with c5|c5|c5
    exact X c3 c5 h12
    exact X c0 c5 h0
    rcases f (c 8) with c8|c8|c8
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c7 c13 h25
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c18 h26
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c2 c18 h8
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c13 h25
    exact X c2 c26 h10
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c6 c23 h23
    exact X c7 c13 h25
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c9 h4
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    exact X c10 c15 h34
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    exact X c10 c28 h36
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    rcases f (c 33) with c33|c33|c33
    exact X c27 c33 h68
    exact X c10 c33 h37
    rcases f (c 29) with c29|c29|c29
    rcases f (c 26) with c26|c26|c26
    exact X c26 c29 h66
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    exact X c10 c13 h33
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c24 h9
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c1 c18 h7
    exact X c1 c9 h4
    exact X c2 c18 h8
    exact X c7 c26 h27
    exact X c7 c33 h28
    exact X c25 c26 h64
    exact X c0 c29 h3
    exact X c29 c33 h71
    exact X c6 c20 h22
    exact X c16 c27 h48
    exact X c27 c28 h67
    exact X c32 c38 h74
    exact X c15 c32 h46
    exact X c10 c25 h35
    exact X c36 c38 h75
    exact X c25 c36 h65
    exact X c8 c38 h30
    exact X c5 c8 h19
    exact X c3 c38 h14
    exact X c3 c25 h13
    exact X c0 c9 h1
    exact X c6 c16 h21
    rcases f (c 6) with c6|c6|c6
    rcases f (c 16) with c16|c16|c16
    exact X c6 c16 h21
    rcases f (c 9) with c9|c9|c9
    rcases f (c 0) with c0|c0|c0
    exact X c0 c9 h1
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c18 c23 h52
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c1 c13 h5
    exact X c7 c13 h25
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 13) with c13|c13|c13
    rcases f (c 17) with c17|c17|c17
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c7 c26 h27
    exact X c1 c18 h7
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c2 c26 h10
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c18 c23 h52
    exact X c7 c18 h26
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 5) with c5|c5|c5
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c20 c27 h56
    exact X c28 c32 h69
    exact X c10 c28 h36
    exact X c32 c38 h74
    exact X c8 c15 h29
    exact X c10 c15 h34
    exact X c8 c38 h30
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 15) with c15|c15|c15
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c20 c27 h56
    exact X c28 c32 h69
    exact X c10 c28 h36
    exact X c32 c38 h74
    exact X c5 c8 h19
    exact X c11 c15 h39
    exact X c10 c15 h34
    exact X c5 c11 h20
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 17) with c17|c17|c17
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    rcases f (c 5) with c5|c5|c5
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c20 c27 h56
    exact X c28 c32 h69
    exact X c10 c28 h36
    exact X c32 c38 h74
    exact X c8 c15 h29
    exact X c10 c15 h34
    exact X c8 c38 h30
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c18 h26
    rcases f (c 15) with c15|c15|c15
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c20 c27 h56
    exact X c28 c32 h69
    exact X c10 c28 h36
    exact X c32 c38 h74
    exact X c5 c8 h19
    exact X c7 c26 h27
    exact X c11 c15 h39
    exact X c10 c15 h34
    exact X c11 c13 h38
    exact X c1 c13 h5
    exact X c5 c11 h20
    exact X c23 c24 h62
    exact X c1 c18 h7
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 5) with c5|c5|c5
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c20 c27 h56
    exact X c28 c32 h69
    exact X c10 c28 h36
    exact X c32 c38 h74
    exact X c8 c15 h29
    exact X c10 c15 h34
    exact X c8 c38 h30
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 15) with c15|c15|c15
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c20 c27 h56
    exact X c28 c32 h69
    exact X c10 c28 h36
    exact X c32 c38 h74
    exact X c5 c8 h19
    exact X c11 c15 h39
    exact X c10 c15 h34
    exact X c11 c13 h38
    exact X c1 c13 h5
    exact X c5 c11 h20
    exact X c2 c26 h10
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c36 c38 h75
    exact X c3 c38 h14
    exact X c0 c25 h2
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c11 c15 h39
    rcases f (c 5) with c5|c5|c5
    rcases f (c 3) with c3|c3|c3
    exact X c3 c5 h12
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c26 h10
    exact X c2 c18 h8
    exact X c25 c26 h64
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c7 c13 h25
    exact X c8 c15 h29
    exact X c3 c25 h13
    exact X c0 c5 h0
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c26 h10
    exact X c2 c18 h8
    exact X c25 c26 h64
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c7 c13 h25
    exact X c11 c13 h38
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c11 c13 h38
    rcases f (c 5) with c5|c5|c5
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c15 h29
    exact X c8 c38 h30
    exact X c11 c15 h39
    exact X c0 c5 h0
    exact X c5 c11 h20
    exact X c1 c13 h5
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 5) with c5|c5|c5
    rcases f (c 3) with c3|c3|c3
    exact X c3 c5 h12
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c26 h10
    exact X c2 c18 h8
    exact X c25 c26 h64
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c7 c13 h25
    rcases f (c 13) with c13|c13|c13
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c32 c38 h74
    exact X c8 c15 h29
    exact X c11 c15 h39
    exact X c1 c13 h5
    exact X c11 c13 h38
    exact X c8 c38 h30
    exact X c3 c25 h13
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c26 h10
    exact X c2 c18 h8
    exact X c25 c26 h64
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c7 c13 h25
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    rcases f (c 17) with c17|c17|c17
    rcases f (c 5) with c5|c5|c5
    rcases f (c 3) with c3|c3|c3
    exact X c3 c5 h12
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c8 c38 h30
    exact X c3 c25 h13
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c5 c11 h20
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c10 c13 h33
    exact X c1 c13 h5
    exact X c10 c25 h35
    rcases f (c 29) with c29|c29|c29
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    rcases f (c 5) with c5|c5|c5
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    exact X c10 c28 h36
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c18 c23 h52
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c7 c33 h28
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 17) with c17|c17|c17
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c16 c17 h47
    exact X c1 c17 h6
    exact X c7 c33 h28
    exact X c10 c13 h33
    exact X c1 c13 h5
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 15) with c15|c15|c15
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c20 c27 h56
    exact X c28 c32 h69
    exact X c10 c28 h36
    exact X c32 c38 h74
    exact X c10 c33 h37
    exact X c8 c15 h29
    exact X c10 c15 h34
    exact X c36 c38 h75
    exact X c8 c38 h30
    exact X c3 c5 h12
    exact X c0 c5 h0
    exact X c3 c38 h14
    rcases f (c 26) with c26|c26|c26
    exact X c26 c29 h66
    exact X c25 c26 h64
    rcases f (c 3) with c3|c3|c3
    rcases f (c 5) with c5|c5|c5
    exact X c3 c5 h12
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c5 c11 h20
    rcases f (c 8) with c8|c8|c8
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    rcases f (c 36) with c36|c36|c36
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 24) with c24|c24|c24
    rcases f (c 10) with c10|c10|c10
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c7 c13 h25
    exact X c7 c26 h27
    exact X c11 c13 h38
    exact X c10 c15 h34
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    exact X c1 c13 h5
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c10 c13 h33
    exact X c7 c33 h28
    exact X c7 c26 h27
    exact X c10 c33 h37
    exact X c10 c28 h36
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c2 c26 h10
    exact X c25 c36 h65
    exact X c36 c38 h75
    exact X c15 c32 h46
    exact X c32 c38 h74
    exact X c11 c15 h39
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c0 c5 h0
    exact X c3 c25 h13
    exact X c3 c38 h14
    exact X c0 c25 h2
    exact X c16 c29 h49
    exact X c0 c29 h3
    exact X c9 c16 h32
    rcases f (c 0) with c0|c0|c0
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c16 c29 h49
    rcases f (c 25) with c25|c25|c25
    exact X c0 c25 h2
    rcases f (c 26) with c26|c26|c26
    rcases f (c 3) with c3|c3|c3
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    rcases f (c 11) with c11|c11|c11
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c17 c23 h51
    exact X c7 c18 h26
    exact X c11 c13 h38
    exact X c9 c11 h31
    exact X c1 c13 h5
    exact X c1 c9 h4
    exact X c7 c13 h25
    exact X c29 c33 h71
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c13 h25
    rcases f (c 11) with c11|c11|c11
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c17 c23 h51
    exact X c7 c18 h26
    exact X c10 c15 h34
    exact X c11 c13 h38
    exact X c9 c11 h31
    exact X c10 c13 h33
    rcases f (c 13) with c13|c13|c13
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    exact X c5 c11 h20
    rcases f (c 15) with c15|c15|c15
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c20 c27 h56
    exact X c28 c32 h69
    exact X c10 c28 h36
    exact X c32 c38 h74
    exact X c5 c8 h19
    exact X c11 c15 h39
    exact X c10 c15 h34
    exact X c9 c11 h31
    exact X c1 c13 h5
    exact X c10 c13 h33
    exact X c1 c9 h4
    exact X c25 c36 h65
    exact X c36 c38 h75
    exact X c3 c25 h13
    exact X c3 c38 h14
    exact X c25 c26 h64
    exact X c26 c29 h66
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c18 c23 h52
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c26 h10
    exact X c2 c18 h8
    exact X c25 c26 h64
    exact X c7 c33 h28
    exact X c7 c18 h26
    exact X c17 c23 h51
    exact X c17 c20 h50
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c26 h10
    exact X c2 c18 h8
    exact X c25 c26 h64
    exact X c18 c23 h52
    exact X c7 c33 h28
    exact X c7 c13 h25
    exact X c1 c9 h4
    exact X c29 c33 h71
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c10 c25 h35
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c18 c23 h52
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c36 c2 g
    exact X c2 c18 h8
    exact X c17 c23 h51
    exact X c17 c20 h50
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c18 c23 h52
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c9 c11 h31
    exact X c1 c13 h5
    exact X c7 c13 h25
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c9 h4
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    rcases f (c 5) with c5|c5|c5
    exact X c5 c11 h20
    exact X c0 c5 h0
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c18 c23 h52
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c36 c2 g
    exact X c2 c18 h8
    exact X c17 c23 h51
    exact X c17 c20 h50
    exact X c10 c15 h34
    exact X c11 c13 h38
    exact X c9 c11 h31
    exact X c10 c13 h33
    rcases f (c 13) with c13|c13|c13
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    rcases f (c 15) with c15|c15|c15
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c20 c27 h56
    exact X c28 c32 h69
    exact X c10 c28 h36
    exact X c32 c38 h74
    exact X c8 c38 h30
    exact X c11 c15 h39
    exact X c10 c15 h34
    exact X c9 c11 h31
    exact X c1 c13 h5
    exact X c10 c13 h33
    exact X c1 c9 h4
    exact X c36 c38 h75
    exact X c3 c38 h14
    exact X c0 c25 h2
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    rcases f (c 2) with c2|c2|c2
    exact X c2 c24 h9
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c7 c13 h25
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c18 h26
    exact X c2 c26 h10
    exact X c25 c26 h64
    exact X c2 c18 h8
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c17 c23 h51
    exact X c17 c20 h50
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c11 c15 h39
    rcases f (c 3) with c3|c3|c3
    exact X c3 c5 h12
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c26 h10
    exact X c2 c18 h8
    exact X c25 c26 h64
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c7 c13 h25
    exact X c8 c15 h29
    exact X c3 c25 h13
    exact X c9 c11 h31
    exact X c0 c5 h0
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c26 h10
    exact X c2 c18 h8
    exact X c25 c26 h64
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c7 c13 h25
    exact X c1 c9 h4
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c18 c23 h52
    rcases f (c 24) with c24|c24|c24
    rcases f (c 2) with c2|c2|c2
    exact X c2 c24 h9
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c13 h25
    exact X c2 c26 h10
    exact X c25 c26 h64
    exact X c2 c18 h8
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c17 c23 h51
    exact X c17 c20 h50
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    rcases f (c 3) with c3|c3|c3
    exact X c3 c5 h12
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c26 h10
    exact X c2 c18 h8
    exact X c25 c26 h64
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c7 c13 h25
    exact X c8 c38 h30
    exact X c3 c25 h13
    exact X c9 c11 h31
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    rcases f (c 13) with c13|c13|c13
    exact X c11 c13 h38
    exact X c1 c13 h5
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c10 c15 h34
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c26 h10
    exact X c2 c18 h8
    exact X c25 c26 h64
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c7 c13 h25
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c2 c26 h10
    exact X c2 c18 h8
    exact X c25 c26 h64
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    exact X c0 c29 h3
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    exact X c16 c27 h48
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    rcases f (c 37) with c37|c37|c37
    exact X c28 c37 h70
    exact X c20 c37 h57
    exact X c37 c38 h76
    exact X c10 c28 h36
    exact X c27 c28 h67
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c7 c13 h25
    exact X c5 c11 h20
    exact X c1 c9 h4
    exact X c10 c25 h35
    exact X c0 c9 h1
    rcases f (c 9) with c9|c9|c9
    rcases f (c 0) with c0|c0|c0
    exact X c0 c9 h1
    rcases f (c 29) with c29|c29|c29
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c18 c23 h52
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c7 c33 h28
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c7 c33 h28
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 32) with c32|c32|c32
    rcases f (c 15) with c15|c15|c15
    exact X c15 c32 h46
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c11 c15 h39
    rcases f (c 5) with c5|c5|c5
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c15 h29
    exact X c8 c38 h30
    exact X c0 c5 h0
    exact X c5 c11 h20
    exact X c10 c15 h34
    exact X c28 c32 h69
    exact X c32 c38 h74
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c10 c33 h37
    exact X c36 c38 h75
    exact X c3 c38 h14
    exact X c0 c25 h2
    rcases f (c 26) with c26|c26|c26
    exact X c26 c29 h66
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c11 c15 h39
    rcases f (c 17) with c17|c17|c17
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c18 c23 h52
    exact X c2 c26 h10
    exact X c2 c18 h8
    exact X c1 c17 h6
    exact X c16 c17 h47
    exact X c11 c13 h38
    exact X c7 c26 h27
    exact X c7 c13 h25
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c11 c13 h38
    rcases f (c 5) with c5|c5|c5
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c15 h29
    exact X c8 c38 h30
    exact X c11 c15 h39
    exact X c0 c5 h0
    exact X c5 c11 h20
    exact X c1 c13 h5
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 17) with c17|c17|c17
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c18 c23 h52
    exact X c2 c26 h10
    exact X c2 c18 h8
    exact X c1 c17 h6
    exact X c16 c17 h47
    exact X c11 c13 h38
    exact X c1 c13 h5
    exact X c7 c26 h27
    exact X c7 c33 h28
    exact X c10 c25 h35
    exact X c25 c26 h64
    exact X c0 c29 h3
    exact X c16 c29 h49
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    rcases f (c 5) with c5|c5|c5
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c18 c23 h52
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c1 c13 h5
    exact X c7 c13 h25
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c2 c18 h8
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 13) with c13|c13|c13
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    exact X c1 c18 h7
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c2 c26 h10
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 33) with c33|c33|c33
    rcases f (c 29) with c29|c29|c29
    exact X c29 c33 h71
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c26 c29 h66
    rcases f (c 2) with c2|c2|c2
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c7 c18 h26
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c24 c38 h63
    exact X c18 c23 h52
    exact X c1 c17 h6
    exact X c16 c17 h47
    exact X c1 c18 h7
    exact X c7 c13 h25
    exact X c10 c13 h33
    exact X c7 c26 h27
    exact X c36 c2 g
    exact X c2 c26 h10
    exact X c0 c29 h3
    exact X c27 c33 h68
    exact X c10 c33 h37
    exact X c16 c27 h48
    exact X c28 c32 h69
    exact X c10 c28 h36
    exact X c32 c38 h74
    exact X c8 c15 h29
    exact X c10 c15 h34
    exact X c36 c38 h75
    exact X c8 c38 h30
    exact X c3 c5 h12
    exact X c0 c5 h0
    exact X c3 c38 h14
    rcases f (c 3) with c3|c3|c3
    rcases f (c 5) with c5|c5|c5
    exact X c3 c5 h12
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c5 c11 h20
    rcases f (c 8) with c8|c8|c8
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    exact X c1 c13 h5
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c13 h25
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c11 c13 h38
    exact X c10 c15 h34
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    rcases f (c 33) with c33|c33|c33
    exact X c27 c33 h68
    rcases f (c 29) with c29|c29|c29
    rcases f (c 26) with c26|c26|c26
    exact X c26 c29 h66
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    exact X c1 c13 h5
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c10 c13 h33
    exact X c7 c33 h28
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c29 c33 h71
    exact X c0 c29 h3
    exact X c10 c33 h37
    exact X c27 c28 h67
    exact X c16 c27 h48
    exact X c10 c28 h36
    exact X c25 c36 h65
    exact X c36 c38 h75
    exact X c15 c32 h46
    exact X c32 c38 h74
    exact X c11 c15 h39
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c0 c5 h0
    exact X c3 c25 h13
    exact X c3 c38 h14
    exact X c0 c25 h2
    rcases f (c 0) with c0|c0|c0
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 25) with c25|c25|c25
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c17 c20 h50
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c17 c23 h51
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c7 c33 h28
    exact X c18 c23 h52
    exact X c16 c17 h47
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c7 c13 h25
    exact X c7 c33 h28
    exact X c1 c13 h5
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 28) with c28|c28|c28
    rcases f (c 32) with c32|c32|c32
    exact X c28 c32 h69
    rcases f (c 15) with c15|c15|c15
    rcases f (c 11) with c11|c11|c11
    exact X c11 c15 h39
    exact X c9 c11 h31
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c5 c11 h20
    exact X c15 c32 h46
    exact X c10 c15 h34
    exact X c32 c38 h74
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c25 c36 h65
    exact X c36 c38 h75
    exact X c3 c25 h13
    exact X c3 c38 h14
    rcases f (c 26) with c26|c26|c26
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c7 c13 h25
    rcases f (c 1) with c1|c1|c1
    rcases f (c 11) with c11|c11|c11
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c18 c23 h52
    exact X c16 c17 h47
    exact X c9 c11 h31
    exact X c11 c13 h38
    exact X c1 c9 h4
    exact X c1 c13 h5
    exact X c7 c33 h28
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 11) with c11|c11|c11
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c10 c15 h34
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c18 c23 h52
    exact X c16 c17 h47
    exact X c9 c11 h31
    exact X c11 c13 h38
    exact X c7 c13 h25
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    exact X c9 c11 h31
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 15) with c15|c15|c15
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c10 c15 h34
    exact X c11 c15 h39
    exact X c5 c11 h20
    exact X c10 c13 h33
    exact X c1 c13 h5
    exact X c10 c25 h35
    exact X c26 c29 h66
    exact X c25 c26 h64
    exact X c16 c29 h49
    exact X c0 c9 h1
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    exact X c10 c15 h34
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    exact X c1 c9 h4
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    exact X c1 c18 h7
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c2 c26 h10
    exact X c10 c13 h33
    exact X c11 c13 h38
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c20 c27 h56
    rcases f (c 33) with c33|c33|c33
    rcases f (c 29) with c29|c29|c29
    exact X c29 c33 h71
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c26 c29 h66
    rcases f (c 2) with c2|c2|c2
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    exact X c1 c9 h4
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c7 c13 h25
    exact X c10 c13 h33
    exact X c7 c26 h27
    exact X c36 c2 g
    exact X c2 c26 h10
    exact X c0 c29 h3
    exact X c27 c33 h68
    exact X c10 c33 h37
    exact X c16 c27 h48
    exact X c28 c32 h69
    exact X c10 c28 h36
    exact X c36 c38 h75
    exact X c32 c38 h74
    exact X c8 c15 h29
    exact X c11 c15 h39
    exact X c8 c38 h30
    exact X c3 c5 h12
    exact X c0 c5 h0
    exact X c3 c38 h14
    rcases f (c 3) with c3|c3|c3
    rcases f (c 5) with c5|c5|c5
    exact X c3 c5 h12
    rcases f (c 8) with c8|c8|c8
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 20) with c20|c20|c20
    exact X c6 c20 h22
    exact X c17 c20 h50
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c17 c23 h51
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c18 h26
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c7 c13 h25
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c18 c23 h52
    exact X c16 c17 h47
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    exact X c7 c13 h25
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c13 h25
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c1 c13 h5
    exact X c10 c25 h35
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    rcases f (c 33) with c33|c33|c33
    exact X c27 c33 h68
    rcases f (c 29) with c29|c29|c29
    rcases f (c 26) with c26|c26|c26
    exact X c26 c29 h66
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c2 c18 h8
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 23) with c23|c23|c23
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c18 c23 h52
    exact X c16 c17 h47
    exact X c1 c9 h4
    exact X c1 c18 h7
    exact X c10 c13 h33
    exact X c7 c33 h28
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c29 c33 h71
    exact X c0 c29 h3
    exact X c10 c33 h37
    exact X c27 c28 h67
    exact X c16 c27 h48
    exact X c10 c28 h36
    exact X c15 c32 h46
    exact X c32 c38 h74
    exact X c10 c15 h34
    exact X c25 c36 h65
    exact X c36 c38 h75
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c0 c5 h0
    exact X c3 c25 h13
    exact X c3 c38 h14
    exact X c0 c25 h2
    exact X c9 c16 h32
    rcases f (c 16) with c16|c16|c16
    rcases f (c 9) with c9|c9|c9
    exact X c9 c16 h32
    rcases f (c 0) with c0|c0|c0
    rcases f (c 25) with c25|c25|c25
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c18 h26
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c7 c13 h25
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c2 c18 h8
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    exact X c7 c13 h25
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c13 h25
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c1 c17 h6
    exact X c1 c13 h5
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c7 c13 h25
    exact X c7 c18 h26
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c13 h25
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 8) with c8|c8|c8
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c10 c28 h36
    exact X c15 c32 h46
    exact X c32 c38 h74
    exact X c10 c15 h34
    exact X c5 c8 h19
    exact X c8 c38 h30
    rcases f (c 11) with c11|c11|c11
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 8) with c8|c8|c8
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c10 c28 h36
    exact X c15 c32 h46
    exact X c32 c38 h74
    exact X c8 c15 h29
    exact X c5 c8 h19
    exact X c10 c15 h34
    exact X c9 c11 h31
    exact X c5 c11 h20
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c2 c18 h8
    exact X c10 c13 h33
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 24) with c24|c24|c24
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 8) with c8|c8|c8
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c10 c28 h36
    exact X c15 c32 h46
    exact X c32 c38 h74
    exact X c10 c15 h34
    exact X c5 c8 h19
    exact X c8 c38 h30
    rcases f (c 11) with c11|c11|c11
    rcases f (c 13) with c13|c13|c13
    exact X c11 c13 h38
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    exact X c7 c13 h25
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 26) with c26|c26|c26
    rcases f (c 8) with c8|c8|c8
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c10 c28 h36
    exact X c15 c32 h46
    exact X c32 c38 h74
    exact X c8 c15 h29
    exact X c5 c8 h19
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c10 c15 h34
    exact X c1 c13 h5
    exact X c9 c11 h31
    exact X c5 c11 h20
    exact X c2 c24 h9
    exact X c23 c24 h62
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 8) with c8|c8|c8
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c10 c28 h36
    exact X c15 c32 h46
    exact X c32 c38 h74
    exact X c10 c15 h34
    exact X c5 c8 h19
    exact X c8 c38 h30
    rcases f (c 11) with c11|c11|c11
    rcases f (c 13) with c13|c13|c13
    exact X c11 c13 h38
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c13 h25
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 8) with c8|c8|c8
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c10 c28 h36
    exact X c15 c32 h46
    exact X c32 c38 h74
    exact X c8 c15 h29
    exact X c5 c8 h19
    exact X c10 c15 h34
    exact X c1 c13 h5
    exact X c9 c11 h31
    exact X c5 c11 h20
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c1 c17 h6
    exact X c25 c36 h65
    exact X c36 c38 h75
    exact X c3 c25 h13
    exact X c3 c38 h14
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 3) with c3|c3|c3
    rcases f (c 8) with c8|c8|c8
    rcases f (c 11) with c11|c11|c11
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c29 c33 h71
    exact X c25 c26 h64
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c7 c18 h26
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c29 c33 h71
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c2 c18 h8
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c7 c13 h25
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c29 c33 h71
    exact X c25 c26 h64
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c7 c18 h26
    exact X c15 c32 h46
    exact X c32 c38 h74
    exact X c11 c15 h39
    exact X c11 c13 h38
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c3 c5 h12
    exact X c3 c25 h13
    rcases f (c 11) with c11|c11|c11
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c29 c33 h71
    exact X c25 c26 h64
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c7 c18 h26
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c29 c33 h71
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c2 c18 h8
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c7 c13 h25
    exact X c9 c11 h31
    exact X c5 c11 h20
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 3) with c3|c3|c3
    rcases f (c 8) with c8|c8|c8
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c29 c33 h71
    exact X c25 c26 h64
    exact X c1 c18 h7
    exact X c7 c13 h25
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c3 c5 h12
    exact X c3 c25 h13
    rcases f (c 11) with c11|c11|c11
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c29 c33 h71
    exact X c25 c26 h64
    exact X c1 c18 h7
    exact X c7 c13 h25
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c9 c11 h31
    exact X c5 c11 h20
    exact X c1 c17 h6
    exact X c1 c13 h5
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 11) with c11|c11|c11
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c10 c15 h34
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 3) with c3|c3|c3
    rcases f (c 8) with c8|c8|c8
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c2 c18 h8
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c7 c13 h25
    exact X c5 c8 h19
    exact X c8 c15 h29
    exact X c3 c5 h12
    exact X c3 c25 h13
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c2 c18 h8
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c7 c13 h25
    exact X c9 c11 h31
    exact X c11 c13 h38
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    exact X c9 c11 h31
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 15) with c15|c15|c15
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c10 c15 h34
    exact X c11 c15 h39
    exact X c5 c11 h20
    exact X c10 c13 h33
    exact X c1 c13 h5
    exact X c10 c25 h35
    exact X c0 c9 h1
    rcases f (c 29) with c29|c29|c29
    exact X c16 c29 h49
    rcases f (c 25) with c25|c25|c25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c26 c29 h66
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    rcases f (c 2) with c2|c2|c2
    rcases f (c 24) with c24|c24|c24
    exact X c2 c24 h9
    rcases f (c 10) with c10|c10|c10
    exact X c10 c15 h34
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    exact X c1 c9 h4
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c7 c26 h27
    exact X c10 c13 h33
    exact X c11 c13 h38
    rcases f (c 28) with c28|c28|c28
    rcases f (c 33) with c33|c33|c33
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    exact X c1 c9 h4
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c7 c13 h25
    exact X c10 c13 h33
    exact X c7 c26 h27
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c28 c32 h69
    exact X c10 c28 h36
    exact X c24 c38 h63
    exact X c36 c2 g
    exact X c2 c26 h10
    exact X c36 c38 h75
    exact X c32 c38 h74
    exact X c8 c15 h29
    exact X c11 c15 h39
    exact X c8 c38 h30
    exact X c3 c5 h12
    exact X c0 c5 h0
    exact X c3 c38 h14
    rcases f (c 3) with c3|c3|c3
    rcases f (c 5) with c5|c5|c5
    exact X c3 c5 h12
    rcases f (c 8) with c8|c8|c8
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    exact X c27 c28 h67
    rcases f (c 1) with c1|c1|c1
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c7 c33 h28
    exact X c2 c18 h8
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 7) with c7|c7|c7
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c1 c17 h6
    exact X c7 c13 h25
    exact X c7 c33 h28
    exact X c1 c13 h5
    exact X c27 c33 h68
    exact X c10 c25 h35
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    rcases f (c 33) with c33|c33|c33
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c10 c28 h36
    exact X c15 c32 h46
    exact X c32 c38 h74
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c10 c15 h34
    exact X c25 c36 h65
    exact X c36 c38 h75
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c0 c5 h0
    exact X c3 c25 h13
    exact X c3 c38 h14
    exact X c0 c25 h2
    exact X c0 c29 h3
    rcases f (c 0) with c0|c0|c0
    rcases f (c 25) with c25|c25|c25
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c18 h26
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c11 c13 h38
    exact X c9 c11 h31
    exact X c7 c13 h25
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c2 c18 h8
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 20) with c20|c20|c20
    rcases f (c 23) with c23|c23|c23
    rcases f (c 18) with c18|c18|c18
    exact X c18 c23 h52
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c2 c18 h8
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c6 c20 h22
    exact X c17 c20 h50
    exact X c1 c9 h4
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 8) with c8|c8|c8
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c10 c28 h36
    exact X c15 c32 h46
    exact X c32 c38 h74
    exact X c8 c15 h29
    exact X c8 c38 h30
    exact X c10 c15 h34
    exact X c11 c13 h38
    exact X c9 c11 h31
    exact X c10 c13 h33
    rcases f (c 13) with c13|c13|c13
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    exact X c5 c11 h20
    rcases f (c 15) with c15|c15|c15
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 20) with c20|c20|c20
    rcases f (c 23) with c23|c23|c23
    rcases f (c 18) with c18|c18|c18
    exact X c18 c23 h52
    exact X c1 c18 h7
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c2 c18 h8
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c6 c20 h22
    exact X c17 c20 h50
    exact X c11 c15 h39
    exact X c10 c15 h34
    exact X c9 c11 h31
    exact X c1 c13 h5
    exact X c10 c13 h33
    exact X c1 c9 h4
    exact X c25 c36 h65
    exact X c36 c38 h75
    exact X c3 c25 h13
    exact X c3 c38 h14
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    rcases f (c 3) with c3|c3|c3
    rcases f (c 8) with c8|c8|c8
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c29 c33 h71
    exact X c25 c26 h64
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c7 c18 h26
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c29 c33 h71
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c2 c18 h8
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c7 c13 h25
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c3 c5 h12
    exact X c3 c25 h13
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 11) with c11|c11|c11
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c29 c33 h71
    exact X c25 c26 h64
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c7 c33 h28
    exact X c7 c18 h26
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c29 c33 h71
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c2 c18 h8
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c7 c13 h25
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c11 c13 h38
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c11 c15 h39
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c29 c33 h71
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c2 c18 h8
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c7 c13 h25
    exact X c5 c11 h20
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 20) with c20|c20|c20
    rcases f (c 23) with c23|c23|c23
    rcases f (c 18) with c18|c18|c18
    exact X c18 c23 h52
    exact X c1 c18 h7
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c7 c13 h25
    exact X c25 c26 h64
    exact X c2 c24 h9
    exact X c2 c18 h8
    exact X c24 c38 h63
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c6 c20 h22
    exact X c17 c20 h50
    exact X c1 c9 h4
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 11) with c11|c11|c11
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c10 c15 h34
    rcases f (c 3) with c3|c3|c3
    rcases f (c 8) with c8|c8|c8
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c2 c18 h8
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c7 c13 h25
    exact X c5 c8 h19
    exact X c8 c15 h29
    exact X c3 c5 h12
    exact X c3 c25 h13
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c25 c26 h64
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c2 c18 h8
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c7 c13 h25
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 20) with c20|c20|c20
    rcases f (c 23) with c23|c23|c23
    rcases f (c 18) with c18|c18|c18
    exact X c18 c23 h52
    exact X c1 c18 h7
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    rcases f (c 2) with c2|c2|c2
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    exact X c1 c13 h5
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c7 c33 h28
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c26 h27
    exact X c7 c18 h26
    exact X c25 c26 h64
    exact X c2 c24 h9
    exact X c2 c18 h8
    exact X c24 c38 h63
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c6 c20 h22
    exact X c17 c20 h50
    exact X c1 c9 h4
    exact X c10 c25 h35
    rcases f (c 29) with c29|c29|c29
    exact X c16 c29 h49
    exact X c0 c29 h3
    rcases f (c 25) with c25|c25|c25
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c9 c11 h31
    exact X c1 c9 h4
    exact X c10 c13 h33
    exact X c7 c13 h25
    exact X c10 c33 h37
    exact X c29 c33 h71
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 11) with c11|c11|c11
    rcases f (c 5) with c5|c5|c5
    exact X c5 c11 h20
    exact X c0 c5 h0
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    rcases f (c 8) with c8|c8|c8
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c28 h67
    rcases f (c 20) with c20|c20|c20
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c10 c28 h36
    exact X c15 c32 h46
    exact X c32 c38 h74
    exact X c8 c15 h29
    exact X c5 c8 h19
    exact X c10 c15 h34
    exact X c11 c13 h38
    exact X c9 c11 h31
    exact X c10 c13 h33
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    rcases f (c 15) with c15|c15|c15
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 18) with c18|c18|c18
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c1 c18 h7
    exact X c7 c18 h26
    exact X c11 c15 h39
    exact X c10 c15 h34
    exact X c9 c11 h31
    exact X c1 c13 h5
    exact X c10 c13 h33
    exact X c1 c9 h4
    exact X c36 c38 h75
    exact X c3 c38 h14
    exact X c26 c29 h66
    exact X c0 c25 h2
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    rcases f (c 27) with c27|c27|c27
    exact X c16 c27 h48
    exact X c27 c33 h68
    rcases f (c 20) with c20|c20|c20
    rcases f (c 28) with c28|c28|c28
    exact X c10 c28 h36
    rcases f (c 37) with c37|c37|c37
    exact X c20 c37 h57
    exact X c28 c37 h70
    exact X c37 c38 h76
    exact X c27 c28 h67
    exact X c6 c20 h22
    exact X c20 c27 h56
    exact X c29 c33 h71
    rcases f (c 33) with c33|c33|c33
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 23) with c23|c23|c23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c2 c18 h8
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c7 c13 h25
    rcases f (c 17) with c17|c17|c17
    exact X c16 c17 h47
    exact X c1 c17 h6
    rcases f (c 20) with c20|c20|c20
    rcases f (c 23) with c23|c23|c23
    rcases f (c 18) with c18|c18|c18
    exact X c18 c23 h52
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    rcases f (c 26) with c26|c26|c26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c2 c18 h8
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c7 c18 h26
    exact X c6 c23 h23
    exact X c17 c23 h51
    exact X c6 c20 h22
    exact X c17 c20 h50
    exact X c1 c9 h4
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c10 c25 h35
    exact X c0 c9 h1
    exact X c6 c16 h21
    rcases f (c 9) with c9|c9|c9
    rcases f (c 0) with c0|c0|c0
    exact X c0 c9 h1
    rcases f (c 29) with c29|c29|c29
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    rcases f (c 20) with c20|c20|c20
    exact X c17 c20 h50
    exact X c6 c20 h22
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c6 c23 h23
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c36 c2 g
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c7 c33 h28
    exact X c1 c18 h7
    exact X c18 c23 h52
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 13) with c13|c13|c13
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c7 c33 h28
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 28) with c28|c28|c28
    exact X c27 c28 h67
    rcases f (c 32) with c32|c32|c32
    rcases f (c 15) with c15|c15|c15
    exact X c15 c32 h46
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c11 c15 h39
    rcases f (c 5) with c5|c5|c5
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c15 h29
    exact X c8 c38 h30
    exact X c0 c5 h0
    exact X c5 c11 h20
    exact X c10 c15 h34
    exact X c28 c32 h69
    exact X c32 c38 h74
    exact X c10 c28 h36
    exact X c27 c33 h68
    exact X c16 c27 h48
    exact X c10 c33 h37
    exact X c36 c38 h75
    exact X c3 c38 h14
    exact X c0 c25 h2
    rcases f (c 26) with c26|c26|c26
    exact X c26 c29 h66
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 7) with c7|c7|c7
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    exact X c11 c15 h39
    rcases f (c 17) with c17|c17|c17
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c1 c17 h6
    exact X c16 c17 h47
    exact X c11 c13 h38
    exact X c7 c26 h27
    exact X c7 c13 h25
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c11 c13 h38
    rcases f (c 5) with c5|c5|c5
    rcases f (c 15) with c15|c15|c15
    exact X c10 c15 h34
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    exact X c8 c15 h29
    exact X c8 c38 h30
    exact X c11 c15 h39
    exact X c0 c5 h0
    exact X c5 c11 h20
    exact X c1 c13 h5
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    rcases f (c 17) with c17|c17|c17
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c1 c18 h7
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c1 c17 h6
    exact X c16 c17 h47
    exact X c11 c13 h38
    exact X c1 c13 h5
    exact X c7 c26 h27
    exact X c7 c33 h28
    exact X c10 c25 h35
    exact X c25 c26 h64
    exact X c0 c29 h3
    exact X c16 c29 h49
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    rcases f (c 5) with c5|c5|c5
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    exact X c10 c25 h35
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    rcases f (c 20) with c20|c20|c20
    exact X c17 c20 h50
    exact X c6 c20 h22
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c6 c23 h23
    rcases f (c 18) with c18|c18|c18
    rcases f (c 2) with c2|c2|c2
    exact X c2 c18 h8
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c1 c13 h5
    exact X c7 c13 h25
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c18 c23 h52
    exact X c1 c17 h6
    exact X c16 c17 h47
    rcases f (c 13) with c13|c13|c13
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    exact X c1 c18 h7
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c2 c26 h10
    exact X c10 c13 h33
    exact X c1 c13 h5
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    rcases f (c 33) with c33|c33|c33
    rcases f (c 29) with c29|c29|c29
    exact X c29 c33 h71
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c26 c29 h66
    rcases f (c 2) with c2|c2|c2
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c7 c18 h26
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    rcases f (c 17) with c17|c17|c17
    rcases f (c 23) with c23|c23|c23
    exact X c17 c23 h51
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c1 c17 h6
    exact X c16 c17 h47
    exact X c1 c18 h7
    exact X c7 c13 h25
    exact X c10 c13 h33
    exact X c7 c26 h27
    exact X c36 c2 g
    exact X c2 c26 h10
    exact X c0 c29 h3
    exact X c27 c33 h68
    exact X c10 c33 h37
    exact X c16 c27 h48
    exact X c28 c32 h69
    exact X c10 c28 h36
    exact X c32 c38 h74
    exact X c8 c15 h29
    exact X c10 c15 h34
    exact X c36 c38 h75
    exact X c8 c38 h30
    exact X c3 c5 h12
    exact X c0 c5 h0
    exact X c3 c38 h14
    rcases f (c 3) with c3|c3|c3
    rcases f (c 5) with c5|c5|c5
    exact X c3 c5 h12
    rcases f (c 11) with c11|c11|c11
    exact X c9 c11 h31
    exact X c5 c11 h20
    rcases f (c 8) with c8|c8|c8
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    exact X c1 c13 h5
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    exact X c7 c13 h25
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c13 h25
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c11 c13 h38
    exact X c10 c15 h34
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 33) with c33|c33|c33
    exact X c27 c33 h68
    rcases f (c 29) with c29|c29|c29
    rcases f (c 26) with c26|c26|c26
    exact X c26 c29 h66
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    rcases f (c 1) with c1|c1|c1
    exact X c1 c9 h4
    exact X c1 c13 h5
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c2 c18 h8
    exact X c1 c18 h7
    exact X c10 c13 h33
    exact X c7 c33 h28
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c29 c33 h71
    exact X c0 c29 h3
    exact X c10 c33 h37
    exact X c27 c28 h67
    exact X c16 c27 h48
    exact X c10 c28 h36
    exact X c25 c36 h65
    exact X c36 c38 h75
    exact X c15 c32 h46
    exact X c32 c38 h74
    exact X c11 c15 h39
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c0 c5 h0
    exact X c3 c25 h13
    exact X c3 c38 h14
    exact X c0 c25 h2
    rcases f (c 0) with c0|c0|c0
    rcases f (c 29) with c29|c29|c29
    exact X c0 c29 h3
    rcases f (c 25) with c25|c25|c25
    exact X c0 c25 h2
    rcases f (c 3) with c3|c3|c3
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 7) with c7|c7|c7
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c7 c18 h26
    exact X c7 c33 h28
    exact X c2 c18 h8
    exact X c16 c17 h47
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 7) with c7|c7|c7
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    exact X c2 c18 h8
    rcases f (c 26) with c26|c26|c26
    exact X c7 c26 h27
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c1 c18 h7
    exact X c7 c13 h25
    exact X c7 c33 h28
    exact X c1 c13 h5
    exact X c10 c25 h35
    rcases f (c 33) with c33|c33|c33
    rcases f (c 27) with c27|c27|c27
    exact X c27 c33 h68
    rcases f (c 28) with c28|c28|c28
    rcases f (c 32) with c32|c32|c32
    exact X c28 c32 h69
    rcases f (c 15) with c15|c15|c15
    rcases f (c 11) with c11|c11|c11
    exact X c11 c15 h39
    exact X c9 c11 h31
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c5 c11 h20
    exact X c15 c32 h46
    exact X c10 c15 h34
    exact X c32 c38 h74
    exact X c27 c28 h67
    exact X c10 c28 h36
    exact X c16 c27 h48
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c25 c36 h65
    exact X c36 c38 h75
    exact X c3 c25 h13
    exact X c3 c38 h14
    rcases f (c 26) with c26|c26|c26
    rcases f (c 10) with c10|c10|c10
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    exact X c7 c13 h25
    rcases f (c 1) with c1|c1|c1
    rcases f (c 11) with c11|c11|c11
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c2 c18 h8
    exact X c16 c17 h47
    exact X c9 c11 h31
    exact X c11 c13 h38
    exact X c1 c9 h4
    exact X c1 c13 h5
    exact X c7 c33 h28
    rcases f (c 1) with c1|c1|c1
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    exact X c10 c13 h33
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    rcases f (c 11) with c11|c11|c11
    rcases f (c 15) with c15|c15|c15
    exact X c11 c15 h39
    exact X c10 c15 h34
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c7 c18 h26
    rcases f (c 2) with c2|c2|c2
    exact X c2 c26 h10
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c2 c18 h8
    exact X c16 c17 h47
    exact X c9 c11 h31
    exact X c11 c13 h38
    exact X c7 c13 h25
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    rcases f (c 11) with c11|c11|c11
    exact X c11 c13 h38
    exact X c9 c11 h31
    rcases f (c 5) with c5|c5|c5
    exact X c0 c5 h0
    rcases f (c 15) with c15|c15|c15
    rcases f (c 8) with c8|c8|c8
    exact X c8 c15 h29
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c10 c15 h34
    exact X c11 c15 h39
    exact X c5 c11 h20
    exact X c10 c13 h33
    exact X c1 c13 h5
    exact X c10 c25 h35
    exact X c26 c29 h66
    exact X c25 c26 h64
    exact X c16 c29 h49
    exact X c0 c9 h1
    rcases f (c 25) with c25|c25|c25
    rcases f (c 3) with c3|c3|c3
    exact X c3 c25 h13
    rcases f (c 5) with c5|c5|c5
    rcases f (c 11) with c11|c11|c11
    exact X c5 c11 h20
    exact X c9 c11 h31
    rcases f (c 8) with c8|c8|c8
    exact X c5 c8 h19
    rcases f (c 15) with c15|c15|c15
    rcases f (c 32) with c32|c32|c32
    exact X c15 c32 h46
    rcases f (c 36) with c36|c36|c36
    exact X c25 c36 h65
    rcases f (c 10) with c10|c10|c10
    exact X c10 c15 h34
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    exact X c1 c9 h4
    rcases f (c 2) with c2|c2|c2
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c18 h26
    rcases f (c 26) with c26|c26|c26
    exact X c2 c26 h10
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c7 c26 h27
    exact X c1 c18 h7
    exact X c36 c2 g
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    rcases f (c 7) with c7|c7|c7
    exact X c7 c13 h25
    exact X c7 c26 h27
    rcases f (c 29) with c29|c29|c29
    rcases f (c 33) with c33|c33|c33
    exact X c29 c33 h71
    exact X c10 c33 h37
    exact X c7 c33 h28
    exact X c26 c29 h66
    exact X c0 c29 h3
    exact X c2 c26 h10
    exact X c10 c13 h33
    exact X c11 c13 h38
    rcases f (c 28) with c28|c28|c28
    rcases f (c 27) with c27|c27|c27
    exact X c27 c28 h67
    rcases f (c 33) with c33|c33|c33
    rcases f (c 29) with c29|c29|c29
    exact X c29 c33 h71
    rcases f (c 26) with c26|c26|c26
    exact X c25 c26 h64
    exact X c26 c29 h66
    rcases f (c 2) with c2|c2|c2
    rcases f (c 7) with c7|c7|c7
    exact X c7 c33 h28
    rcases f (c 13) with c13|c13|c13
    rcases f (c 1) with c1|c1|c1
    exact X c1 c13 h5
    exact X c1 c9 h4
    rcases f (c 18) with c18|c18|c18
    exact X c2 c18 h8
    exact X c7 c18 h26
    exact X c1 c18 h7
    exact X c7 c13 h25
    exact X c10 c13 h33
    exact X c7 c26 h27
    exact X c36 c2 g
    exact X c2 c26 h10
    exact X c0 c29 h3
    exact X c27 c33 h68
    exact X c10 c33 h37
    exact X c16 c27 h48
    exact X c28 c32 h69
    exact X c10 c28 h36
    exact X c36 c38 h75
    exact X c32 c38 h74
    exact X c8 c15 h29
    exact X c11 c15 h39
    exact X c8 c38 h30
    exact X c3 c5 h12
    exact X c0 c5 h0
    exact X c3 c38 h14
    rcases f (c 3) with c3|c3|c3
    rcases f (c 5) with c5|c5|c5
    exact X c3 c5 h12
    rcases f (c 8) with c8|c8|c8
    rcases f (c 36) with c36|c36|c36
    rcases f (c 10) with c10|c10|c10
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    exact X c2 c18 h8
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c6 c23 h23
    exact X c18 c23 h52
    rcases f (c 18) with c18|c18|c18
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c18 h26
    rcases f (c 13) with c13|c13|c13
    exact X c1 c13 h5
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c7 c13 h25
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c2 c18 h8
    exact X c16 c17 h47
    exact X c1 c9 h4
    rcases f (c 13) with c13|c13|c13
    exact X c10 c13 h33
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 18) with c18|c18|c18
    rcases f (c 7) with c7|c7|c7
    exact X c7 c18 h26
    exact X c7 c13 h25
    rcases f (c 23) with c23|c23|c23
    exact X c18 c23 h52
    exact X c6 c23 h23
    rcases f (c 26) with c26|c26|c26
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c2 c26 h10
    exact X c7 c26 h27
    exact X c2 c18 h8
    exact X c1 c18 h7
    rcases f (c 26) with c26|c26|c26
    rcases f (c 7) with c7|c7|c7
    exact X c7 c26 h27
    exact X c7 c13 h25
    rcases f (c 29) with c29|c29|c29
    exact X c26 c29 h66
    rcases f (c 33) with c33|c33|c33
    exact X c10 c33 h37
    exact X c29 c33 h71
    exact X c7 c33 h28
    exact X c0 c29 h3
    exact X c25 c26 h64
    exact X c2 c26 h10
    exact X c1 c13 h5
    exact X c10 c25 h35
    rcases f (c 15) with c15|c15|c15
    exact X c8 c15 h29
    rcases f (c 32) with c32|c32|c32
    rcases f (c 28) with c28|c28|c28
    exact X c28 c32 h69
    rcases f (c 27) with c27|c27|c27
    rcases f (c 20) with c20|c20|c20
    exact X c20 c27 h56
    exact X c6 c20 h22
    rcases f (c 33) with c33|c33|c33
    exact X c27 c33 h68
    rcases f (c 29) with c29|c29|c29
    rcases f (c 26) with c26|c26|c26
    exact X c26 c29 h66
    exact X c25 c26 h64
    rcases f (c 2) with c2|c2|c2
    exact X c36 c2 g
    rcases f (c 7) with c7|c7|c7
    rcases f (c 13) with c13|c13|c13
    exact X c7 c13 h25
    rcases f (c 18) with c18|c18|c18
    exact X c7 c18 h26
    exact X c2 c18 h8
    rcases f (c 1) with c1|c1|c1
    rcases f (c 17) with c17|c17|c17
    exact X c1 c17 h6
    rcases f (c 23) with c23|c23|c23
    rcases f (c 24) with c24|c24|c24
    exact X c23 c24 h62
    exact X c2 c24 h9
    exact X c24 c38 h63
    exact X c6 c23 h23
    exact X c18 c23 h52
    exact X c16 c17 h47
    exact X c1 c9 h4
    exact X c1 c18 h7
    exact X c10 c13 h33
    exact X c7 c33 h28
    exact X c7 c26 h27
    exact X c2 c26 h10
    exact X c29 c33 h71
    exact X c0 c29 h3
    exact X c10 c33 h37
    exact X c27 c28 h67
    exact X c16 c27 h48
    exact X c10 c28 h36
    exact X c15 c32 h46
    exact X c32 c38 h74
    exact X c10 c15 h34
    exact X c25 c36 h65
    exact X c36 c38 h75
    exact X c5 c8 h19
    exact X c8 c38 h30
    exact X c0 c5 h0
    exact X c3 c25 h13
    exact X c3 c38 h14
    exact X c0 c25 h2
    exact X c9 c16 h32
    exact X c6 c38 h24
  have e2 : c 36 = c 31 := by
    by_contra g
    rcases f (c 21) with c21|c21|c21
    rcases f (c 12) with c12|c12|c12
    exact X c12 c21 h40
    rcases f (c 4) with c4|c4|c4
    rcases f (c 19) with c19|c19|c19
    exact X c4 c19 h16
    rcases f (c 34) with c34|c34|c34
    exact X c21 c34 h59
    exact X c19 c34 h54
    rcases f (c 35) with c35|c35|c35
    exact X c21 c35 h60
    exact X c19 c35 h55
    rcases f (c 31) with c31|c31|c31
    exact X c4 c31 h18
    rcases f (c 14) with c14|c14|c14
    rcases f (c 30) with c30|c30|c30
    exact X c14 c30 h43
    exact X c12 c30 h41
    rcases f (c 36) with c36|c36|c36
    exact X c21 c36 h61
    exact X c36 c31 g
    exact X c30 c36 h72
    exact X c14 c31 h44
    exact X c14 c34 h45
    exact X c31 c35 h73
    rcases f (c 30) with c30|c30|c30
    rcases f (c 34) with c34|c34|c34
    exact X c21 c34 h59
    rcases f (c 14) with c14|c14|c14
    exact X c14 c30 h43
    exact X c14 c34 h45
    rcases f (c 31) with c31|c31|c31
    exact X c4 c31 h18
    rcases f (c 35) with c35|c35|c35
    exact X c21 c35 h60
    exact X c31 c35 h73
    exact X c19 c35 h55
    exact X c14 c31 h44
    exact X c19 c34 h54
    exact X c12 c30 h41
    exact X c19 c30 h53
    exact X c4 c12 h15
    rcases f (c 22) with c22|c22|c22
    exact X c21 c22 h58
    rcases f (c 14) with c14|c14|c14
    rcases f (c 30) with c30|c30|c30
    exact X c14 c30 h43
    exact X c12 c30 h41
    rcases f (c 31) with c31|c31|c31
    exact X c14 c31 h44
    rcases f (c 36) with c36|c36|c36
    exact X c21 c36 h61
    exact X c36 c31 g
    exact X c30 c36 h72
    exact X c4 c31 h18
    exact X c14 c22 h42
    rcases f (c 30) with c30|c30|c30
    rcases f (c 19) with c19|c19|c19
    exact X c19 c30 h53
    rcases f (c 34) with c34|c34|c34
    exact X c21 c34 h59
    exact X c19 c34 h54
    exact X c14 c34 h45
    exact X c4 c19 h16
    exact X c12 c30 h41
    exact X c14 c30 h43
    exact X c4 c22 h17
    rcases f (c 4) with c4|c4|c4
    rcases f (c 19) with c19|c19|c19
    exact X c4 c19 h16
    rcases f (c 30) with c30|c30|c30
    rcases f (c 34) with c34|c34|c34
    exact X c21 c34 h59
    exact X c19 c34 h54
    rcases f (c 14) with c14|c14|c14
    exact X c14 c30 h43
    rcases f (c 31) with c31|c31|c31
    exact X c4 c31 h18
    exact X c14 c31 h44
    rcases f (c 35) with c35|c35|c35
    exact X c21 c35 h60
    exact X c19 c35 h55
    exact X c31 c35 h73
    exact X c14 c34 h45
    exact X c19 c30 h53
    exact X c12 c30 h41
    rcases f (c 34) with c34|c34|c34
    exact X c21 c34 h59
    rcases f (c 35) with c35|c35|c35
    exact X c21 c35 h60
    rcases f (c 31) with c31|c31|c31
    exact X c4 c31 h18
    exact X c31 c35 h73
    rcases f (c 14) with c14|c14|c14
    rcases f (c 30) with c30|c30|c30
    exact X c14 c30 h43
    rcases f (c 36) with c36|c36|c36
    exact X c21 c36 h61
    exact X c30 c36 h72
    exact X c36 c31 g
    exact X c12 c30 h41
    exact X c14 c34 h45
    exact X c14 c31 h44
    exact X c19 c35 h55
    exact X c19 c34 h54
    rcases f (c 22) with c22|c22|c22
    exact X c21 c22 h58
    exact X c4 c22 h17
    rcases f (c 14) with c14|c14|c14
    rcases f (c 30) with c30|c30|c30
    exact X c14 c30 h43
    rcases f (c 31) with c31|c31|c31
    exact X c14 c31 h44
    exact X c4 c31 h18
    rcases f (c 36) with c36|c36|c36
    exact X c21 c36 h61
    exact X c30 c36 h72
    exact X c36 c31 g
    exact X c12 c30 h41
    rcases f (c 30) with c30|c30|c30
    rcases f (c 19) with c19|c19|c19
    exact X c19 c30 h53
    exact X c4 c19 h16
    rcases f (c 34) with c34|c34|c34
    exact X c21 c34 h59
    exact X c14 c34 h45
    exact X c19 c34 h54
    exact X c14 c30 h43
    exact X c12 c30 h41
    exact X c14 c22 h42
    exact X c4 c12 h15
    rcases f (c 12) with c12|c12|c12
    rcases f (c 4) with c4|c4|c4
    exact X c4 c12 h15
    rcases f (c 19) with c19|c19|c19
    rcases f (c 34) with c34|c34|c34
    exact X c19 c34 h54
    exact X c21 c34 h59
    rcases f (c 35) with c35|c35|c35
    exact X c19 c35 h55
    exact X c21 c35 h60
    rcases f (c 31) with c31|c31|c31
    rcases f (c 14) with c14|c14|c14
    exact X c14 c31 h44
    rcases f (c 30) with c30|c30|c30
    exact X c12 c30 h41
    exact X c14 c30 h43
    rcases f (c 36) with c36|c36|c36
    exact X c36 c31 g
    exact X c21 c36 h61
    exact X c30 c36 h72
    exact X c14 c34 h45
    exact X c4 c31 h18
    exact X c31 c35 h73
    exact X c4 c19 h16
    rcases f (c 30) with c30|c30|c30
    exact X c12 c30 h41
    rcases f (c 34) with c34|c34|c34
    rcases f (c 14) with c14|c14|c14
    exact X c14 c34 h45
    exact X c14 c30 h43
    rcases f (c 31) with c31|c31|c31
    rcases f (c 35) with c35|c35|c35
    exact X c31 c35 h73
    exact X c21 c35 h60
    exact X c19 c35 h55
    exact X c4 c31 h18
    exact X c14 c31 h44
    exact X c21 c34 h59
    exact X c19 c34 h54
    exact X c19 c30 h53
    rcases f (c 22) with c22|c22|c22
    rcases f (c 14) with c14|c14|c14
    exact X c14 c22 h42
    rcases f (c 30) with c30|c30|c30
    exact X c12 c30 h41
    exact X c14 c30 h43
    rcases f (c 31) with c31|c31|c31
    rcases f (c 36) with c36|c36|c36
    exact X c36 c31 g
    exact X c21 c36 h61
    exact X c30 c36 h72
    exact X c14 c31 h44
    exact X c4 c31 h18
    rcases f (c 30) with c30|c30|c30
    exact X c12 c30 h41
    rcases f (c 19) with c19|c19|c19
    rcases f (c 34) with c34|c34|c34
    exact X c19 c34 h54
    exact X c21 c34 h59
    exact X c14 c34 h45
    exact X c19 c30 h53
    exact X c4 c19 h16
    exact X c14 c30 h43
    exact X c21 c22 h58
    exact X c4 c22 h17
    exact X c12 c21 h40
    rcases f (c 4) with c4|c4|c4
    rcases f (c 22) with c22|c22|c22
    exact X c4 c22 h17
    exact X c21 c22 h58
    rcases f (c 14) with c14|c14|c14
    rcases f (c 30) with c30|c30|c30
    exact X c14 c30 h43
    rcases f (c 19) with c19|c19|c19
    exact X c4 c19 h16
    exact X c19 c30 h53
    rcases f (c 34) with c34|c34|c34
    exact X c14 c34 h45
    exact X c21 c34 h59
    exact X c19 c34 h54
    exact X c12 c30 h41
    rcases f (c 30) with c30|c30|c30
    rcases f (c 31) with c31|c31|c31
    exact X c4 c31 h18
    exact X c14 c31 h44
    rcases f (c 36) with c36|c36|c36
    exact X c30 c36 h72
    exact X c21 c36 h61
    exact X c36 c31 g
    exact X c14 c30 h43
    exact X c12 c30 h41
    exact X c14 c22 h42
    rcases f (c 19) with c19|c19|c19
    rcases f (c 30) with c30|c30|c30
    exact X c19 c30 h53
    rcases f (c 34) with c34|c34|c34
    exact X c19 c34 h54
    exact X c21 c34 h59
    rcases f (c 14) with c14|c14|c14
    rcases f (c 31) with c31|c31|c31
    exact X c14 c31 h44
    exact X c4 c31 h18
    rcases f (c 35) with c35|c35|c35
    exact X c19 c35 h55
    exact X c21 c35 h60
    exact X c31 c35 h73
    exact X c14 c30 h43
    exact X c14 c34 h45
    exact X c12 c30 h41
    exact X c4 c19 h16
    rcases f (c 34) with c34|c34|c34
    rcases f (c 35) with c35|c35|c35
    rcases f (c 31) with c31|c31|c31
    exact X c31 c35 h73
    exact X c4 c31 h18
    rcases f (c 14) with c14|c14|c14
    exact X c14 c34 h45
    rcases f (c 30) with c30|c30|c30
    rcases f (c 36) with c36|c36|c36
    exact X c30 c36 h72
    exact X c21 c36 h61
    exact X c36 c31 g
    exact X c14 c30 h43
    exact X c12 c30 h41
    exact X c14 c31 h44
    exact X c21 c35 h60
    exact X c19 c35 h55
    exact X c21 c34 h59
    exact X c19 c34 h54
    exact X c4 c12 h15
    rcases f (c 12) with c12|c12|c12
    rcases f (c 4) with c4|c4|c4
    exact X c4 c12 h15
    rcases f (c 22) with c22|c22|c22
    rcases f (c 14) with c14|c14|c14
    exact X c14 c22 h42
    rcases f (c 30) with c30|c30|c30
    exact X c12 c30 h41
    exact X c14 c30 h43
    rcases f (c 19) with c19|c19|c19
    rcases f (c 34) with c34|c34|c34
    exact X c19 c34 h54
    exact X c14 c34 h45
    exact X c21 c34 h59
    exact X c4 c19 h16
    exact X c19 c30 h53
    rcases f (c 30) with c30|c30|c30
    exact X c12 c30 h41
    rcases f (c 31) with c31|c31|c31
    rcases f (c 36) with c36|c36|c36
    exact X c36 c31 g
    exact X c30 c36 h72
    exact X c21 c36 h61
    exact X c4 c31 h18
    exact X c14 c31 h44
    exact X c14 c30 h43
    exact X c4 c22 h17
    exact X c21 c22 h58
    rcases f (c 19) with c19|c19|c19
    rcases f (c 34) with c34|c34|c34
    exact X c19 c34 h54
    rcases f (c 35) with c35|c35|c35
    exact X c19 c35 h55
    rcases f (c 31) with c31|c31|c31
    rcases f (c 14) with c14|c14|c14
    exact X c14 c31 h44
    exact X c14 c34 h45
    rcases f (c 30) with c30|c30|c30
    exact X c12 c30 h41
    rcases f (c 36) with c36|c36|c36
    exact X c36 c31 g
    exact X c30 c36 h72
    exact X c21 c36 h61
    exact X c14 c30 h43
    exact X c31 c35 h73
    exact X c4 c31 h18
    exact X c21 c35 h60
    exact X c21 c34 h59
    rcases f (c 30) with c30|c30|c30
    exact X c12 c30 h41
    exact X c19 c30 h53
    rcases f (c 34) with c34|c34|c34
    rcases f (c 14) with c14|c14|c14
    exact X c14 c34 h45
    rcases f (c 31) with c31|c31|c31
    rcases f (c 35) with c35|c35|c35
    exact X c31 c35 h73
    exact X c19 c35 h55
    exact X c21 c35 h60
    exact X c14 c31 h44
    exact X c4 c31 h18
    exact X c14 c30 h43
    exact X c19 c34 h54
    exact X c21 c34 h59
    exact X c4 c19 h16
    rcases f (c 4) with c4|c4|c4
    rcases f (c 22) with c22|c22|c22
    exact X c4 c22 h17
    rcases f (c 14) with c14|c14|c14
    rcases f (c 30) with c30|c30|c30
    exact X c14 c30 h43
    exact X c12 c30 h41
    rcases f (c 19) with c19|c19|c19
    exact X c4 c19 h16
    rcases f (c 34) with c34|c34|c34
    exact X c14 c34 h45
    exact X c19 c34 h54
    exact X c21 c34 h59
    exact X c19 c30 h53
    exact X c14 c22 h42
    rcases f (c 30) with c30|c30|c30
    rcases f (c 31) with c31|c31|c31
    exact X c4 c31 h18
    rcases f (c 36) with c36|c36|c36
    exact X c30 c36 h72
    exact X c36 c31 g
    exact X c21 c36 h61
    exact X c14 c31 h44
    exact X c12 c30 h41
    exact X c14 c30 h43
    exact X c21 c22 h58
    exact X c4 c12 h15
    rcases f (c 19) with c19|c19|c19
    rcases f (c 30) with c30|c30|c30
    exact X c19 c30 h53
    exact X c12 c30 h41
    rcases f (c 34) with c34|c34|c34
    exact X c19 c34 h54
    rcases f (c 14) with c14|c14|c14
    rcases f (c 31) with c31|c31|c31
    exact X c14 c31 h44
    rcases f (c 35) with c35|c35|c35
    exact X c19 c35 h55
    exact X c31 c35 h73
    exact X c21 c35 h60
    exact X c4 c31 h18
    exact X c14 c34 h45
    exact X c14 c30 h43
    exact X c21 c34 h59
    rcases f (c 34) with c34|c34|c34
    rcases f (c 35) with c35|c35|c35
    rcases f (c 31) with c31|c31|c31
    exact X c31 c35 h73
    rcases f (c 14) with c14|c14|c14
    exact X c14 c34 h45
    exact X c14 c31 h44
    rcases f (c 30) with c30|c30|c30
    rcases f (c 36) with c36|c36|c36
    exact X c30 c36 h72
    exact X c36 c31 g
    exact X c21 c36 h61
    exact X c12 c30 h41
    exact X c14 c30 h43
    exact X c4 c31 h18
    exact X c19 c35 h55
    exact X c21 c35 h60
    exact X c19 c34 h54
    exact X c21 c34 h59
    exact X c4 c19 h16
    exact X c12 c21 h40
  exact h11 (e1.symm.trans e2)
