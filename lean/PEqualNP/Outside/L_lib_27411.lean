import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_lib_27411 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 12), (0, 16), (0, 27), (0, 33), (1, 18), (1, 22), (1, 29), (1, 30), (2, 25), (2, 27), (2, 33), (3, 5), (3, 9), (3, 23), (3, 29), (3, 30), (4, 5), (4, 15), (4, 17), (4, 22), (4, 30), (5, 18), (5, 21), (5, 31), (6, 7), (6, 18), (6, 25), (7, 10), (7, 19), (7, 26), (7, 32), (8, 12), (8, 13), (8, 14), (8, 16), (8, 28), (9, 21), (9, 25), (9, 27), (10, 17), (10, 20), (10, 21), (11, 19), (11, 25), (11, 26), (12, 26), (12, 32), (13, 19), (13, 25), (13, 26), (14, 19), (14, 25), (14, 31), (14, 33), (15, 18), (15, 29), (15, 31), (16, 17), (16, 20), (17, 19), (17, 25), (17, 29), (17, 33), (18, 23), (19, 23), (20, 24), (20, 28), (21, 24), (21, 32), (22, 23), (24, 25), (25, 28), (27, 32), (28, 30)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, h⟩
  have h0 : col 0 ≠ col 12 := h (0, 12) (by simp)
  have h1 : col 0 ≠ col 16 := h (0, 16) (by simp)
  have h2 : col 0 ≠ col 27 := h (0, 27) (by simp)
  have h3 : col 0 ≠ col 33 := h (0, 33) (by simp)
  have h4 : col 1 ≠ col 18 := h (1, 18) (by simp)
  have h5 : col 1 ≠ col 22 := h (1, 22) (by simp)
  have h6 : col 1 ≠ col 29 := h (1, 29) (by simp)
  have h7 : col 1 ≠ col 30 := h (1, 30) (by simp)
  have h8 : col 2 ≠ col 25 := h (2, 25) (by simp)
  have h9 : col 2 ≠ col 27 := h (2, 27) (by simp)
  have h10 : col 2 ≠ col 33 := h (2, 33) (by simp)
  have h11 : col 3 ≠ col 5 := h (3, 5) (by simp)
  have h12 : col 3 ≠ col 9 := h (3, 9) (by simp)
  have h13 : col 3 ≠ col 23 := h (3, 23) (by simp)
  have h14 : col 3 ≠ col 29 := h (3, 29) (by simp)
  have h15 : col 3 ≠ col 30 := h (3, 30) (by simp)
  have h16 : col 4 ≠ col 5 := h (4, 5) (by simp)
  have h17 : col 4 ≠ col 15 := h (4, 15) (by simp)
  have h18 : col 4 ≠ col 17 := h (4, 17) (by simp)
  have h19 : col 4 ≠ col 22 := h (4, 22) (by simp)
  have h20 : col 4 ≠ col 30 := h (4, 30) (by simp)
  have h21 : col 5 ≠ col 18 := h (5, 18) (by simp)
  have h22 : col 5 ≠ col 21 := h (5, 21) (by simp)
  have h23 : col 5 ≠ col 31 := h (5, 31) (by simp)
  have h24 : col 6 ≠ col 7 := h (6, 7) (by simp)
  have h25 : col 6 ≠ col 18 := h (6, 18) (by simp)
  have h26 : col 6 ≠ col 25 := h (6, 25) (by simp)
  have h27 : col 7 ≠ col 10 := h (7, 10) (by simp)
  have h28 : col 7 ≠ col 19 := h (7, 19) (by simp)
  have h29 : col 7 ≠ col 26 := h (7, 26) (by simp)
  have h30 : col 7 ≠ col 32 := h (7, 32) (by simp)
  have h31 : col 8 ≠ col 12 := h (8, 12) (by simp)
  have h32 : col 8 ≠ col 13 := h (8, 13) (by simp)
  have h33 : col 8 ≠ col 14 := h (8, 14) (by simp)
  have h34 : col 8 ≠ col 16 := h (8, 16) (by simp)
  have h35 : col 8 ≠ col 28 := h (8, 28) (by simp)
  have h36 : col 9 ≠ col 21 := h (9, 21) (by simp)
  have h37 : col 9 ≠ col 25 := h (9, 25) (by simp)
  have h38 : col 9 ≠ col 27 := h (9, 27) (by simp)
  have h39 : col 10 ≠ col 17 := h (10, 17) (by simp)
  have h40 : col 10 ≠ col 20 := h (10, 20) (by simp)
  have h41 : col 10 ≠ col 21 := h (10, 21) (by simp)
  have h42 : col 11 ≠ col 19 := h (11, 19) (by simp)
  have h43 : col 11 ≠ col 25 := h (11, 25) (by simp)
  have h44 : col 11 ≠ col 26 := h (11, 26) (by simp)
  have h45 : col 12 ≠ col 26 := h (12, 26) (by simp)
  have h46 : col 12 ≠ col 32 := h (12, 32) (by simp)
  have h47 : col 13 ≠ col 19 := h (13, 19) (by simp)
  have h48 : col 13 ≠ col 25 := h (13, 25) (by simp)
  have h49 : col 13 ≠ col 26 := h (13, 26) (by simp)
  have h50 : col 14 ≠ col 19 := h (14, 19) (by simp)
  have h51 : col 14 ≠ col 25 := h (14, 25) (by simp)
  have h52 : col 14 ≠ col 31 := h (14, 31) (by simp)
  have h53 : col 14 ≠ col 33 := h (14, 33) (by simp)
  have h54 : col 15 ≠ col 18 := h (15, 18) (by simp)
  have h55 : col 15 ≠ col 29 := h (15, 29) (by simp)
  have h56 : col 15 ≠ col 31 := h (15, 31) (by simp)
  have h57 : col 16 ≠ col 17 := h (16, 17) (by simp)
  have h58 : col 16 ≠ col 20 := h (16, 20) (by simp)
  have h59 : col 17 ≠ col 19 := h (17, 19) (by simp)
  have h60 : col 17 ≠ col 25 := h (17, 25) (by simp)
  have h61 : col 17 ≠ col 29 := h (17, 29) (by simp)
  have h62 : col 17 ≠ col 33 := h (17, 33) (by simp)
  have h63 : col 18 ≠ col 23 := h (18, 23) (by simp)
  have h64 : col 19 ≠ col 23 := h (19, 23) (by simp)
  have h65 : col 20 ≠ col 24 := h (20, 24) (by simp)
  have h66 : col 20 ≠ col 28 := h (20, 28) (by simp)
  have h67 : col 21 ≠ col 24 := h (21, 24) (by simp)
  have h68 : col 21 ≠ col 32 := h (21, 32) (by simp)
  have h69 : col 22 ≠ col 23 := h (22, 23) (by simp)
  have h70 : col 24 ≠ col 25 := h (24, 25) (by simp)
  have h71 : col 25 ≠ col 28 := h (25, 28) (by simp)
  have h72 : col 27 ≠ col 32 := h (27, 32) (by simp)
  have h73 : col 28 ≠ col 30 := h (28, 30) (by simp)
  have fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h60 (c17.trans c25.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h26 (c6.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h5 (c1.trans c22.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h3 (c0.trans c33.symm)
  exact h62 (c17.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h8 (c2.trans c25.symm)
  exact h9 (c2.trans c27.symm)
  exact h10 (c2.trans c33.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h46 (c12.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h31 (c8.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  exact h36 (c9.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  exact h32 (c8.trans c13.symm)
  exact h33 (c8.trans c14.symm)
  exact h69 (c22.trans c23.symm)
  exact h73 (c28.trans c30.symm)
  exact h6 (c1.trans c29.symm)
  exact h21 (c5.trans c18.symm)
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  exact h65 (c20.trans c24.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h34 (c8.trans c16.symm)
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h72 (c27.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h31 (c8.trans c12.symm)
  exact h49 (c13.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  exact h32 (c8.trans c13.symm)
  exact h33 (c8.trans c14.symm)
  exact h66 (c20.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  exact h58 (c16.trans c20.symm)
  exact h67 (c21.trans c24.symm)
  exact h24 (c6.trans c7.symm)
  exact h36 (c9.trans c21.symm)
  exact h39 (c10.trans c17.symm)
  exact h27 (c7.trans c10.symm)
  exact h55 (c15.trans c29.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h20 (c4.trans c30.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h5 (c1.trans c22.symm)
  exact h15 (c3.trans c30.symm)
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h13 (c3.trans c23.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h5 (c1.trans c22.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 31) with c31 | c31 | c31
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h25 (c6.trans c18.symm)
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h3 (c0.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h8 (c2.trans c25.symm)
  exact h9 (c2.trans c27.symm)
  exact h10 (c2.trans c33.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h3 (c0.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h8 (c2.trans c25.symm)
  exact h9 (c2.trans c27.symm)
  exact h10 (c2.trans c33.symm)
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h72 (c27.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h29 (c7.trans c26.symm)
  exact h45 (c12.trans c26.symm)
  exact h1 (c0.trans c16.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h22 (c5.trans c21.symm)
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h29 (c7.trans c26.symm)
  exact h45 (c12.trans c26.symm)
  exact h1 (c0.trans c16.symm)
  exact h62 (c17.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  exact h22 (c5.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  exact h32 (c8.trans c13.symm)
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  exact h22 (c5.trans c21.symm)
  exact h39 (c10.trans c17.symm)
  exact h27 (c7.trans c10.symm)
  exact h56 (c15.trans c31.symm)
  exact h23 (c5.trans c31.symm)
  exact h69 (c22.trans c23.symm)
  exact h73 (c28.trans c30.symm)
  exact h6 (c1.trans c29.symm)
  exact h54 (c15.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h20 (c4.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  exact h54 (c15.trans c18.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h6 (c1.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h55 (c15.trans c29.symm)
  exact h21 (c5.trans c18.symm)
  exact h5 (c1.trans c22.symm)
  exact h7 (c1.trans c30.symm)
  exact h69 (c22.trans c23.symm)
  exact h73 (c28.trans c30.symm)
  exact h11 (c3.trans c5.symm)
  exact h18 (c4.trans c17.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h55 (c15.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h7 (c1.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  exact h4 (c1.trans c18.symm)
  exact h6 (c1.trans c29.symm)
  exact h54 (c15.trans c18.symm)
  exact h17 (c4.trans c15.symm)
  exact h63 (c18.trans c23.symm)
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  exact h63 (c18.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h27 (c7.trans c10.symm)
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  exact h65 (c20.trans c24.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h34 (c8.trans c16.symm)
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h72 (c27.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h31 (c8.trans c12.symm)
  exact h49 (c13.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  exact h32 (c8.trans c13.symm)
  exact h33 (c8.trans c14.symm)
  exact h66 (c20.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  exact h58 (c16.trans c20.symm)
  exact h67 (c21.trans c24.symm)
  exact h5 (c1.trans c22.symm)
  exact h19 (c4.trans c22.symm)
  exact h25 (c6.trans c18.symm)
  exact h7 (c1.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h17 (c4.trans c15.symm)
  exact h4 (c1.trans c18.symm)
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h13 (c3.trans c23.symm)
  exact h39 (c10.trans c17.symm)
  exact h41 (c10.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h4 (c1.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h5 (c1.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  exact h63 (c18.trans c23.symm)
  exact h7 (c1.trans c30.symm)
  exact h6 (c1.trans c29.symm)
  exact h20 (c4.trans c30.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h26 (c6.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h41 (c10.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h46 (c12.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  exact h58 (c16.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  exact h41 (c10.trans c21.symm)
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h31 (c8.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  exact h73 (c28.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  exact h35 (c8.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 31) with c31 | c31 | c31
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h68 (c21.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  exact h58 (c16.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  exact h41 (c10.trans c21.symm)
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h29 (c7.trans c26.symm)
  exact h45 (c12.trans c26.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h47 (c13.trans c19.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h45 (c12.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h68 (c21.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  exact h66 (c20.trans c28.symm)
  exact h27 (c7.trans c10.symm)
  exact h41 (c10.trans c21.symm)
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h29 (c7.trans c26.symm)
  exact h49 (c13.trans c26.symm)
  exact h33 (c8.trans c14.symm)
  exact h23 (c5.trans c31.symm)
  exact h52 (c14.trans c31.symm)
  exact h62 (c17.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  exact h21 (c5.trans c18.symm)
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  exact h65 (c20.trans c24.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h34 (c8.trans c16.symm)
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h72 (c27.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h31 (c8.trans c12.symm)
  exact h49 (c13.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  exact h32 (c8.trans c13.symm)
  exact h33 (c8.trans c14.symm)
  exact h66 (c20.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  exact h58 (c16.trans c20.symm)
  exact h67 (c21.trans c24.symm)
  exact h24 (c6.trans c7.symm)
  exact h39 (c10.trans c17.symm)
  exact h27 (c7.trans c10.symm)
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  exact h17 (c4.trans c15.symm)
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h13 (c3.trans c23.symm)
  exact h12 (c3.trans c9.symm)
  exact h16 (c4.trans c5.symm)
  exact h59 (c17.trans c19.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h51 (c14.trans c25.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h48 (c13.trans c25.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h43 (c11.trans c25.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  exact h44 (c11.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h3 (c0.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h8 (c2.trans c25.symm)
  exact h9 (c2.trans c27.symm)
  exact h10 (c2.trans c33.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h45 (c12.trans c26.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  exact h66 (c20.trans c28.symm)
  exact h35 (c8.trans c28.symm)
  exact h40 (c10.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h26 (c6.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h3 (c0.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h8 (c2.trans c25.symm)
  exact h9 (c2.trans c27.symm)
  exact h10 (c2.trans c33.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h46 (c12.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h31 (c8.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  exact h36 (c9.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  exact h73 (c28.trans c30.symm)
  exact h5 (c1.trans c22.symm)
  exact h21 (c5.trans c18.symm)
  exact h25 (c6.trans c18.symm)
  exact h28 (c7.trans c19.symm)
  exact h55 (c15.trans c29.symm)
  exact h64 (c19.trans c23.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h20 (c4.trans c30.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h63 (c18.trans c23.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h5 (c1.trans c22.symm)
  exact h13 (c3.trans c23.symm)
  exact h21 (c5.trans c18.symm)
  exact h4 (c1.trans c18.symm)
  exact h15 (c3.trans c30.symm)
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 31) with c31 | c31 | c31
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h5 (c1.trans c22.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h58 (c16.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  exact h44 (c11.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h3 (c0.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h8 (c2.trans c25.symm)
  exact h9 (c2.trans c27.symm)
  exact h10 (c2.trans c33.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h45 (c12.trans c26.symm)
  exact h32 (c8.trans c13.symm)
  exact h34 (c8.trans c16.symm)
  exact h66 (c20.trans c28.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h25 (c6.trans c18.symm)
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h3 (c0.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h8 (c2.trans c25.symm)
  exact h9 (c2.trans c27.symm)
  exact h10 (c2.trans c33.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h3 (c0.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h8 (c2.trans c25.symm)
  exact h9 (c2.trans c27.symm)
  exact h10 (c2.trans c33.symm)
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h72 (c27.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h29 (c7.trans c26.symm)
  exact h45 (c12.trans c26.symm)
  exact h1 (c0.trans c16.symm)
  exact h22 (c5.trans c21.symm)
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  exact h22 (c5.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  exact h28 (c7.trans c19.symm)
  exact h73 (c28.trans c30.symm)
  exact h55 (c15.trans c29.symm)
  exact h6 (c1.trans c29.symm)
  exact h63 (c18.trans c23.symm)
  exact h21 (c5.trans c18.symm)
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h63 (c18.trans c23.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  exact h54 (c15.trans c18.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h20 (c4.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  exact h14 (c3.trans c29.symm)
  exact h55 (c15.trans c29.symm)
  exact h21 (c5.trans c18.symm)
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  exact h11 (c3.trans c5.symm)
  exact h52 (c14.trans c31.symm)
  exact h23 (c5.trans c31.symm)
  exact h18 (c4.trans c17.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 31) with c31 | c31 | c31
  exact h23 (c5.trans c31.symm)
  exact h52 (c14.trans c31.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h7 (c1.trans c30.symm)
  exact h5 (c1.trans c22.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h55 (c15.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h6 (c1.trans c29.symm)
  exact h54 (c15.trans c18.symm)
  exact h17 (c4.trans c15.symm)
  exact h4 (c1.trans c18.symm)
  exact h19 (c4.trans c22.symm)
  exact h15 (c3.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  exact h54 (c15.trans c18.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h26 (c6.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  exact h25 (c6.trans c18.symm)
  exact h17 (c4.trans c15.symm)
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h28 (c7.trans c19.symm)
  exact h39 (c10.trans c17.symm)
  exact h41 (c10.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h5 (c1.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  exact h7 (c1.trans c30.symm)
  exact h6 (c1.trans c29.symm)
  exact h20 (c4.trans c30.symm)
  exact h64 (c19.trans c23.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  exact h44 (c11.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h45 (c12.trans c26.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  exact h66 (c20.trans c28.symm)
  exact h35 (c8.trans c28.symm)
  exact h40 (c10.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h26 (c6.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h63 (c18.trans c23.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h41 (c10.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h46 (c12.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  exact h58 (c16.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  exact h41 (c10.trans c21.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h31 (c8.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  exact h73 (c28.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  exact h35 (c8.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  exact h13 (c3.trans c23.symm)
  exact h21 (c5.trans c18.symm)
  exact h25 (c6.trans c18.symm)
  exact h28 (c7.trans c19.symm)
  exact h17 (c4.trans c15.symm)
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h12 (c3.trans c9.symm)
  exact h16 (c4.trans c5.symm)
  exact h42 (c11.trans c19.symm)
  exact h47 (c13.trans c19.symm)
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c18.symm)
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  exact h73 (c28.trans c30.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  exact h69 (c22.trans c23.symm)
  rcases fin3 (col 31) with c31 | c31 | c31
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  exact h66 (c20.trans c28.symm)
  exact h36 (c9.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h3 (c0.trans c33.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h68 (c21.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h36 (c9.trans c21.symm)
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h45 (c12.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  exact h0 (c0.trans c12.symm)
  exact h53 (c14.trans c33.symm)
  exact h62 (c17.trans c33.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h8 (c2.trans c25.symm)
  exact h10 (c2.trans c33.symm)
  exact h9 (c2.trans c27.symm)
  exact h53 (c14.trans c33.symm)
  exact h38 (c9.trans c27.symm)
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h8 (c2.trans c25.symm)
  exact h10 (c2.trans c33.symm)
  exact h9 (c2.trans c27.symm)
  exact h53 (c14.trans c33.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h72 (c27.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h45 (c12.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  exact h0 (c0.trans c12.symm)
  exact h67 (c21.trans c24.symm)
  exact h36 (c9.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h50 (c14.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h47 (c13.trans c19.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  exact h66 (c20.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  exact h35 (c8.trans c28.symm)
  exact h24 (c6.trans c7.symm)
  exact h23 (c5.trans c31.symm)
  exact h56 (c15.trans c31.symm)
  exact h5 (c1.trans c22.symm)
  exact h7 (c1.trans c30.symm)
  exact h21 (c5.trans c18.symm)
  exact h54 (c15.trans c18.symm)
  exact h61 (c17.trans c29.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h20 (c4.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  exact h73 (c28.trans c30.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h4 (c1.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h6 (c1.trans c29.symm)
  exact h55 (c15.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h54 (c15.trans c18.symm)
  exact h7 (c1.trans c30.symm)
  exact h5 (c1.trans c22.symm)
  exact h15 (c3.trans c30.symm)
  exact h13 (c3.trans c23.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h26 (c6.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h50 (c14.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h47 (c13.trans c19.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h45 (c12.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h72 (c27.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h0 (c0.trans c12.symm)
  exact h29 (c7.trans c26.symm)
  exact h49 (c13.trans c26.symm)
  exact h35 (c8.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  exact h65 (c20.trans c24.symm)
  exact h22 (c5.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c18.symm)
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  exact h73 (c28.trans c30.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  exact h69 (c22.trans c23.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h8 (c2.trans c25.symm)
  exact h10 (c2.trans c33.symm)
  exact h9 (c2.trans c27.symm)
  exact h62 (c17.trans c33.symm)
  exact h38 (c9.trans c27.symm)
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h50 (c14.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h47 (c13.trans c19.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h0 (c0.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  exact h66 (c20.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  exact h35 (c8.trans c28.symm)
  exact h5 (c1.trans c22.symm)
  exact h7 (c1.trans c30.symm)
  exact h25 (c6.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  exact h24 (c6.trans c7.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h20 (c4.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h5 (c1.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h7 (c1.trans c30.symm)
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h55 (c15.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h26 (c6.trans c25.symm)
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h50 (c14.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h47 (c13.trans c19.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h45 (c12.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h72 (c27.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h0 (c0.trans c12.symm)
  exact h29 (c7.trans c26.symm)
  exact h49 (c13.trans c26.symm)
  exact h35 (c8.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  exact h65 (c20.trans c24.symm)
  exact h19 (c4.trans c22.symm)
  exact h5 (c1.trans c22.symm)
  exact h24 (c6.trans c7.symm)
  exact h15 (c3.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  exact h63 (c18.trans c23.symm)
  exact h41 (c10.trans c21.symm)
  exact h39 (c10.trans c17.symm)
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  exact h63 (c18.trans c23.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h7 (c1.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h6 (c1.trans c29.symm)
  exact h4 (c1.trans c18.symm)
  exact h14 (c3.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  exact h54 (c15.trans c18.symm)
  exact h13 (c3.trans c23.symm)
  exact h12 (c3.trans c9.symm)
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  exact h63 (c18.trans c23.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h5 (c1.trans c22.symm)
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h21 (c5.trans c18.symm)
  exact h6 (c1.trans c29.symm)
  exact h7 (c1.trans c30.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h55 (c15.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h26 (c6.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h50 (c14.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h47 (c13.trans c19.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h45 (c12.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h72 (c27.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h0 (c0.trans c12.symm)
  exact h29 (c7.trans c26.symm)
  exact h49 (c13.trans c26.symm)
  exact h35 (c8.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  exact h65 (c20.trans c24.symm)
  exact h22 (c5.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 31) with c31 | c31 | c31
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h3 (c0.trans c33.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  exact h41 (c10.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h22 (c5.trans c21.symm)
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h45 (c12.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  exact h0 (c0.trans c12.symm)
  exact h57 (c16.trans c17.symm)
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h3 (c0.trans c33.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  exact h41 (c10.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h22 (c5.trans c21.symm)
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h35 (c8.trans c28.symm)
  exact h31 (c8.trans c12.symm)
  exact h49 (c13.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  exact h32 (c8.trans c13.symm)
  exact h52 (c14.trans c31.symm)
  exact h23 (c5.trans c31.symm)
  exact h53 (c14.trans c33.symm)
  exact h62 (c17.trans c33.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  exact h41 (c10.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h22 (c5.trans c21.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h47 (c13.trans c19.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h0 (c0.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h15 (c3.trans c30.symm)
  exact h73 (c28.trans c30.symm)
  exact h22 (c5.trans c21.symm)
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  exact h66 (c20.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  exact h33 (c8.trans c14.symm)
  exact h25 (c6.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  exact h24 (c6.trans c7.symm)
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  exact h11 (c3.trans c5.symm)
  exact h18 (c4.trans c17.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h51 (c14.trans c25.symm)
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h48 (c13.trans c25.symm)
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h43 (c11.trans c25.symm)
  exact h42 (c11.trans c19.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 31) with c31 | c31 | c31
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c18.symm)
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  exact h73 (c28.trans c30.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h8 (c2.trans c25.symm)
  exact h10 (c2.trans c33.symm)
  exact h9 (c2.trans c27.symm)
  exact h53 (c14.trans c33.symm)
  exact h38 (c9.trans c27.symm)
  exact h46 (c12.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  exact h44 (c11.trans c26.symm)
  exact h34 (c8.trans c16.symm)
  exact h32 (c8.trans c13.symm)
  exact h57 (c16.trans c17.symm)
  exact h40 (c10.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  exact h39 (c10.trans c17.symm)
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h8 (c2.trans c25.symm)
  exact h10 (c2.trans c33.symm)
  exact h9 (c2.trans c27.symm)
  exact h53 (c14.trans c33.symm)
  exact h38 (c9.trans c27.symm)
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h8 (c2.trans c25.symm)
  exact h10 (c2.trans c33.symm)
  exact h9 (c2.trans c27.symm)
  exact h53 (c14.trans c33.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h72 (c27.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h45 (c12.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  exact h0 (c0.trans c12.symm)
  exact h67 (c21.trans c24.symm)
  exact h36 (c9.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  exact h66 (c20.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  exact h32 (c8.trans c13.symm)
  exact h24 (c6.trans c7.symm)
  exact h5 (c1.trans c22.symm)
  exact h7 (c1.trans c30.symm)
  exact h61 (c17.trans c29.symm)
  exact h21 (c5.trans c18.symm)
  exact h63 (c18.trans c23.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h63 (c18.trans c23.symm)
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h20 (c4.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h4 (c1.trans c18.symm)
  exact h55 (c15.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h54 (c15.trans c18.symm)
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  exact h12 (c3.trans c9.symm)
  exact h23 (c5.trans c31.symm)
  exact h52 (c14.trans c31.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h8 (c2.trans c25.symm)
  exact h10 (c2.trans c33.symm)
  exact h9 (c2.trans c27.symm)
  exact h53 (c14.trans c33.symm)
  exact h38 (c9.trans c27.symm)
  exact h46 (c12.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  exact h35 (c8.trans c28.symm)
  exact h66 (c20.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  exact h32 (c8.trans c13.symm)
  exact h44 (c11.trans c26.symm)
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h39 (c10.trans c17.symm)
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c18.symm)
  exact h5 (c1.trans c22.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  exact h73 (c28.trans c30.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h8 (c2.trans c25.symm)
  exact h10 (c2.trans c33.symm)
  exact h9 (c2.trans c27.symm)
  exact h53 (c14.trans c33.symm)
  exact h38 (c9.trans c27.symm)
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h0 (c0.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  exact h66 (c20.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  exact h32 (c8.trans c13.symm)
  exact h7 (c1.trans c30.symm)
  exact h25 (c6.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  exact h24 (c6.trans c7.symm)
  exact h69 (c22.trans c23.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h20 (c4.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h63 (c18.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h5 (c1.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h4 (c1.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  exact h7 (c1.trans c30.symm)
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 31) with c31 | c31 | c31
  exact h23 (c5.trans c31.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h27 (c7.trans c10.symm)
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h55 (c15.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h26 (c6.trans c25.symm)
  exact h25 (c6.trans c18.symm)
  exact h24 (c6.trans c7.symm)
  exact h54 (c15.trans c18.symm)
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  exact h41 (c10.trans c21.symm)
  exact h39 (c10.trans c17.symm)
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h55 (c15.trans c29.symm)
  exact h6 (c1.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  exact h54 (c15.trans c18.symm)
  exact h5 (c1.trans c22.symm)
  exact h20 (c4.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  exact h12 (c3.trans c9.symm)
  exact h52 (c14.trans c31.symm)
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h5 (c1.trans c22.symm)
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h6 (c1.trans c29.symm)
  exact h7 (c1.trans c30.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h55 (c15.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  exact h35 (c8.trans c28.symm)
  exact h66 (c20.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  exact h32 (c8.trans c13.symm)
  exact h44 (c11.trans c26.symm)
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h39 (c10.trans c17.symm)
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h63 (c18.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  exact h41 (c10.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h22 (c5.trans c21.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h71 (c25.trans c28.symm)
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h0 (c0.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h15 (c3.trans c30.symm)
  exact h73 (c28.trans c30.symm)
  exact h22 (c5.trans c21.symm)
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  exact h66 (c20.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  exact h32 (c8.trans c13.symm)
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h25 (c6.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  exact h24 (c6.trans c7.symm)
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  exact h11 (c3.trans c5.symm)
  exact h18 (c4.trans c17.symm)
  exact h59 (c17.trans c19.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h59 (c17.trans c19.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  exact h18 (c4.trans c17.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h7 (c1.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h5 (c1.trans c22.symm)
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h38 (c9.trans c27.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h62 (c17.trans c33.symm)
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c27.symm)
  exact h8 (c2.trans c25.symm)
  exact h10 (c2.trans c33.symm)
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  exact h41 (c10.trans c21.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h12 (c3.trans c9.symm)
  exact h36 (c9.trans c21.symm)
  exact h40 (c10.trans c20.symm)
  exact h34 (c8.trans c16.symm)
  exact h47 (c13.trans c19.symm)
  exact h32 (c8.trans c13.symm)
  exact h50 (c14.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  exact h13 (c3.trans c23.symm)
  exact h69 (c22.trans c23.symm)
  exact h71 (c25.trans c28.symm)
  exact h73 (c28.trans c30.symm)
  exact h4 (c1.trans c18.symm)
  exact h6 (c1.trans c29.symm)
  exact h25 (c6.trans c18.symm)
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h65 (c20.trans c24.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h35 (c8.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h49 (c13.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h45 (c12.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  exact h29 (c7.trans c26.symm)
  exact h47 (c13.trans c19.symm)
  exact h32 (c8.trans c13.symm)
  exact h50 (c14.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  exact h71 (c25.trans c28.symm)
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h26 (c6.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  exact h12 (c3.trans c9.symm)
  exact h36 (c9.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h17 (c4.trans c15.symm)
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h7 (c1.trans c30.symm)
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  exact h5 (c1.trans c22.symm)
  exact h20 (c4.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h14 (c3.trans c29.symm)
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h5 (c1.trans c22.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h54 (c15.trans c18.symm)
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h6 (c1.trans c29.symm)
  exact h55 (c15.trans c29.symm)
  exact h4 (c1.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  exact h7 (c1.trans c30.symm)
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h71 (c25.trans c28.symm)
  exact h73 (c28.trans c30.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h54 (c15.trans c18.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h7 (c1.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h5 (c1.trans c22.symm)
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 31) with c31 | c31 | c31
  exact h56 (c15.trans c31.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h36 (c9.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h0 (c0.trans c12.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c27.symm)
  exact h8 (c2.trans c25.symm)
  exact h10 (c2.trans c33.symm)
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h38 (c9.trans c27.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c27.symm)
  exact h8 (c2.trans c25.symm)
  exact h10 (c2.trans c33.symm)
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h62 (c17.trans c33.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h0 (c0.trans c12.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h36 (c9.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h68 (c21.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  exact h46 (c12.trans c32.symm)
  exact h45 (c12.trans c26.symm)
  exact h3 (c0.trans c33.symm)
  exact h1 (c0.trans c16.symm)
  exact h53 (c14.trans c33.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h65 (c20.trans c24.symm)
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h40 (c10.trans c20.symm)
  exact h34 (c8.trans c16.symm)
  exact h47 (c13.trans c19.symm)
  exact h32 (c8.trans c13.symm)
  exact h50 (c14.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h36 (c9.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h65 (c20.trans c24.symm)
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h23 (c5.trans c31.symm)
  exact h13 (c3.trans c23.symm)
  exact h69 (c22.trans c23.symm)
  exact h71 (c25.trans c28.symm)
  exact h73 (c28.trans c30.symm)
  exact h4 (c1.trans c18.symm)
  exact h6 (c1.trans c29.symm)
  exact h21 (c5.trans c18.symm)
  exact h17 (c4.trans c15.symm)
  exact h55 (c15.trans c29.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  exact h5 (c1.trans c22.symm)
  exact h19 (c4.trans c22.symm)
  exact h13 (c3.trans c23.symm)
  exact h63 (c18.trans c23.symm)
  exact h6 (c1.trans c29.symm)
  exact h15 (c3.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h40 (c10.trans c20.symm)
  exact h58 (c16.trans c20.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h73 (c28.trans c30.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h15 (c3.trans c30.symm)
  exact h40 (c10.trans c20.symm)
  exact h71 (c25.trans c28.symm)
  exact h35 (c8.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h47 (c13.trans c19.symm)
  exact h32 (c8.trans c13.symm)
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h62 (c17.trans c33.symm)
  rcases fin3 (col 31) with c31 | c31 | c31
  exact h23 (c5.trans c31.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h32 (c8.trans c13.symm)
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h35 (c8.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h40 (c10.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  exact h41 (c10.trans c21.symm)
  exact h46 (c12.trans c32.symm)
  exact h3 (c0.trans c33.symm)
  exact h0 (c0.trans c12.symm)
  exact h49 (c13.trans c26.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h0 (c0.trans c12.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h40 (c10.trans c20.symm)
  exact h58 (c16.trans c20.symm)
  exact h41 (c10.trans c21.symm)
  exact h46 (c12.trans c32.symm)
  exact h45 (c12.trans c26.symm)
  exact h3 (c0.trans c33.symm)
  exact h1 (c0.trans c16.symm)
  exact h33 (c8.trans c14.symm)
  exact h52 (c14.trans c31.symm)
  exact h53 (c14.trans c33.symm)
  exact h25 (c6.trans c18.symm)
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h65 (c20.trans c24.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h35 (c8.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h49 (c13.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h45 (c12.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  exact h29 (c7.trans c26.symm)
  exact h47 (c13.trans c19.symm)
  exact h32 (c8.trans c13.symm)
  exact h50 (c14.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  exact h71 (c25.trans c28.symm)
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h26 (c6.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  exact h27 (c7.trans c10.symm)
  exact h19 (c4.trans c22.symm)
  exact h55 (c15.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  exact h14 (c3.trans c29.symm)
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h54 (c15.trans c18.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  exact h6 (c1.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  exact h21 (c5.trans c18.symm)
  exact h63 (c18.trans c23.symm)
  exact h22 (c5.trans c21.symm)
  exact h36 (c9.trans c21.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h36 (c9.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h63 (c18.trans c23.symm)
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c6.trans c7.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h5 (c1.trans c22.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h65 (c20.trans c24.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h35 (c8.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h49 (c13.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h45 (c12.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  exact h29 (c7.trans c26.symm)
  exact h47 (c13.trans c19.symm)
  exact h32 (c8.trans c13.symm)
  exact h50 (c14.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  exact h71 (c25.trans c28.symm)
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h19 (c4.trans c22.symm)
  exact h26 (c6.trans c25.symm)
  exact h25 (c6.trans c18.symm)
  exact h15 (c3.trans c30.symm)
  exact h55 (c15.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  exact h6 (c1.trans c29.symm)
  exact h4 (c1.trans c18.symm)
  exact h14 (c3.trans c29.symm)
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  exact h41 (c10.trans c21.symm)
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 4) with c4 | c4 | c4
  exact h18 (c4.trans c17.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h7 (c1.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h38 (c9.trans c27.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c27.symm)
  exact h8 (c2.trans c25.symm)
  exact h10 (c2.trans c33.symm)
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  exact h41 (c10.trans c21.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h12 (c3.trans c9.symm)
  exact h36 (c9.trans c21.symm)
  exact h40 (c10.trans c20.symm)
  exact h34 (c8.trans c16.symm)
  exact h71 (c25.trans c28.symm)
  exact h73 (c28.trans c30.symm)
  exact h4 (c1.trans c18.symm)
  exact h5 (c1.trans c22.symm)
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h39 (c10.trans c17.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h44 (c11.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h38 (c9.trans c27.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c27.symm)
  exact h8 (c2.trans c25.symm)
  exact h10 (c2.trans c33.symm)
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h66 (c20.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  exact h35 (c8.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h40 (c10.trans c20.symm)
  exact h34 (c8.trans c16.symm)
  exact h41 (c10.trans c21.symm)
  exact h28 (c7.trans c19.symm)
  exact h17 (c4.trans c15.symm)
  exact h55 (c15.trans c29.symm)
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h7 (c1.trans c30.symm)
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  exact h5 (c1.trans c22.symm)
  exact h63 (c18.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  exact h4 (c1.trans c18.symm)
  exact h20 (c4.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h14 (c3.trans c29.symm)
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 31) with c31 | c31 | c31
  exact h52 (c14.trans c31.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h54 (c15.trans c18.symm)
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c18.symm)
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  exact h55 (c15.trans c29.symm)
  exact h63 (c18.trans c23.symm)
  exact h21 (c5.trans c18.symm)
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h63 (c18.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h7 (c1.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h5 (c1.trans c22.symm)
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h36 (c9.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h0 (c0.trans c12.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c27.symm)
  exact h8 (c2.trans c25.symm)
  exact h10 (c2.trans c33.symm)
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h38 (c9.trans c27.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c27.symm)
  exact h8 (c2.trans c25.symm)
  exact h10 (c2.trans c33.symm)
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h65 (c20.trans c24.symm)
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h40 (c10.trans c20.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h39 (c10.trans c17.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h44 (c11.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h38 (c9.trans c27.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c27.symm)
  exact h8 (c2.trans c25.symm)
  exact h10 (c2.trans c33.symm)
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h45 (c12.trans c26.symm)
  exact h34 (c8.trans c16.symm)
  exact h40 (c10.trans c20.symm)
  exact h28 (c7.trans c19.symm)
  exact h71 (c25.trans c28.symm)
  exact h73 (c28.trans c30.symm)
  exact h17 (c4.trans c15.symm)
  exact h55 (c15.trans c29.symm)
  exact h4 (c1.trans c18.symm)
  exact h6 (c1.trans c29.symm)
  exact h21 (c5.trans c18.symm)
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  exact h11 (c3.trans c5.symm)
  exact h23 (c5.trans c31.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  exact h5 (c1.trans c22.symm)
  exact h19 (c4.trans c22.symm)
  exact h6 (c1.trans c29.symm)
  exact h15 (c3.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h40 (c10.trans c20.symm)
  exact h58 (c16.trans c20.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h73 (c28.trans c30.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h15 (c3.trans c30.symm)
  exact h40 (c10.trans c20.symm)
  exact h71 (c25.trans c28.symm)
  exact h35 (c8.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h19 (c4.trans c22.symm)
  exact h63 (c18.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h39 (c10.trans c17.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h44 (c11.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h66 (c20.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  exact h35 (c8.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h40 (c10.trans c20.symm)
  exact h34 (c8.trans c16.symm)
  exact h41 (c10.trans c21.symm)
  exact h28 (c7.trans c19.symm)
  exact h55 (c15.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  exact h14 (c3.trans c29.symm)
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 31) with c31 | c31 | c31
  exact h52 (c14.trans c31.symm)
  exact h23 (c5.trans c31.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h5 (c1.trans c22.symm)
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h54 (c15.trans c18.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h55 (c15.trans c29.symm)
  exact h6 (c1.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  exact h21 (c5.trans c18.symm)
  exact h4 (c1.trans c18.symm)
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  exact h20 (c4.trans c30.symm)
  exact h64 (c19.trans c23.symm)
  exact h22 (c5.trans c21.symm)
  exact h36 (c9.trans c21.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h36 (c9.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h54 (c15.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  exact h26 (c6.trans c25.symm)
  exact h25 (c6.trans c18.symm)
  exact h55 (c15.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  exact h14 (c3.trans c29.symm)
  exact h27 (c7.trans c10.symm)
  exact h28 (c7.trans c19.symm)
  exact h41 (c10.trans c21.symm)
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  exact h16 (c4.trans c5.symm)
  exact h43 (c11.trans c25.symm)
  exact h42 (c11.trans c19.symm)
  exact h48 (c13.trans c25.symm)
  exact h47 (c13.trans c19.symm)
  exact h51 (c14.trans c25.symm)
  exact h50 (c14.trans c19.symm)
  exact h60 (c17.trans c25.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h50 (c14.trans c19.symm)
  exact h51 (c14.trans c25.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h47 (c13.trans c19.symm)
  exact h48 (c13.trans c25.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h42 (c11.trans c19.symm)
  exact h43 (c11.trans c25.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 31) with c31 | c31 | c31
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h28 (c7.trans c19.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h25 (c6.trans c18.symm)
  exact h26 (c6.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  exact h21 (c5.trans c18.symm)
  exact h54 (c15.trans c18.symm)
  exact h61 (c17.trans c29.symm)
  exact h39 (c10.trans c17.symm)
  exact h22 (c5.trans c21.symm)
  exact h36 (c9.trans c21.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h36 (c9.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h20 (c4.trans c30.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h4 (c1.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h6 (c1.trans c29.symm)
  exact h55 (c15.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h54 (c15.trans c18.symm)
  exact h7 (c1.trans c30.symm)
  exact h5 (c1.trans c22.symm)
  exact h15 (c3.trans c30.symm)
  exact h13 (c3.trans c23.symm)
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  exact h23 (c5.trans c31.symm)
  exact h52 (c14.trans c31.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h35 (c8.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  exact h66 (c20.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h45 (c12.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h72 (c27.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h0 (c0.trans c12.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  exact h32 (c8.trans c13.symm)
  exact h29 (c7.trans c26.symm)
  exact h44 (c11.trans c26.symm)
  exact h22 (c5.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  exact h63 (c18.trans c23.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h35 (c8.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h73 (c28.trans c30.symm)
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h65 (c20.trans c24.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h0 (c0.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h41 (c10.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h22 (c5.trans c21.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  exact h32 (c8.trans c13.symm)
  exact h69 (c22.trans c23.symm)
  exact h21 (c5.trans c18.symm)
  exact h26 (c6.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h20 (c4.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h5 (c1.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h7 (c1.trans c30.symm)
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 31) with c31 | c31 | c31
  exact h23 (c5.trans c31.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h55 (c15.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h73 (c28.trans c30.symm)
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h45 (c12.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h10 (c2.trans c33.symm)
  exact h8 (c2.trans c25.symm)
  exact h9 (c2.trans c27.symm)
  exact h3 (c0.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  exact h12 (c3.trans c9.symm)
  exact h38 (c9.trans c27.symm)
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h29 (c7.trans c26.symm)
  exact h44 (c11.trans c26.symm)
  exact h32 (c8.trans c13.symm)
  exact h58 (c16.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  exact h66 (c20.trans c28.symm)
  exact h27 (c7.trans c10.symm)
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h27 (c7.trans c10.symm)
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h10 (c2.trans c33.symm)
  exact h8 (c2.trans c25.symm)
  exact h9 (c2.trans c27.symm)
  exact h3 (c0.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  exact h12 (c3.trans c9.symm)
  exact h38 (c9.trans c27.symm)
  exact h0 (c0.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h10 (c2.trans c33.symm)
  exact h8 (c2.trans c25.symm)
  exact h9 (c2.trans c27.symm)
  exact h3 (c0.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h29 (c7.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  exact h0 (c0.trans c12.symm)
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  exact h12 (c3.trans c9.symm)
  exact h36 (c9.trans c21.symm)
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  exact h66 (c20.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  exact h32 (c8.trans c13.symm)
  exact h25 (c6.trans c18.symm)
  exact h24 (c6.trans c7.symm)
  exact h19 (c4.trans c22.symm)
  exact h5 (c1.trans c22.symm)
  exact h15 (c3.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  exact h63 (c18.trans c23.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  exact h63 (c18.trans c23.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h7 (c1.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h6 (c1.trans c29.symm)
  exact h4 (c1.trans c18.symm)
  exact h14 (c3.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  exact h54 (c15.trans c18.symm)
  exact h13 (c3.trans c23.symm)
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  exact h52 (c14.trans c31.symm)
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  exact h63 (c18.trans c23.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h5 (c1.trans c22.symm)
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h21 (c5.trans c18.symm)
  exact h6 (c1.trans c29.symm)
  exact h7 (c1.trans c30.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h55 (c15.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h35 (c8.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  exact h66 (c20.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h45 (c12.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h10 (c2.trans c33.symm)
  exact h8 (c2.trans c25.symm)
  exact h9 (c2.trans c27.symm)
  exact h3 (c0.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  exact h12 (c3.trans c9.symm)
  exact h38 (c9.trans c27.symm)
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  exact h32 (c8.trans c13.symm)
  exact h29 (c7.trans c26.symm)
  exact h44 (c11.trans c26.symm)
  exact h22 (c5.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h5 (c1.trans c22.symm)
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h73 (c28.trans c30.symm)
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h36 (c9.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h10 (c2.trans c33.symm)
  exact h8 (c2.trans c25.symm)
  exact h9 (c2.trans c27.symm)
  exact h3 (c0.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  exact h12 (c3.trans c9.symm)
  exact h38 (c9.trans c27.symm)
  exact h0 (c0.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  exact h66 (c20.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  exact h32 (c8.trans c13.symm)
  exact h15 (c3.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  exact h21 (c5.trans c18.symm)
  exact h26 (c6.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  exact h11 (c3.trans c5.symm)
  exact h18 (c4.trans c17.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c18.symm)
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h25 (c6.trans c18.symm)
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h66 (c20.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h33 (c8.trans c14.symm)
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h32 (c8.trans c13.symm)
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  exact h49 (c13.trans c26.symm)
  exact h34 (c8.trans c16.symm)
  exact h35 (c8.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  exact h40 (c10.trans c20.symm)
  exact h65 (c20.trans c24.symm)
  exact h5 (c1.trans c22.symm)
  exact h27 (c7.trans c10.symm)
  exact h24 (c6.trans c7.symm)
  exact h7 (c1.trans c30.symm)
  exact h61 (c17.trans c29.symm)
  exact h21 (c5.trans c18.symm)
  exact h63 (c18.trans c23.symm)
  exact h39 (c10.trans c17.symm)
  exact h22 (c5.trans c21.symm)
  exact h36 (c9.trans c21.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h36 (c9.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h63 (c18.trans c23.symm)
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h20 (c4.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h4 (c1.trans c18.symm)
  exact h55 (c15.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h54 (c15.trans c18.symm)
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h66 (c20.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h33 (c8.trans c14.symm)
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h32 (c8.trans c13.symm)
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  exact h49 (c13.trans c26.symm)
  exact h34 (c8.trans c16.symm)
  exact h35 (c8.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  exact h40 (c10.trans c20.symm)
  exact h65 (c20.trans c24.symm)
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h39 (c10.trans c17.symm)
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 31) with c31 | c31 | c31
  exact h52 (c14.trans c31.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h65 (c20.trans c24.symm)
  exact h27 (c7.trans c10.symm)
  exact h68 (c21.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  exact h30 (c7.trans c32.symm)
  exact h29 (c7.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  exact h0 (c0.trans c12.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h49 (c13.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h65 (c20.trans c24.symm)
  exact h27 (c7.trans c10.symm)
  exact h68 (c21.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  exact h30 (c7.trans c32.symm)
  exact h71 (c25.trans c28.symm)
  exact h35 (c8.trans c28.symm)
  exact h45 (c12.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  exact h29 (c7.trans c26.symm)
  exact h47 (c13.trans c19.symm)
  exact h32 (c8.trans c13.symm)
  exact h23 (c5.trans c31.symm)
  exact h62 (c17.trans c33.symm)
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h32 (c8.trans c13.symm)
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h35 (c8.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h73 (c28.trans c30.symm)
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h65 (c20.trans c24.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h0 (c0.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h41 (c10.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h22 (c5.trans c21.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  exact h33 (c8.trans c14.symm)
  exact h21 (c5.trans c18.symm)
  exact h26 (c6.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  exact h69 (c22.trans c23.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h20 (c4.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h63 (c18.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h5 (c1.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h4 (c1.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  exact h7 (c1.trans c30.symm)
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h55 (c15.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h73 (c28.trans c30.symm)
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h69 (c22.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 31) with c31 | c31 | c31
  exact h23 (c5.trans c31.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h40 (c10.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  exact h12 (c3.trans c9.symm)
  exact h36 (c9.trans c21.symm)
  exact h39 (c10.trans c17.symm)
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h33 (c8.trans c14.symm)
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h32 (c8.trans c13.symm)
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h67 (c21.trans c24.symm)
  exact h27 (c7.trans c10.symm)
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h12 (c3.trans c9.symm)
  exact h36 (c9.trans c21.symm)
  exact h30 (c7.trans c32.symm)
  exact h29 (c7.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  exact h0 (c0.trans c12.symm)
  exact h62 (c17.trans c33.symm)
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h10 (c2.trans c33.symm)
  exact h8 (c2.trans c25.symm)
  exact h9 (c2.trans c27.symm)
  exact h3 (c0.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  exact h12 (c3.trans c9.symm)
  exact h38 (c9.trans c27.symm)
  exact h0 (c0.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h10 (c2.trans c33.symm)
  exact h8 (c2.trans c25.symm)
  exact h9 (c2.trans c27.symm)
  exact h3 (c0.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h29 (c7.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  exact h0 (c0.trans c12.symm)
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  exact h12 (c3.trans c9.symm)
  exact h36 (c9.trans c21.symm)
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  exact h66 (c20.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  exact h35 (c8.trans c28.symm)
  exact h25 (c6.trans c18.symm)
  exact h24 (c6.trans c7.symm)
  exact h56 (c15.trans c31.symm)
  exact h19 (c4.trans c22.symm)
  exact h5 (c1.trans c22.symm)
  exact h15 (c3.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  exact h54 (c15.trans c18.symm)
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h73 (c28.trans c30.symm)
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h55 (c15.trans c29.symm)
  exact h6 (c1.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  exact h54 (c15.trans c18.symm)
  exact h5 (c1.trans c22.symm)
  exact h20 (c4.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  exact h37 (c9.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h5 (c1.trans c22.symm)
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h6 (c1.trans c29.symm)
  exact h7 (c1.trans c30.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h55 (c15.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h36 (c9.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h66 (c20.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h33 (c8.trans c14.symm)
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h32 (c8.trans c13.symm)
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  exact h49 (c13.trans c26.symm)
  exact h34 (c8.trans c16.symm)
  exact h35 (c8.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  exact h40 (c10.trans c20.symm)
  exact h65 (c20.trans c24.symm)
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h39 (c10.trans c17.symm)
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h73 (c28.trans c30.symm)
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h69 (c22.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h33 (c8.trans c14.symm)
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h32 (c8.trans c13.symm)
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h36 (c9.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h10 (c2.trans c33.symm)
  exact h8 (c2.trans c25.symm)
  exact h9 (c2.trans c27.symm)
  exact h3 (c0.trans c33.symm)
  exact h62 (c17.trans c33.symm)
  exact h12 (c3.trans c9.symm)
  exact h38 (c9.trans c27.symm)
  exact h0 (c0.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  exact h66 (c20.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  exact h35 (c8.trans c28.symm)
  exact h19 (c4.trans c22.symm)
  exact h5 (c1.trans c22.symm)
  exact h15 (c3.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  exact h21 (c5.trans c18.symm)
  exact h26 (c6.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  exact h11 (c3.trans c5.symm)
  exact h18 (c4.trans c17.symm)
  exact h59 (c17.trans c19.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h59 (c17.trans c19.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 4) with c4 | c4 | c4
  exact h18 (c4.trans c17.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h73 (c28.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  exact h41 (c10.trans c21.symm)
  exact h58 (c16.trans c20.symm)
  exact h35 (c8.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h58 (c16.trans c20.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h41 (c10.trans c21.symm)
  exact h34 (c8.trans c16.symm)
  exact h13 (c3.trans c23.symm)
  exact h63 (c18.trans c23.symm)
  exact h26 (c6.trans c25.symm)
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h44 (c11.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h66 (c20.trans c28.symm)
  exact h35 (c8.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  exact h40 (c10.trans c20.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h34 (c8.trans c16.symm)
  exact h45 (c12.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  exact h29 (c7.trans c26.symm)
  exact h27 (c7.trans c10.symm)
  exact h17 (c4.trans c15.symm)
  exact h55 (c15.trans c29.symm)
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h7 (c1.trans c30.symm)
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  exact h5 (c1.trans c22.symm)
  exact h20 (c4.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h14 (c3.trans c29.symm)
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 31) with c31 | c31 | c31
  exact h52 (c14.trans c31.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h5 (c1.trans c22.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h54 (c15.trans c18.symm)
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h6 (c1.trans c29.symm)
  exact h55 (c15.trans c29.symm)
  exact h4 (c1.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  exact h7 (c1.trans c30.symm)
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h36 (c9.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h39 (c10.trans c17.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h54 (c15.trans c18.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  exact h25 (c6.trans c18.symm)
  exact h26 (c6.trans c25.symm)
  exact h21 (c5.trans c18.symm)
  exact h17 (c4.trans c15.symm)
  exact h55 (c15.trans c29.symm)
  exact h28 (c7.trans c19.symm)
  exact h27 (c7.trans c10.symm)
  exact h22 (c5.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  exact h11 (c3.trans c5.symm)
  exact h23 (c5.trans c31.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  exact h5 (c1.trans c22.symm)
  exact h19 (c4.trans c22.symm)
  exact h13 (c3.trans c23.symm)
  exact h63 (c18.trans c23.symm)
  exact h6 (c1.trans c29.symm)
  exact h15 (c3.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  exact h36 (c9.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  exact h41 (c10.trans c21.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c27.symm)
  exact h10 (c2.trans c33.symm)
  exact h8 (c2.trans c25.symm)
  exact h3 (c0.trans c33.symm)
  exact h12 (c3.trans c9.symm)
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h40 (c10.trans c20.symm)
  exact h34 (c8.trans c16.symm)
  exact h73 (c28.trans c30.symm)
  exact h71 (c25.trans c28.symm)
  exact h15 (c3.trans c30.symm)
  exact h5 (c1.trans c22.symm)
  exact h4 (c1.trans c18.symm)
  exact h26 (c6.trans c25.symm)
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h44 (c11.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h66 (c20.trans c28.symm)
  exact h35 (c8.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  exact h40 (c10.trans c20.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c27.symm)
  exact h10 (c2.trans c33.symm)
  exact h8 (c2.trans c25.symm)
  exact h3 (c0.trans c33.symm)
  exact h12 (c3.trans c9.symm)
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h30 (c7.trans c32.symm)
  exact h34 (c8.trans c16.symm)
  exact h45 (c12.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  exact h29 (c7.trans c26.symm)
  exact h27 (c7.trans c10.symm)
  exact h19 (c4.trans c22.symm)
  exact h55 (c15.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  exact h14 (c3.trans c29.symm)
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 31) with c31 | c31 | c31
  exact h52 (c14.trans c31.symm)
  exact h23 (c5.trans c31.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h54 (c15.trans c18.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  exact h6 (c1.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  exact h21 (c5.trans c18.symm)
  exact h63 (c18.trans c23.symm)
  exact h37 (c9.trans c25.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h63 (c18.trans c23.symm)
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h5 (c1.trans c22.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c27.symm)
  exact h10 (c2.trans c33.symm)
  exact h8 (c2.trans c25.symm)
  exact h3 (c0.trans c33.symm)
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h65 (c20.trans c24.symm)
  exact h12 (c3.trans c9.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c27.symm)
  exact h10 (c2.trans c33.symm)
  exact h8 (c2.trans c25.symm)
  exact h3 (c0.trans c33.symm)
  exact h12 (c3.trans c9.symm)
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h40 (c10.trans c20.symm)
  exact h34 (c8.trans c16.symm)
  exact h25 (c6.trans c18.symm)
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h32 (c8.trans c13.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h44 (c11.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c27.symm)
  exact h10 (c2.trans c33.symm)
  exact h8 (c2.trans c25.symm)
  exact h3 (c0.trans c33.symm)
  exact h12 (c3.trans c9.symm)
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h30 (c7.trans c32.symm)
  exact h45 (c12.trans c26.symm)
  exact h31 (c8.trans c12.symm)
  exact h29 (c7.trans c26.symm)
  exact h58 (c16.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  exact h19 (c4.trans c22.symm)
  exact h73 (c28.trans c30.symm)
  exact h71 (c25.trans c28.symm)
  exact h15 (c3.trans c30.symm)
  exact h55 (c15.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  exact h6 (c1.trans c29.symm)
  exact h4 (c1.trans c18.symm)
  exact h14 (c3.trans c29.symm)
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  exact h16 (c4.trans c5.symm)
  exact h42 (c11.trans c19.symm)
  exact h43 (c11.trans c25.symm)
  exact h47 (c13.trans c19.symm)
  exact h48 (c13.trans c25.symm)
  exact h50 (c14.trans c19.symm)
  exact h51 (c14.trans c25.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  exact h18 (c4.trans c17.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h73 (c28.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  exact h41 (c10.trans c21.symm)
  exact h58 (c16.trans c20.symm)
  exact h35 (c8.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  exact h32 (c8.trans c13.symm)
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h58 (c16.trans c20.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h41 (c10.trans c21.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h62 (c17.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 31) with c31 | c31 | c31
  exact h23 (c5.trans c31.symm)
  exact h52 (c14.trans c31.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  exact h49 (c13.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h66 (c20.trans c28.symm)
  exact h40 (c10.trans c20.symm)
  exact h68 (c21.trans c32.symm)
  exact h71 (c25.trans c28.symm)
  exact h0 (c0.trans c12.symm)
  exact h3 (c0.trans c33.symm)
  exact h45 (c12.trans c26.symm)
  exact h47 (c13.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h58 (c16.trans c20.symm)
  exact h40 (c10.trans c20.symm)
  exact h68 (c21.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h3 (c0.trans c33.symm)
  exact h34 (c8.trans c16.symm)
  exact h50 (c14.trans c19.symm)
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h39 (c10.trans c17.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h65 (c20.trans c24.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h49 (c13.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h45 (c12.trans c26.symm)
  exact h32 (c8.trans c13.symm)
  exact h47 (c13.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  exact h50 (c14.trans c19.symm)
  exact h34 (c8.trans c16.symm)
  exact h66 (c20.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  exact h40 (c10.trans c20.symm)
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  exact h26 (c6.trans c25.symm)
  exact h41 (c10.trans c21.symm)
  exact h28 (c7.trans c19.symm)
  exact h17 (c4.trans c15.symm)
  exact h55 (c15.trans c29.symm)
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h7 (c1.trans c30.symm)
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  exact h5 (c1.trans c22.symm)
  exact h63 (c18.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  exact h4 (c1.trans c18.symm)
  exact h20 (c4.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h14 (c3.trans c29.symm)
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h54 (c15.trans c18.symm)
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c18.symm)
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  exact h55 (c15.trans c29.symm)
  exact h63 (c18.trans c23.symm)
  exact h21 (c5.trans c18.symm)
  exact h64 (c19.trans c23.symm)
  exact h36 (c9.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h39 (c10.trans c17.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h63 (c18.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h7 (c1.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h5 (c1.trans c22.symm)
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h65 (c20.trans c24.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h49 (c13.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h45 (c12.trans c26.symm)
  exact h32 (c8.trans c13.symm)
  exact h47 (c13.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  exact h50 (c14.trans c19.symm)
  exact h34 (c8.trans c16.symm)
  exact h66 (c20.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  exact h40 (c10.trans c20.symm)
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h27 (c7.trans c10.symm)
  exact h25 (c6.trans c18.symm)
  exact h26 (c6.trans c25.symm)
  exact h17 (c4.trans c15.symm)
  exact h55 (c15.trans c29.symm)
  exact h4 (c1.trans c18.symm)
  exact h6 (c1.trans c29.symm)
  exact h21 (c5.trans c18.symm)
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  exact h22 (c5.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  exact h5 (c1.trans c22.symm)
  exact h19 (c4.trans c22.symm)
  exact h6 (c1.trans c29.symm)
  exact h15 (c3.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h5 (c1.trans c22.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h46 (c12.trans c32.symm)
  exact h36 (c9.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  exact h41 (c10.trans c21.symm)
  exact h58 (c16.trans c20.symm)
  exact h32 (c8.trans c13.symm)
  exact h47 (c13.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h62 (c17.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c27.symm)
  exact h10 (c2.trans c33.symm)
  exact h8 (c2.trans c25.symm)
  exact h3 (c0.trans c33.symm)
  exact h12 (c3.trans c9.symm)
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  exact h40 (c10.trans c20.symm)
  exact h34 (c8.trans c16.symm)
  exact h69 (c22.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  exact h73 (c28.trans c30.symm)
  exact h71 (c25.trans c28.symm)
  exact h15 (c3.trans c30.symm)
  exact h6 (c1.trans c29.symm)
  exact h4 (c1.trans c18.symm)
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h39 (c10.trans c17.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h65 (c20.trans c24.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h49 (c13.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h1 (c0.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h45 (c12.trans c26.symm)
  exact h32 (c8.trans c13.symm)
  exact h47 (c13.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  exact h50 (c14.trans c19.symm)
  exact h34 (c8.trans c16.symm)
  exact h66 (c20.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  exact h40 (c10.trans c20.symm)
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  exact h26 (c6.trans c25.symm)
  exact h36 (c9.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  exact h41 (c10.trans c21.symm)
  exact h28 (c7.trans c19.symm)
  exact h55 (c15.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h5 (c1.trans c22.symm)
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h54 (c15.trans c18.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h55 (c15.trans c29.symm)
  exact h6 (c1.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  exact h21 (c5.trans c18.symm)
  exact h4 (c1.trans c18.symm)
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  exact h73 (c28.trans c30.symm)
  exact h71 (c25.trans c28.symm)
  exact h20 (c4.trans c30.symm)
  exact h64 (c19.trans c23.symm)
  exact h37 (c9.trans c25.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h54 (c15.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h5 (c1.trans c22.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 31) with c31 | c31 | c31
  exact h56 (c15.trans c31.symm)
  exact h23 (c5.trans c31.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  exact h58 (c16.trans c20.symm)
  exact h32 (c8.trans c13.symm)
  exact h47 (c13.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c27.symm)
  exact h10 (c2.trans c33.symm)
  exact h8 (c2.trans c25.symm)
  exact h3 (c0.trans c33.symm)
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h65 (c20.trans c24.symm)
  exact h12 (c3.trans c9.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c27.symm)
  exact h10 (c2.trans c33.symm)
  exact h8 (c2.trans c25.symm)
  exact h3 (c0.trans c33.symm)
  exact h12 (c3.trans c9.symm)
  exact h72 (c27.trans c32.symm)
  exact h2 (c0.trans c27.symm)
  exact h46 (c12.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  exact h68 (c21.trans c32.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h62 (c17.trans c33.symm)
  exact h53 (c14.trans c33.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h12 (c3.trans c9.symm)
  exact h22 (c5.trans c21.symm)
  exact h68 (c21.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h3 (c0.trans c33.symm)
  exact h33 (c8.trans c14.symm)
  exact h40 (c10.trans c20.symm)
  exact h34 (c8.trans c16.symm)
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h39 (c10.trans c17.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h40 (c10.trans c20.symm)
  exact h12 (c3.trans c9.symm)
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  exact h28 (c7.trans c19.symm)
  exact h69 (c22.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  exact h73 (c28.trans c30.symm)
  exact h71 (c25.trans c28.symm)
  exact h15 (c3.trans c30.symm)
  exact h6 (c1.trans c29.symm)
  exact h4 (c1.trans c18.symm)
  exact h55 (c15.trans c29.symm)
  exact h17 (c4.trans c15.symm)
  exact h14 (c3.trans c29.symm)
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h50 (c14.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h42 (c11.trans c19.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h25 (c6.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h73 (c28.trans c30.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h46 (c12.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h71 (c25.trans c28.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h41 (c10.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h40 (c10.trans c20.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h31 (c8.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  exact h27 (c7.trans c10.symm)
  exact h41 (c10.trans c21.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  exact h63 (c18.trans c23.symm)
  exact h24 (c6.trans c7.symm)
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h35 (c8.trans c28.symm)
  exact h66 (c20.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h72 (c27.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h44 (c11.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  exact h39 (c10.trans c17.symm)
  exact h27 (c7.trans c10.symm)
  exact h55 (c15.trans c29.symm)
  exact h37 (c9.trans c25.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h20 (c4.trans c30.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h5 (c1.trans c22.symm)
  exact h15 (c3.trans c30.symm)
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 31) with c31 | c31 | c31
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h41 (c10.trans c21.symm)
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h25 (c6.trans c18.symm)
  exact h24 (c6.trans c7.symm)
  exact h26 (c6.trans c25.symm)
  exact h54 (c15.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  exact h55 (c15.trans c29.symm)
  exact h27 (c7.trans c10.symm)
  exact h36 (c9.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h20 (c4.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  exact h54 (c15.trans c18.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h6 (c1.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h55 (c15.trans c29.symm)
  exact h21 (c5.trans c18.symm)
  exact h5 (c1.trans c22.symm)
  exact h7 (c1.trans c30.symm)
  exact h69 (c22.trans c23.symm)
  exact h22 (c5.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  exact h11 (c3.trans c5.symm)
  exact h52 (c14.trans c31.symm)
  exact h23 (c5.trans c31.symm)
  exact h18 (c4.trans c17.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 31) with c31 | c31 | c31
  exact h23 (c5.trans c31.symm)
  exact h52 (c14.trans c31.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h55 (c15.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h7 (c1.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  exact h4 (c1.trans c18.symm)
  exact h6 (c1.trans c29.symm)
  exact h54 (c15.trans c18.symm)
  exact h17 (c4.trans c15.symm)
  exact h63 (c18.trans c23.symm)
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  exact h63 (c18.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h73 (c28.trans c30.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h41 (c10.trans c21.symm)
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h45 (c12.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h10 (c2.trans c33.symm)
  exact h9 (c2.trans c27.symm)
  exact h8 (c2.trans c25.symm)
  exact h53 (c14.trans c33.symm)
  exact h3 (c0.trans c33.symm)
  exact h2 (c0.trans c27.symm)
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  exact h36 (c9.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h10 (c2.trans c33.symm)
  exact h9 (c2.trans c27.symm)
  exact h8 (c2.trans c25.symm)
  exact h53 (c14.trans c33.symm)
  exact h3 (c0.trans c33.symm)
  exact h38 (c9.trans c27.symm)
  exact h12 (c3.trans c9.symm)
  exact h2 (c0.trans c27.symm)
  exact h31 (c8.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  exact h24 (c6.trans c7.symm)
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h34 (c8.trans c16.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h10 (c2.trans c33.symm)
  exact h9 (c2.trans c27.symm)
  exact h8 (c2.trans c25.symm)
  exact h53 (c14.trans c33.symm)
  exact h3 (c0.trans c33.symm)
  exact h38 (c9.trans c27.symm)
  exact h12 (c3.trans c9.symm)
  exact h2 (c0.trans c27.symm)
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h31 (c8.trans c12.symm)
  exact h44 (c11.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  exact h57 (c16.trans c17.symm)
  exact h58 (c16.trans c20.symm)
  exact h39 (c10.trans c17.symm)
  exact h27 (c7.trans c10.symm)
  exact h5 (c1.trans c22.symm)
  exact h19 (c4.trans c22.symm)
  exact h71 (c25.trans c28.symm)
  exact h7 (c1.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h17 (c4.trans c15.symm)
  exact h4 (c1.trans c18.symm)
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h4 (c1.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h5 (c1.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  exact h63 (c18.trans c23.symm)
  exact h7 (c1.trans c30.symm)
  exact h6 (c1.trans c29.symm)
  exact h20 (c4.trans c30.symm)
  exact h37 (c9.trans c25.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h64 (c19.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h28 (c7.trans c19.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h25 (c6.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h5 (c1.trans c22.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h73 (c28.trans c30.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h46 (c12.trans c32.symm)
  exact h12 (c3.trans c9.symm)
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h10 (c2.trans c33.symm)
  exact h9 (c2.trans c27.symm)
  exact h8 (c2.trans c25.symm)
  exact h53 (c14.trans c33.symm)
  exact h3 (c0.trans c33.symm)
  exact h38 (c9.trans c27.symm)
  exact h12 (c3.trans c9.symm)
  exact h2 (c0.trans c27.symm)
  exact h31 (c8.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  exact h71 (c25.trans c28.symm)
  exact h7 (c1.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h4 (c1.trans c18.symm)
  exact h24 (c6.trans c7.symm)
  exact h26 (c6.trans c25.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h40 (c10.trans c20.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h35 (c8.trans c28.symm)
  exact h66 (c20.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h45 (c12.trans c26.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h10 (c2.trans c33.symm)
  exact h9 (c2.trans c27.symm)
  exact h8 (c2.trans c25.symm)
  exact h53 (c14.trans c33.symm)
  exact h3 (c0.trans c33.symm)
  exact h38 (c9.trans c27.symm)
  exact h12 (c3.trans c9.symm)
  exact h2 (c0.trans c27.symm)
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  exact h31 (c8.trans c12.symm)
  exact h44 (c11.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  exact h39 (c10.trans c17.symm)
  exact h27 (c7.trans c10.symm)
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  exact h17 (c4.trans c15.symm)
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h13 (c3.trans c23.symm)
  exact h16 (c4.trans c5.symm)
  exact h43 (c11.trans c25.symm)
  exact h48 (c13.trans c25.symm)
  exact h51 (c14.trans c25.symm)
  exact h59 (c17.trans c19.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h16 (c4.trans c5.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h58 (c16.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  exact h49 (c13.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h45 (c12.trans c26.symm)
  exact h47 (c13.trans c19.symm)
  exact h50 (c14.trans c19.symm)
  exact h35 (c8.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h71 (c25.trans c28.symm)
  exact h65 (c20.trans c24.symm)
  exact h40 (c10.trans c20.symm)
  exact h70 (c24.trans c25.symm)
  exact h26 (c6.trans c25.symm)
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h25 (c6.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  exact h62 (c17.trans c33.symm)
  rcases fin3 (col 31) with c31 | c31 | c31
  exact h52 (c14.trans c31.symm)
  exact h23 (c5.trans c31.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h49 (c13.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h41 (c10.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h40 (c10.trans c20.symm)
  exact h22 (c5.trans c21.symm)
  exact h68 (c21.trans c32.symm)
  exact h35 (c8.trans c28.symm)
  exact h71 (c25.trans c28.symm)
  exact h3 (c0.trans c33.symm)
  exact h31 (c8.trans c12.symm)
  exact h45 (c12.trans c26.symm)
  exact h32 (c8.trans c13.symm)
  exact h47 (c13.trans c19.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h45 (c12.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h41 (c10.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h40 (c10.trans c20.symm)
  exact h22 (c5.trans c21.symm)
  exact h68 (c21.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h31 (c8.trans c12.symm)
  exact h3 (c0.trans c33.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h73 (c28.trans c30.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h46 (c12.trans c32.symm)
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h71 (c25.trans c28.symm)
  exact h47 (c13.trans c19.symm)
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h41 (c10.trans c21.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h40 (c10.trans c20.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h31 (c8.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  exact h27 (c7.trans c10.symm)
  exact h41 (c10.trans c21.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  exact h50 (c14.trans c19.symm)
  exact h24 (c6.trans c7.symm)
  exact h26 (c6.trans c25.symm)
  exact h28 (c7.trans c19.symm)
  exact h55 (c15.trans c29.symm)
  exact h64 (c19.trans c23.symm)
  exact h37 (c9.trans c25.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h20 (c4.trans c30.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h63 (c18.trans c23.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h5 (c1.trans c22.symm)
  exact h13 (c3.trans c23.symm)
  exact h21 (c5.trans c18.symm)
  exact h4 (c1.trans c18.symm)
  exact h15 (c3.trans c30.symm)
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h41 (c10.trans c21.symm)
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h25 (c6.trans c18.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h19 (c4.trans c22.symm)
  exact h5 (c1.trans c22.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h58 (c16.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  exact h49 (c13.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h45 (c12.trans c26.symm)
  exact h47 (c13.trans c19.symm)
  exact h50 (c14.trans c19.symm)
  exact h35 (c8.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h71 (c25.trans c28.symm)
  exact h65 (c20.trans c24.symm)
  exact h40 (c10.trans c20.symm)
  exact h70 (c24.trans c25.symm)
  exact h24 (c6.trans c7.symm)
  exact h27 (c7.trans c10.symm)
  exact h26 (c6.trans c25.symm)
  exact h55 (c15.trans c29.symm)
  exact h6 (c1.trans c29.symm)
  exact h63 (c18.trans c23.symm)
  exact h21 (c5.trans c18.symm)
  exact h64 (c19.trans c23.symm)
  exact h36 (c9.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h63 (c18.trans c23.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h17 (c4.trans c15.symm)
  exact h54 (c15.trans c18.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  exact h4 (c1.trans c18.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h20 (c4.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h7 (c1.trans c30.symm)
  exact h14 (c3.trans c29.symm)
  exact h55 (c15.trans c29.symm)
  exact h21 (c5.trans c18.symm)
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  exact h22 (c5.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  exact h11 (c3.trans c5.symm)
  exact h18 (c4.trans c17.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h73 (c28.trans c30.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h69 (c22.trans c23.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h7 (c1.trans c30.symm)
  exact h5 (c1.trans c22.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h55 (c15.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h6 (c1.trans c29.symm)
  exact h54 (c15.trans c18.symm)
  exact h17 (c4.trans c15.symm)
  exact h4 (c1.trans c18.symm)
  exact h19 (c4.trans c22.symm)
  exact h71 (c25.trans c28.symm)
  exact h15 (c3.trans c30.symm)
  exact h20 (c4.trans c30.symm)
  exact h13 (c3.trans c23.symm)
  exact h64 (c19.trans c23.symm)
  exact h12 (c3.trans c9.symm)
  exact h37 (c9.trans c25.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h21 (c5.trans c18.symm)
  exact h54 (c15.trans c18.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h73 (c28.trans c30.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h69 (c22.trans c23.symm)
  rcases fin3 (col 31) with c31 | c31 | c31
  exact h23 (c5.trans c31.symm)
  exact h56 (c15.trans c31.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h66 (c20.trans c28.symm)
  exact h40 (c10.trans c20.symm)
  exact h36 (c9.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h65 (c20.trans c24.symm)
  exact h67 (c21.trans c24.symm)
  exact h70 (c24.trans c25.symm)
  exact h41 (c10.trans c21.symm)
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h47 (c13.trans c19.symm)
  exact h50 (c14.trans c19.symm)
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 33) with c33 | c33 | c33
  exact h53 (c14.trans c33.symm)
  exact h62 (c17.trans c33.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h45 (c12.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h36 (c9.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  exact h68 (c21.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h31 (c8.trans c12.symm)
  exact h3 (c0.trans c33.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h45 (c12.trans c26.symm)
  exact h29 (c7.trans c26.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  exact h2 (c0.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h46 (c12.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h10 (c2.trans c33.symm)
  exact h9 (c2.trans c27.symm)
  exact h8 (c2.trans c25.symm)
  exact h53 (c14.trans c33.symm)
  exact h3 (c0.trans c33.symm)
  exact h2 (c0.trans c27.symm)
  exact h67 (c21.trans c24.symm)
  exact h65 (c20.trans c24.symm)
  exact h36 (c9.trans c21.symm)
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h10 (c2.trans c33.symm)
  exact h9 (c2.trans c27.symm)
  exact h8 (c2.trans c25.symm)
  exact h53 (c14.trans c33.symm)
  exact h3 (c0.trans c33.symm)
  exact h38 (c9.trans c27.symm)
  exact h12 (c3.trans c9.symm)
  exact h2 (c0.trans c27.symm)
  exact h31 (c8.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  exact h33 (c8.trans c14.symm)
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  exact h24 (c6.trans c7.symm)
  exact h25 (c6.trans c18.symm)
  exact h28 (c7.trans c19.symm)
  exact h13 (c3.trans c23.symm)
  exact h5 (c1.trans c22.symm)
  exact h19 (c4.trans c22.symm)
  exact h71 (c25.trans c28.symm)
  exact h7 (c1.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h4 (c1.trans c18.symm)
  exact h17 (c4.trans c15.symm)
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h12 (c3.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h13 (c3.trans c23.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  exact h14 (c3.trans c29.symm)
  exact h61 (c17.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  exact h15 (c3.trans c30.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h5 (c1.trans c22.symm)
  exact h69 (c22.trans c23.symm)
  exact h19 (c4.trans c22.symm)
  exact h7 (c1.trans c30.symm)
  exact h6 (c1.trans c29.symm)
  exact h20 (c4.trans c30.symm)
  exact h64 (c19.trans c23.symm)
  exact h37 (c9.trans c25.symm)
  exact h11 (c3.trans c5.symm)
  rcases fin3 (col 29) with c29 | c29 | c29
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h55 (c15.trans c29.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h27 (c7.trans c10.symm)
  exact h39 (c10.trans c17.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h24 (c6.trans c7.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h67 (c21.trans c24.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h58 (c16.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h29 (c7.trans c26.symm)
  exact h49 (c13.trans c26.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h30 (c7.trans c32.symm)
  exact h46 (c12.trans c32.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h45 (c12.trans c26.symm)
  exact h47 (c13.trans c19.symm)
  exact h50 (c14.trans c19.symm)
  exact h35 (c8.trans c28.symm)
  exact h34 (c8.trans c16.symm)
  exact h71 (c25.trans c28.symm)
  exact h65 (c20.trans c24.symm)
  exact h40 (c10.trans c20.symm)
  exact h70 (c24.trans c25.symm)
  exact h26 (c6.trans c25.symm)
  exact h12 (c3.trans c9.symm)
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h25 (c6.trans c18.symm)
  exact h21 (c5.trans c18.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h6 (c1.trans c29.symm)
  rcases fin3 (col 30) with c30 | c30 | c30
  rcases fin3 (col 28) with c28 | c28 | c28
  exact h73 (c28.trans c30.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h69 (c22.trans c23.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h33 (c8.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h32 (c8.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h34 (c8.trans c16.symm)
  exact h57 (c16.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h40 (c10.trans c20.symm)
  exact h27 (c7.trans c10.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 9) with c9 | c9 | c9
  exact h36 (c9.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  exact h68 (c21.trans c32.symm)
  exact h30 (c7.trans c32.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h31 (c8.trans c12.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h2 (c0.trans c27.symm)
  exact h38 (c9.trans c27.symm)
  exact h72 (c27.trans c32.symm)
  exact h0 (c0.trans c12.symm)
  exact h1 (c0.trans c16.symm)
  exact h46 (c12.trans c32.symm)
  exact h12 (c3.trans c9.symm)
  exact h22 (c5.trans c21.symm)
  exact h41 (c10.trans c21.symm)
  exact h66 (c20.trans c28.symm)
  exact h58 (c16.trans c20.symm)
  exact h47 (c13.trans c19.symm)
  exact h50 (c14.trans c19.symm)
  exact h35 (c8.trans c28.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h58 (c16.trans c20.symm)
  exact h66 (c20.trans c28.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h41 (c10.trans c21.symm)
  exact h22 (c5.trans c21.symm)
  rcases fin3 (col 32) with c32 | c32 | c32
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h46 (c12.trans c32.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c16.symm)
  exact h0 (c0.trans c12.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h72 (c27.trans c32.symm)
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 33) with c33 | c33 | c33
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h10 (c2.trans c33.symm)
  exact h9 (c2.trans c27.symm)
  exact h8 (c2.trans c25.symm)
  exact h62 (c17.trans c33.symm)
  exact h3 (c0.trans c33.symm)
  exact h38 (c9.trans c27.symm)
  exact h12 (c3.trans c9.symm)
  exact h2 (c0.trans c27.symm)
  exact h31 (c8.trans c12.symm)
  exact h30 (c7.trans c32.symm)
  exact h68 (c21.trans c32.symm)
  exact h27 (c7.trans c10.symm)
  exact h40 (c10.trans c20.symm)
  exact h57 (c16.trans c17.symm)
  exact h34 (c8.trans c16.symm)
  exact h13 (c3.trans c23.symm)
  exact h5 (c1.trans c22.symm)
  exact h19 (c4.trans c22.symm)
  exact h71 (c25.trans c28.symm)
  exact h7 (c1.trans c30.symm)
  exact h15 (c3.trans c30.symm)
  exact h4 (c1.trans c18.symm)
  exact h24 (c6.trans c7.symm)
  exact h26 (c6.trans c25.symm)
  exact h28 (c7.trans c19.symm)
  exact h17 (c4.trans c15.symm)
  exact h61 (c17.trans c29.symm)
  exact h14 (c3.trans c29.symm)
  exact h16 (c4.trans c5.symm)
  exact h60 (c17.trans c25.symm)
