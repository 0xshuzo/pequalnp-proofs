import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27330 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 13), (0, 15), (0, 24), (0, 25), (1, 3), (1, 10), (1, 19), (1, 22), (2, 4), (2, 9), (2, 23), (3, 4), (3, 11), (3, 17), (4, 6), (4, 10), (4, 27), (5, 9), (5, 18), (5, 23), (6, 13), (6, 26), (7, 9), (7, 12), (7, 25), (8, 9), (8, 16), (8, 22), (9, 10), (9, 11), (9, 14), (9, 15), (9, 17), (9, 19), (9, 20), (9, 21), (9, 24), (11, 27), (12, 18), (12, 20), (12, 23), (13, 14), (13, 16), (13, 21), (14, 26), (15, 16), (16, 26), (17, 22), (18, 24), (18, 25), (19, 26), (20, 27), (21, 25), (22, 26), (23, 27)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, h⟩
  have h0 : col 0 ≠ col 13 := h (0, 13) (by simp)
  have h1 : col 0 ≠ col 15 := h (0, 15) (by simp)
  have h2 : col 0 ≠ col 24 := h (0, 24) (by simp)
  have h3 : col 0 ≠ col 25 := h (0, 25) (by simp)
  have h4 : col 1 ≠ col 3 := h (1, 3) (by simp)
  have h5 : col 1 ≠ col 10 := h (1, 10) (by simp)
  have h6 : col 1 ≠ col 19 := h (1, 19) (by simp)
  have h7 : col 1 ≠ col 22 := h (1, 22) (by simp)
  have h8 : col 2 ≠ col 4 := h (2, 4) (by simp)
  have h9 : col 2 ≠ col 9 := h (2, 9) (by simp)
  have h10 : col 2 ≠ col 23 := h (2, 23) (by simp)
  have h11 : col 3 ≠ col 4 := h (3, 4) (by simp)
  have h12 : col 3 ≠ col 11 := h (3, 11) (by simp)
  have h13 : col 3 ≠ col 17 := h (3, 17) (by simp)
  have h14 : col 4 ≠ col 6 := h (4, 6) (by simp)
  have h15 : col 4 ≠ col 10 := h (4, 10) (by simp)
  have h16 : col 4 ≠ col 27 := h (4, 27) (by simp)
  have h17 : col 5 ≠ col 9 := h (5, 9) (by simp)
  have h18 : col 5 ≠ col 18 := h (5, 18) (by simp)
  have h19 : col 5 ≠ col 23 := h (5, 23) (by simp)
  have h20 : col 6 ≠ col 13 := h (6, 13) (by simp)
  have h21 : col 6 ≠ col 26 := h (6, 26) (by simp)
  have h22 : col 7 ≠ col 9 := h (7, 9) (by simp)
  have h23 : col 7 ≠ col 12 := h (7, 12) (by simp)
  have h24 : col 7 ≠ col 25 := h (7, 25) (by simp)
  have h25 : col 8 ≠ col 9 := h (8, 9) (by simp)
  have h26 : col 8 ≠ col 16 := h (8, 16) (by simp)
  have h27 : col 8 ≠ col 22 := h (8, 22) (by simp)
  have h28 : col 9 ≠ col 10 := h (9, 10) (by simp)
  have h29 : col 9 ≠ col 11 := h (9, 11) (by simp)
  have h30 : col 9 ≠ col 14 := h (9, 14) (by simp)
  have h31 : col 9 ≠ col 15 := h (9, 15) (by simp)
  have h32 : col 9 ≠ col 17 := h (9, 17) (by simp)
  have h33 : col 9 ≠ col 19 := h (9, 19) (by simp)
  have h34 : col 9 ≠ col 20 := h (9, 20) (by simp)
  have h35 : col 9 ≠ col 21 := h (9, 21) (by simp)
  have h36 : col 9 ≠ col 24 := h (9, 24) (by simp)
  have h37 : col 11 ≠ col 27 := h (11, 27) (by simp)
  have h38 : col 12 ≠ col 18 := h (12, 18) (by simp)
  have h39 : col 12 ≠ col 20 := h (12, 20) (by simp)
  have h40 : col 12 ≠ col 23 := h (12, 23) (by simp)
  have h41 : col 13 ≠ col 14 := h (13, 14) (by simp)
  have h42 : col 13 ≠ col 16 := h (13, 16) (by simp)
  have h43 : col 13 ≠ col 21 := h (13, 21) (by simp)
  have h44 : col 14 ≠ col 26 := h (14, 26) (by simp)
  have h45 : col 15 ≠ col 16 := h (15, 16) (by simp)
  have h46 : col 16 ≠ col 26 := h (16, 26) (by simp)
  have h47 : col 17 ≠ col 22 := h (17, 22) (by simp)
  have h48 : col 18 ≠ col 24 := h (18, 24) (by simp)
  have h49 : col 18 ≠ col 25 := h (18, 25) (by simp)
  have h50 : col 19 ≠ col 26 := h (19, 26) (by simp)
  have h51 : col 20 ≠ col 27 := h (20, 27) (by simp)
  have h52 : col 21 ≠ col 25 := h (21, 25) (by simp)
  have h53 : col 22 ≠ col 26 := h (22, 26) (by simp)
  have h54 : col 23 ≠ col 27 := h (23, 27) (by simp)
  have fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases fin3 (col 9) with c9 | c9 | c9
  rcases fin3 (col 2) with c2 | c2 | c2
  exact h9 (c2.trans c9.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c4.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h32 (c9.trans c17.symm)
  exact h13 (c3.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h7 (c1.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h24 (c7.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  exact h39 (c12.trans c20.symm)
  exact h1 (c0.trans c15.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h39 (c12.trans c20.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h24 (c7.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  exact h39 (c12.trans c20.symm)
  exact h0 (c0.trans c13.symm)
  exact h43 (c13.trans c21.symm)
  exact h41 (c13.trans c14.symm)
  exact h20 (c6.trans c13.symm)
  exact h26 (c8.trans c16.symm)
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h6 (c1.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h24 (c7.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  exact h39 (c12.trans c20.symm)
  exact h1 (c0.trans c15.symm)
  exact h26 (c8.trans c16.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h39 (c12.trans c20.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h24 (c7.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  exact h39 (c12.trans c20.symm)
  exact h0 (c0.trans c13.symm)
  exact h43 (c13.trans c21.symm)
  exact h50 (c19.trans c26.symm)
  exact h44 (c14.trans c26.symm)
  exact h21 (c6.trans c26.symm)
  exact h47 (c17.trans c22.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h15 (c4.trans c10.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h33 (c9.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h24 (c7.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  exact h39 (c12.trans c20.symm)
  exact h1 (c0.trans c15.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h39 (c12.trans c20.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h24 (c7.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  exact h39 (c12.trans c20.symm)
  exact h0 (c0.trans c13.symm)
  exact h43 (c13.trans c21.symm)
  exact h41 (c13.trans c14.symm)
  exact h20 (c6.trans c13.symm)
  exact h26 (c8.trans c16.symm)
  exact h7 (c1.trans c22.symm)
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h24 (c7.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  exact h39 (c12.trans c20.symm)
  exact h1 (c0.trans c15.symm)
  exact h46 (c16.trans c26.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h39 (c12.trans c20.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h24 (c7.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  exact h39 (c12.trans c20.symm)
  exact h0 (c0.trans c13.symm)
  exact h43 (c13.trans c21.symm)
  exact h44 (c14.trans c26.symm)
  exact h21 (c6.trans c26.symm)
  exact h6 (c1.trans c19.symm)
  exact h5 (c1.trans c10.symm)
  exact h37 (c11.trans c27.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h37 (c11.trans c27.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h32 (c9.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h7 (c1.trans c22.symm)
  exact h47 (c17.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h3 (c0.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  exact h42 (c13.trans c16.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  exact h21 (c6.trans c26.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  exact h44 (c14.trans c26.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h6 (c1.trans c19.symm)
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h42 (c13.trans c16.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h3 (c0.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  exact h20 (c6.trans c13.symm)
  exact h53 (c22.trans c26.symm)
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h15 (c4.trans c10.symm)
  exact h5 (c1.trans c10.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h33 (c9.trans c19.symm)
  exact h6 (c1.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h53 (c22.trans c26.symm)
  exact h7 (c1.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h3 (c0.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  exact h42 (c13.trans c16.symm)
  exact h45 (c15.trans c16.symm)
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  exact h21 (c6.trans c26.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  exact h44 (c14.trans c26.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h42 (c13.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h45 (c15.trans c16.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h3 (c0.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  exact h20 (c6.trans c13.symm)
  exact h50 (c19.trans c26.symm)
  exact h4 (c1.trans c3.symm)
  exact h23 (c7.trans c12.symm)
  exact h51 (c20.trans c27.symm)
  exact h13 (c3.trans c17.symm)
  exact h10 (c2.trans c23.symm)
  exact h54 (c23.trans c27.symm)
  exact h12 (c3.trans c11.symm)
  exact h8 (c2.trans c4.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h28 (c9.trans c10.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h32 (c9.trans c17.symm)
  exact h13 (c3.trans c17.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h7 (c1.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h21 (c6.trans c26.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  exact h43 (c13.trans c21.symm)
  exact h41 (c13.trans c14.symm)
  exact h14 (c4.trans c6.symm)
  exact h26 (c8.trans c16.symm)
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h6 (c1.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h14 (c4.trans c6.symm)
  exact h26 (c8.trans c16.symm)
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h26 (c8.trans c16.symm)
  exact h0 (c0.trans c13.symm)
  exact h43 (c13.trans c21.symm)
  exact h50 (c19.trans c26.symm)
  exact h44 (c14.trans c26.symm)
  exact h47 (c17.trans c22.symm)
  exact h11 (c3.trans c4.symm)
  exact h5 (c1.trans c10.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h33 (c9.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h21 (c6.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h32 (c9.trans c17.symm)
  exact h47 (c17.trans c22.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h4 (c1.trans c3.symm)
  exact h1 (c0.trans c15.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h4 (c1.trans c3.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h4 (c1.trans c3.symm)
  exact h0 (c0.trans c13.symm)
  exact h43 (c13.trans c21.symm)
  exact h41 (c13.trans c14.symm)
  exact h26 (c8.trans c16.symm)
  exact h14 (c4.trans c6.symm)
  exact h7 (c1.trans c22.symm)
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h32 (c9.trans c17.symm)
  exact h13 (c3.trans c17.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h4 (c1.trans c3.symm)
  exact h1 (c0.trans c15.symm)
  exact h14 (c4.trans c6.symm)
  exact h46 (c16.trans c26.symm)
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h32 (c9.trans c17.symm)
  exact h13 (c3.trans c17.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h4 (c1.trans c3.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h32 (c9.trans c17.symm)
  exact h13 (c3.trans c17.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h42 (c13.trans c16.symm)
  exact h4 (c1.trans c3.symm)
  exact h0 (c0.trans c13.symm)
  exact h43 (c13.trans c21.symm)
  exact h44 (c14.trans c26.symm)
  exact h6 (c1.trans c19.symm)
  exact h15 (c4.trans c10.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c4.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h32 (c9.trans c17.symm)
  exact h13 (c3.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h7 (c1.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h3 (c0.trans c25.symm)
  exact h24 (c7.trans c25.symm)
  exact h1 (c0.trans c15.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  exact h52 (c21.trans c25.symm)
  exact h24 (c7.trans c25.symm)
  exact h43 (c13.trans c21.symm)
  exact h41 (c13.trans c14.symm)
  exact h20 (c6.trans c13.symm)
  exact h26 (c8.trans c16.symm)
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h6 (c1.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h3 (c0.trans c25.symm)
  exact h24 (c7.trans c25.symm)
  exact h1 (c0.trans c15.symm)
  exact h26 (c8.trans c16.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  exact h52 (c21.trans c25.symm)
  exact h24 (c7.trans c25.symm)
  exact h43 (c13.trans c21.symm)
  exact h50 (c19.trans c26.symm)
  exact h44 (c14.trans c26.symm)
  exact h21 (c6.trans c26.symm)
  exact h47 (c17.trans c22.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h15 (c4.trans c10.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h33 (c9.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h3 (c0.trans c25.symm)
  exact h24 (c7.trans c25.symm)
  exact h1 (c0.trans c15.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  exact h52 (c21.trans c25.symm)
  exact h24 (c7.trans c25.symm)
  exact h43 (c13.trans c21.symm)
  exact h41 (c13.trans c14.symm)
  exact h20 (c6.trans c13.symm)
  exact h26 (c8.trans c16.symm)
  exact h7 (c1.trans c22.symm)
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h3 (c0.trans c25.symm)
  exact h24 (c7.trans c25.symm)
  exact h1 (c0.trans c15.symm)
  exact h46 (c16.trans c26.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  exact h52 (c21.trans c25.symm)
  exact h24 (c7.trans c25.symm)
  exact h43 (c13.trans c21.symm)
  exact h44 (c14.trans c26.symm)
  exact h21 (c6.trans c26.symm)
  exact h6 (c1.trans c19.symm)
  exact h5 (c1.trans c10.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h37 (c11.trans c27.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h37 (c11.trans c27.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h32 (c9.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h7 (c1.trans c22.symm)
  exact h47 (c17.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h39 (c12.trans c20.symm)
  exact h23 (c7.trans c12.symm)
  exact h52 (c21.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h42 (c13.trans c16.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  exact h21 (c6.trans c26.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  exact h44 (c14.trans c26.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h6 (c1.trans c19.symm)
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h42 (c13.trans c16.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h39 (c12.trans c20.symm)
  exact h23 (c7.trans c12.symm)
  exact h52 (c21.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h20 (c6.trans c13.symm)
  exact h53 (c22.trans c26.symm)
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h15 (c4.trans c10.symm)
  exact h5 (c1.trans c10.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h33 (c9.trans c19.symm)
  exact h6 (c1.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h53 (c22.trans c26.symm)
  exact h7 (c1.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h39 (c12.trans c20.symm)
  exact h23 (c7.trans c12.symm)
  exact h52 (c21.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h42 (c13.trans c16.symm)
  exact h45 (c15.trans c16.symm)
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  exact h21 (c6.trans c26.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  exact h44 (c14.trans c26.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h42 (c13.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h45 (c15.trans c16.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h39 (c12.trans c20.symm)
  exact h23 (c7.trans c12.symm)
  exact h52 (c21.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h20 (c6.trans c13.symm)
  exact h50 (c19.trans c26.symm)
  exact h4 (c1.trans c3.symm)
  exact h51 (c20.trans c27.symm)
  exact h13 (c3.trans c17.symm)
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h28 (c9.trans c10.symm)
  exact h15 (c4.trans c10.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h4 (c1.trans c3.symm)
  exact h11 (c3.trans c4.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h32 (c9.trans c17.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h7 (c1.trans c22.symm)
  exact h47 (c17.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h21 (c6.trans c26.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h52 (c21.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h20 (c6.trans c13.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  exact h44 (c14.trans c26.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h6 (c1.trans c19.symm)
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h42 (c13.trans c16.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h20 (c6.trans c13.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h52 (c21.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h41 (c13.trans c14.symm)
  exact h53 (c22.trans c26.symm)
  exact h27 (c8.trans c22.symm)
  exact h13 (c3.trans c17.symm)
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h33 (c9.trans c19.symm)
  exact h6 (c1.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h53 (c22.trans c26.symm)
  exact h7 (c1.trans c22.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h21 (c6.trans c26.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h32 (c9.trans c17.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h12 (c3.trans c11.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h12 (c3.trans c11.symm)
  exact h52 (c21.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h12 (c3.trans c11.symm)
  exact h2 (c0.trans c24.symm)
  exact h20 (c6.trans c13.symm)
  exact h47 (c17.trans c22.symm)
  exact h45 (c15.trans c16.symm)
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h30 (c9.trans c14.symm)
  exact h44 (c14.trans c26.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h42 (c13.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h20 (c6.trans c13.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h32 (c9.trans c17.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h13 (c3.trans c17.symm)
  exact h12 (c3.trans c11.symm)
  exact h2 (c0.trans c24.symm)
  exact h45 (c15.trans c16.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h32 (c9.trans c17.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h13 (c3.trans c17.symm)
  exact h12 (c3.trans c11.symm)
  exact h52 (c21.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h26 (c8.trans c16.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h32 (c9.trans c17.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h26 (c8.trans c16.symm)
  exact h13 (c3.trans c17.symm)
  exact h12 (c3.trans c11.symm)
  exact h2 (c0.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h41 (c13.trans c14.symm)
  exact h50 (c19.trans c26.symm)
  exact h5 (c1.trans c10.symm)
  exact h8 (c2.trans c4.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  rcases fin3 (col 4) with c4 | c4 | c4
  exact h8 (c2.trans c4.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h13 (c3.trans c17.symm)
  exact h32 (c9.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h27 (c8.trans c22.symm)
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  exact h39 (c12.trans c20.symm)
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  exact h39 (c12.trans c20.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  exact h30 (c9.trans c14.symm)
  exact h41 (c13.trans c14.symm)
  exact h14 (c4.trans c6.symm)
  exact h20 (c6.trans c13.symm)
  exact h46 (c16.trans c26.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 19) with c19 | c19 | c19
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  exact h39 (c12.trans c20.symm)
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  exact h42 (c13.trans c16.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h1 (c0.trans c15.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  exact h39 (c12.trans c20.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  exact h6 (c1.trans c19.symm)
  exact h50 (c19.trans c26.symm)
  exact h30 (c9.trans c14.symm)
  exact h44 (c14.trans c26.symm)
  exact h14 (c4.trans c6.symm)
  exact h21 (c6.trans c26.symm)
  exact h7 (c1.trans c22.symm)
  exact h47 (c17.trans c22.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 19) with c19 | c19 | c19
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h27 (c8.trans c22.symm)
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  exact h39 (c12.trans c20.symm)
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  exact h39 (c12.trans c20.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  exact h30 (c9.trans c14.symm)
  exact h41 (c13.trans c14.symm)
  exact h14 (c4.trans c6.symm)
  exact h20 (c6.trans c13.symm)
  exact h46 (c16.trans c26.symm)
  exact h26 (c8.trans c16.symm)
  exact h53 (c22.trans c26.symm)
  exact h7 (c1.trans c22.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h26 (c8.trans c16.symm)
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  exact h39 (c12.trans c20.symm)
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  exact h42 (c13.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h1 (c0.trans c15.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  exact h39 (c12.trans c20.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  exact h30 (c9.trans c14.symm)
  exact h44 (c14.trans c26.symm)
  exact h14 (c4.trans c6.symm)
  exact h21 (c6.trans c26.symm)
  exact h33 (c9.trans c19.symm)
  exact h6 (c1.trans c19.symm)
  exact h15 (c4.trans c10.symm)
  exact h5 (c1.trans c10.symm)
  exact h16 (c4.trans c27.symm)
  exact h37 (c11.trans c27.symm)
  exact h11 (c3.trans c4.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h37 (c11.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h5 (c1.trans c10.symm)
  exact h15 (c4.trans c10.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h6 (c1.trans c19.symm)
  exact h33 (c9.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h21 (c6.trans c26.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h44 (c14.trans c26.symm)
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h48 (c18.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h48 (c18.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h3 (c0.trans c25.symm)
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  exact h25 (c8.trans c9.symm)
  exact h26 (c8.trans c16.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h7 (c1.trans c22.symm)
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h20 (c6.trans c13.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h41 (c13.trans c14.symm)
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h48 (c18.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h48 (c18.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h3 (c0.trans c25.symm)
  exact h42 (c13.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  exact h25 (c8.trans c9.symm)
  exact h27 (c8.trans c22.symm)
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h47 (c17.trans c22.symm)
  exact h7 (c1.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h21 (c6.trans c26.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h44 (c14.trans c26.symm)
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h50 (c19.trans c26.symm)
  exact h6 (c1.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h48 (c18.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h48 (c18.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h3 (c0.trans c25.symm)
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h20 (c6.trans c13.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h41 (c13.trans c14.symm)
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h48 (c18.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h48 (c18.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h3 (c0.trans c25.symm)
  exact h42 (c13.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  exact h53 (c22.trans c26.symm)
  exact h25 (c8.trans c9.symm)
  exact h27 (c8.trans c22.symm)
  exact h4 (c1.trans c3.symm)
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h32 (c9.trans c17.symm)
  exact h13 (c3.trans c17.symm)
  exact h54 (c23.trans c27.symm)
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h5 (c1.trans c10.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h13 (c3.trans c17.symm)
  exact h32 (c9.trans c17.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h27 (c8.trans c22.symm)
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  exact h30 (c9.trans c14.symm)
  exact h41 (c13.trans c14.symm)
  exact h21 (c6.trans c26.symm)
  exact h14 (c4.trans c6.symm)
  exact h46 (c16.trans c26.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 19) with c19 | c19 | c19
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  exact h20 (c6.trans c13.symm)
  exact h14 (c4.trans c6.symm)
  exact h42 (c13.trans c16.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h1 (c0.trans c15.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  exact h6 (c1.trans c19.symm)
  exact h50 (c19.trans c26.symm)
  exact h30 (c9.trans c14.symm)
  exact h44 (c14.trans c26.symm)
  exact h7 (c1.trans c22.symm)
  exact h47 (c17.trans c22.symm)
  exact h4 (c1.trans c3.symm)
  exact h11 (c3.trans c4.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h27 (c8.trans c22.symm)
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h47 (c17.trans c22.symm)
  exact h32 (c9.trans c17.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  exact h4 (c1.trans c3.symm)
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h4 (c1.trans c3.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  exact h30 (c9.trans c14.symm)
  exact h41 (c13.trans c14.symm)
  exact h46 (c16.trans c26.symm)
  exact h26 (c8.trans c16.symm)
  exact h21 (c6.trans c26.symm)
  exact h14 (c4.trans c6.symm)
  exact h53 (c22.trans c26.symm)
  exact h7 (c1.trans c22.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h26 (c8.trans c16.symm)
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h13 (c3.trans c17.symm)
  exact h32 (c9.trans c17.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  exact h4 (c1.trans c3.symm)
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  exact h20 (c6.trans c13.symm)
  exact h14 (c4.trans c6.symm)
  exact h42 (c13.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h1 (c0.trans c15.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h13 (c3.trans c17.symm)
  exact h32 (c9.trans c17.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h26 (c8.trans c16.symm)
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h26 (c8.trans c16.symm)
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h48 (c18.trans c24.symm)
  exact h42 (c13.trans c16.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h13 (c3.trans c17.symm)
  exact h32 (c9.trans c17.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h19 (c5.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h39 (c12.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h4 (c1.trans c3.symm)
  exact h22 (c7.trans c9.symm)
  exact h24 (c7.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  exact h30 (c9.trans c14.symm)
  exact h44 (c14.trans c26.symm)
  exact h33 (c9.trans c19.symm)
  exact h6 (c1.trans c19.symm)
  exact h28 (c9.trans c10.symm)
  exact h15 (c4.trans c10.symm)
  exact h9 (c2.trans c9.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h15 (c4.trans c10.symm)
  exact h28 (c9.trans c10.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h6 (c1.trans c19.symm)
  exact h33 (c9.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h44 (c14.trans c26.symm)
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 17) with c17 | c17 | c17
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h32 (c9.trans c17.symm)
  exact h13 (c3.trans c17.symm)
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  exact h3 (c0.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h25 (c8.trans c9.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 17) with c17 | c17 | c17
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h25 (c8.trans c9.symm)
  exact h26 (c8.trans c16.symm)
  exact h32 (c9.trans c17.symm)
  exact h13 (c3.trans c17.symm)
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h31 (c9.trans c15.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 17) with c17 | c17 | c17
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h32 (c9.trans c17.symm)
  exact h13 (c3.trans c17.symm)
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  exact h25 (c8.trans c9.symm)
  exact h26 (c8.trans c16.symm)
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h7 (c1.trans c22.symm)
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  exact h21 (c6.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 17) with c17 | c17 | c17
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h41 (c13.trans c14.symm)
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  exact h3 (c0.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h20 (c6.trans c13.symm)
  exact h32 (c9.trans c17.symm)
  exact h47 (c17.trans c22.symm)
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  exact h25 (c8.trans c9.symm)
  exact h27 (c8.trans c22.symm)
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c4.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 17) with c17 | c17 | c17
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h47 (c17.trans c22.symm)
  exact h7 (c1.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h44 (c14.trans c26.symm)
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h50 (c19.trans c26.symm)
  exact h6 (c1.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h31 (c9.trans c15.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  exact h21 (c6.trans c26.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h41 (c13.trans c14.symm)
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h10 (c2.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h20 (c6.trans c13.symm)
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  exact h53 (c22.trans c26.symm)
  exact h25 (c8.trans c9.symm)
  exact h27 (c8.trans c22.symm)
  exact h32 (c9.trans c17.symm)
  exact h13 (c3.trans c17.symm)
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  exact h5 (c1.trans c10.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h13 (c3.trans c17.symm)
  exact h32 (c9.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h27 (c8.trans c22.symm)
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h24 (c7.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h3 (c0.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h24 (c7.trans c25.symm)
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  exact h30 (c9.trans c14.symm)
  exact h41 (c13.trans c14.symm)
  exact h14 (c4.trans c6.symm)
  exact h20 (c6.trans c13.symm)
  exact h46 (c16.trans c26.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 19) with c19 | c19 | c19
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h24 (c7.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  exact h42 (c13.trans c16.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h3 (c0.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h24 (c7.trans c25.symm)
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  exact h6 (c1.trans c19.symm)
  exact h50 (c19.trans c26.symm)
  exact h30 (c9.trans c14.symm)
  exact h44 (c14.trans c26.symm)
  exact h14 (c4.trans c6.symm)
  exact h21 (c6.trans c26.symm)
  exact h7 (c1.trans c22.symm)
  exact h47 (c17.trans c22.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 19) with c19 | c19 | c19
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h27 (c8.trans c22.symm)
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h24 (c7.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h3 (c0.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h24 (c7.trans c25.symm)
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  exact h30 (c9.trans c14.symm)
  exact h41 (c13.trans c14.symm)
  exact h14 (c4.trans c6.symm)
  exact h20 (c6.trans c13.symm)
  exact h46 (c16.trans c26.symm)
  exact h26 (c8.trans c16.symm)
  exact h53 (c22.trans c26.symm)
  exact h7 (c1.trans c22.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h26 (c8.trans c16.symm)
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h24 (c7.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h1 (c0.trans c15.symm)
  exact h42 (c13.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h3 (c0.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h24 (c7.trans c25.symm)
  exact h35 (c9.trans c21.symm)
  exact h43 (c13.trans c21.symm)
  exact h30 (c9.trans c14.symm)
  exact h44 (c14.trans c26.symm)
  exact h14 (c4.trans c6.symm)
  exact h21 (c6.trans c26.symm)
  exact h33 (c9.trans c19.symm)
  exact h6 (c1.trans c19.symm)
  exact h15 (c4.trans c10.symm)
  exact h5 (c1.trans c10.symm)
  exact h40 (c12.trans c23.symm)
  exact h39 (c12.trans c20.symm)
  exact h10 (c2.trans c23.symm)
  exact h16 (c4.trans c27.symm)
  exact h37 (c11.trans c27.symm)
  exact h11 (c3.trans c4.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h37 (c11.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h5 (c1.trans c10.symm)
  exact h15 (c4.trans c10.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h6 (c1.trans c19.symm)
  exact h33 (c9.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h21 (c6.trans c26.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h44 (c14.trans c26.symm)
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h31 (c9.trans c15.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  exact h25 (c8.trans c9.symm)
  exact h26 (c8.trans c16.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h7 (c1.trans c22.symm)
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h20 (c6.trans c13.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h41 (c13.trans c14.symm)
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h42 (c13.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  exact h25 (c8.trans c9.symm)
  exact h27 (c8.trans c22.symm)
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h47 (c17.trans c22.symm)
  exact h7 (c1.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h21 (c6.trans c26.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h44 (c14.trans c26.symm)
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h50 (c19.trans c26.symm)
  exact h6 (c1.trans c19.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h31 (c9.trans c15.symm)
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h20 (c6.trans c13.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h41 (c13.trans c14.symm)
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  exact h23 (c7.trans c12.symm)
  exact h3 (c0.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h18 (c5.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h23 (c7.trans c12.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h42 (c13.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  exact h45 (c15.trans c16.symm)
  exact h53 (c22.trans c26.symm)
  exact h25 (c8.trans c9.symm)
  exact h27 (c8.trans c22.symm)
  exact h4 (c1.trans c3.symm)
  exact h34 (c9.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h32 (c9.trans c17.symm)
  exact h13 (c3.trans c17.symm)
  exact h29 (c9.trans c11.symm)
  exact h12 (c3.trans c11.symm)
  exact h8 (c2.trans c4.symm)
  rcases fin3 (col 2) with c2 | c2 | c2
  rcases fin3 (col 4) with c4 | c4 | c4
  exact h8 (c2.trans c4.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h5 (c1.trans c10.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h13 (c3.trans c17.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h25 (c8.trans c9.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h32 (c9.trans c17.symm)
  exact h29 (c9.trans c11.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h25 (c8.trans c9.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h36 (c9.trans c24.symm)
  exact h31 (c9.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h13 (c3.trans c17.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h32 (c9.trans c17.symm)
  exact h29 (c9.trans c11.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h13 (c3.trans c17.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h32 (c9.trans c17.symm)
  exact h29 (c9.trans c11.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h36 (c9.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  exact h31 (c9.trans c15.symm)
  exact h25 (c8.trans c9.symm)
  exact h14 (c4.trans c6.symm)
  exact h20 (c6.trans c13.symm)
  exact h46 (c16.trans c26.symm)
  exact h42 (c13.trans c16.symm)
  exact h44 (c14.trans c26.symm)
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h47 (c17.trans c22.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h29 (c9.trans c11.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h36 (c9.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h29 (c9.trans c11.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  exact h41 (c13.trans c14.symm)
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h29 (c9.trans c11.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h36 (c9.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  exact h32 (c9.trans c17.symm)
  exact h31 (c9.trans c15.symm)
  exact h26 (c8.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  exact h25 (c8.trans c9.symm)
  exact h14 (c4.trans c6.symm)
  exact h21 (c6.trans c26.symm)
  exact h7 (c1.trans c22.symm)
  exact h53 (c22.trans c26.symm)
  exact h6 (c1.trans c19.symm)
  exact h33 (c9.trans c19.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h13 (c3.trans c17.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 19) with c19 | c19 | c19
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h36 (c9.trans c24.symm)
  exact h31 (c9.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h36 (c9.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  exact h31 (c9.trans c15.symm)
  exact h14 (c4.trans c6.symm)
  exact h20 (c6.trans c13.symm)
  exact h26 (c8.trans c16.symm)
  exact h42 (c13.trans c16.symm)
  exact h50 (c19.trans c26.symm)
  exact h6 (c1.trans c19.symm)
  exact h44 (c14.trans c26.symm)
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h36 (c9.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  exact h41 (c13.trans c14.symm)
  exact h30 (c9.trans c14.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h19 (c5.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h40 (c12.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  exact h39 (c12.trans c20.symm)
  exact h34 (c9.trans c20.symm)
  exact h16 (c4.trans c27.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h36 (c9.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  exact h31 (c9.trans c15.symm)
  exact h14 (c4.trans c6.symm)
  exact h21 (c6.trans c26.symm)
  exact h26 (c8.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  exact h25 (c8.trans c9.symm)
  exact h47 (c17.trans c22.symm)
  exact h7 (c1.trans c22.symm)
  exact h32 (c9.trans c17.symm)
  exact h29 (c9.trans c11.symm)
  exact h11 (c3.trans c4.symm)
  exact h4 (c1.trans c3.symm)
  exact h15 (c4.trans c10.symm)
  exact h28 (c9.trans c10.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h13 (c3.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 19) with c19 | c19 | c19
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h31 (c9.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  exact h31 (c9.trans c15.symm)
  exact h25 (c8.trans c9.symm)
  exact h46 (c16.trans c26.symm)
  exact h42 (c13.trans c16.symm)
  exact h44 (c14.trans c26.symm)
  exact h30 (c9.trans c14.symm)
  exact h21 (c6.trans c26.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  exact h41 (c13.trans c14.symm)
  exact h30 (c9.trans c14.symm)
  exact h20 (c6.trans c13.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  exact h31 (c9.trans c15.symm)
  exact h26 (c8.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  exact h25 (c8.trans c9.symm)
  exact h7 (c1.trans c22.symm)
  exact h53 (c22.trans c26.symm)
  exact h6 (c1.trans c19.symm)
  exact h33 (c9.trans c19.symm)
  exact h5 (c1.trans c10.symm)
  exact h15 (c4.trans c10.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 19) with c19 | c19 | c19
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h31 (c9.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  exact h31 (c9.trans c15.symm)
  exact h26 (c8.trans c16.symm)
  exact h42 (c13.trans c16.symm)
  exact h50 (c19.trans c26.symm)
  exact h6 (c1.trans c19.symm)
  exact h44 (c14.trans c26.symm)
  exact h30 (c9.trans c14.symm)
  exact h21 (c6.trans c26.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h23 (c7.trans c12.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h49 (c18.trans c25.symm)
  exact h38 (c12.trans c18.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  exact h41 (c13.trans c14.symm)
  exact h30 (c9.trans c14.symm)
  exact h20 (c6.trans c13.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  exact h24 (c7.trans c25.symm)
  exact h22 (c7.trans c9.symm)
  exact h49 (c18.trans c25.symm)
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h18 (c5.trans c18.symm)
  exact h19 (c5.trans c23.symm)
  exact h17 (c5.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h36 (c9.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  exact h31 (c9.trans c15.symm)
  exact h26 (c8.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  exact h25 (c8.trans c9.symm)
  exact h47 (c17.trans c22.symm)
  exact h7 (c1.trans c22.symm)
  exact h34 (c9.trans c20.symm)
  exact h32 (c9.trans c17.symm)
  exact h37 (c11.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h37 (c11.trans c27.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h10 (c2.trans c23.symm)
  exact h54 (c23.trans c27.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 7) with c7 | c7 | c7
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h5 (c1.trans c10.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h6 (c1.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h21 (c6.trans c26.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h44 (c14.trans c26.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h24 (c7.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h48 (c18.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h35 (c9.trans c21.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h24 (c7.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h48 (c18.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  exact h26 (c8.trans c16.symm)
  exact h25 (c8.trans c9.symm)
  exact h42 (c13.trans c16.symm)
  exact h30 (c9.trans c14.symm)
  exact h14 (c4.trans c6.symm)
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h7 (c1.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h24 (c7.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h48 (c18.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h35 (c9.trans c21.symm)
  exact h30 (c9.trans c14.symm)
  exact h14 (c4.trans c6.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h24 (c7.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h48 (c18.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  exact h46 (c16.trans c26.symm)
  exact h27 (c8.trans c22.symm)
  exact h25 (c8.trans c9.symm)
  exact h53 (c22.trans c26.symm)
  exact h33 (c9.trans c19.symm)
  exact h15 (c4.trans c10.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h47 (c17.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h21 (c6.trans c26.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h44 (c14.trans c26.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h24 (c7.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h48 (c18.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h35 (c9.trans c21.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h24 (c7.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h48 (c18.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  exact h42 (c13.trans c16.symm)
  exact h6 (c1.trans c19.symm)
  exact h30 (c9.trans c14.symm)
  exact h14 (c4.trans c6.symm)
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h24 (c7.trans c25.symm)
  exact h52 (c21.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h48 (c18.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h35 (c9.trans c21.symm)
  exact h30 (c9.trans c14.symm)
  exact h14 (c4.trans c6.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h24 (c7.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h48 (c18.trans c24.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  exact h49 (c18.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  exact h46 (c16.trans c26.symm)
  exact h27 (c8.trans c22.symm)
  exact h25 (c8.trans c9.symm)
  exact h7 (c1.trans c22.symm)
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h40 (c12.trans c23.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h13 (c3.trans c17.symm)
  exact h32 (c9.trans c17.symm)
  exact h16 (c4.trans c27.symm)
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  exact h11 (c3.trans c4.symm)
  rcases fin3 (col 4) with c4 | c4 | c4
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h15 (c4.trans c10.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h6 (c1.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h44 (c14.trans c26.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 17) with c17 | c17 | c17
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  exact h26 (c8.trans c16.symm)
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  exact h13 (c3.trans c17.symm)
  exact h32 (c9.trans c17.symm)
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  exact h26 (c8.trans c16.symm)
  exact h25 (c8.trans c9.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 17) with c17 | c17 | c17
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h13 (c3.trans c17.symm)
  exact h32 (c9.trans c17.symm)
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h52 (c21.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h35 (c9.trans c21.symm)
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 17) with c17 | c17 | c17
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  exact h13 (c3.trans c17.symm)
  exact h32 (c9.trans c17.symm)
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  exact h26 (c8.trans c16.symm)
  exact h25 (c8.trans c9.symm)
  exact h20 (c6.trans c13.symm)
  exact h42 (c13.trans c16.symm)
  exact h30 (c9.trans c14.symm)
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h7 (c1.trans c22.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 17) with c17 | c17 | c17
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h52 (c21.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h35 (c9.trans c21.symm)
  exact h30 (c9.trans c14.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  exact h47 (c17.trans c22.symm)
  exact h32 (c9.trans c17.symm)
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  exact h46 (c16.trans c26.symm)
  exact h27 (c8.trans c22.symm)
  exact h25 (c8.trans c9.symm)
  exact h21 (c6.trans c26.symm)
  exact h53 (c22.trans c26.symm)
  exact h33 (c9.trans c19.symm)
  exact h5 (c1.trans c10.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  exact h11 (c3.trans c4.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 17) with c17 | c17 | c17
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h47 (c17.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h44 (c14.trans c26.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h52 (c21.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h35 (c9.trans c21.symm)
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  exact h20 (c6.trans c13.symm)
  exact h42 (c13.trans c16.symm)
  exact h6 (c1.trans c19.symm)
  exact h30 (c9.trans c14.symm)
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h52 (c21.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h35 (c9.trans c21.symm)
  exact h30 (c9.trans c14.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 5) with c5 | c5 | c5
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h19 (c5.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h38 (c12.trans c18.symm)
  exact h40 (c12.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h40 (c12.trans c23.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h16 (c4.trans c27.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h39 (c12.trans c20.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h54 (c23.trans c27.symm)
  exact h23 (c7.trans c12.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  exact h21 (c6.trans c26.symm)
  exact h46 (c16.trans c26.symm)
  exact h27 (c8.trans c22.symm)
  exact h25 (c8.trans c9.symm)
  exact h7 (c1.trans c22.symm)
  exact h13 (c3.trans c17.symm)
  exact h32 (c9.trans c17.symm)
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  exact h4 (c1.trans c3.symm)
  exact h28 (c9.trans c10.symm)
  exact h8 (c2.trans c4.symm)
  rcases fin3 (col 3) with c3 | c3 | c3
  rcases fin3 (col 11) with c11 | c11 | c11
  exact h12 (c3.trans c11.symm)
  rcases fin3 (col 27) with c27 | c27 | c27
  rcases fin3 (col 23) with c23 | c23 | c23
  exact h54 (c23.trans c27.symm)
  exact h10 (c2.trans c23.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  exact h13 (c3.trans c17.symm)
  rcases fin3 (col 20) with c20 | c20 | c20
  exact h51 (c20.trans c27.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 1) with c1 | c1 | c1
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 10) with c10 | c10 | c10
  rcases fin3 (col 19) with c19 | c19 | c19
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h49 (c18.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h3 (c0.trans c25.symm)
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h49 (c18.trans c25.symm)
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  exact h31 (c9.trans c15.symm)
  exact h25 (c8.trans c9.symm)
  exact h46 (c16.trans c26.symm)
  exact h42 (c13.trans c16.symm)
  exact h44 (c14.trans c26.symm)
  exact h30 (c9.trans c14.symm)
  exact h21 (c6.trans c26.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h49 (c18.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h3 (c0.trans c25.symm)
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  exact h41 (c13.trans c14.symm)
  exact h30 (c9.trans c14.symm)
  exact h20 (c6.trans c13.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h49 (c18.trans c25.symm)
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  exact h31 (c9.trans c15.symm)
  exact h26 (c8.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  exact h25 (c8.trans c9.symm)
  exact h7 (c1.trans c22.symm)
  exact h53 (c22.trans c26.symm)
  exact h6 (c1.trans c19.symm)
  exact h33 (c9.trans c19.symm)
  exact h5 (c1.trans c10.symm)
  exact h15 (c4.trans c10.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  rcases fin3 (col 8) with c8 | c8 | c8
  exact h27 (c8.trans c22.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 19) with c19 | c19 | c19
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h49 (c18.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h3 (c0.trans c25.symm)
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h49 (c18.trans c25.symm)
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  exact h31 (c9.trans c15.symm)
  exact h26 (c8.trans c16.symm)
  exact h42 (c13.trans c16.symm)
  exact h50 (c19.trans c26.symm)
  exact h6 (c1.trans c19.symm)
  exact h44 (c14.trans c26.symm)
  exact h30 (c9.trans c14.symm)
  exact h21 (c6.trans c26.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  rcases fin3 (col 15) with c15 | c15 | c15
  exact h45 (c15.trans c16.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 6) with c6 | c6 | c6
  rcases fin3 (col 14) with c14 | c14 | c14
  rcases fin3 (col 21) with c21 | c21 | c21
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h52 (c21.trans c25.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h49 (c18.trans c25.symm)
  exact h0 (c0.trans c13.symm)
  exact h3 (c0.trans c25.symm)
  exact h43 (c13.trans c21.symm)
  exact h35 (c9.trans c21.symm)
  exact h41 (c13.trans c14.symm)
  exact h30 (c9.trans c14.symm)
  exact h20 (c6.trans c13.symm)
  exact h14 (c4.trans c6.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  rcases fin3 (col 25) with c25 | c25 | c25
  exact h3 (c0.trans c25.symm)
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  exact h2 (c0.trans c24.symm)
  exact h48 (c18.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h49 (c18.trans c25.symm)
  exact h1 (c0.trans c15.symm)
  exact h0 (c0.trans c13.symm)
  exact h31 (c9.trans c15.symm)
  exact h26 (c8.trans c16.symm)
  exact h46 (c16.trans c26.symm)
  exact h25 (c8.trans c9.symm)
  exact h47 (c17.trans c22.symm)
  exact h7 (c1.trans c22.symm)
  exact h22 (c7.trans c9.symm)
  exact h39 (c12.trans c20.symm)
  exact h40 (c12.trans c23.symm)
  exact h34 (c9.trans c20.symm)
  exact h32 (c9.trans c17.symm)
  exact h37 (c11.trans c27.symm)
  exact h16 (c4.trans c27.symm)
  exact h29 (c9.trans c11.symm)
  rcases fin3 (col 11) with c11 | c11 | c11
  rcases fin3 (col 27) with c27 | c27 | c27
  exact h37 (c11.trans c27.symm)
  rcases fin3 (col 17) with c17 | c17 | c17
  rcases fin3 (col 20) with c20 | c20 | c20
  rcases fin3 (col 1) with c1 | c1 | c1
  rcases fin3 (col 10) with c10 | c10 | c10
  exact h5 (c1.trans c10.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h6 (c1.trans c19.symm)
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h21 (c6.trans c26.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h44 (c14.trans c26.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h52 (c21.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h35 (c9.trans c21.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h46 (c16.trans c26.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  exact h26 (c8.trans c16.symm)
  exact h25 (c8.trans c9.symm)
  exact h42 (c13.trans c16.symm)
  exact h30 (c9.trans c14.symm)
  exact h14 (c4.trans c6.symm)
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h7 (c1.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h52 (c21.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h35 (c9.trans c21.symm)
  exact h30 (c9.trans c14.symm)
  exact h14 (c4.trans c6.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  exact h46 (c16.trans c26.symm)
  exact h27 (c8.trans c22.symm)
  exact h25 (c8.trans c9.symm)
  exact h53 (c22.trans c26.symm)
  exact h33 (c9.trans c19.symm)
  exact h15 (c4.trans c10.symm)
  exact h4 (c1.trans c3.symm)
  rcases fin3 (col 22) with c22 | c22 | c22
  exact h47 (c17.trans c22.symm)
  rcases fin3 (col 8) with c8 | c8 | c8
  rcases fin3 (col 26) with c26 | c26 | c26
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h21 (c6.trans c26.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h44 (c14.trans c26.symm)
  rcases fin3 (col 19) with c19 | c19 | c19
  exact h50 (c19.trans c26.symm)
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h1 (c0.trans c15.symm)
  exact h31 (c9.trans c15.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h52 (c21.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h35 (c9.trans c21.symm)
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  exact h42 (c13.trans c16.symm)
  exact h6 (c1.trans c19.symm)
  exact h30 (c9.trans c14.symm)
  exact h14 (c4.trans c6.symm)
  exact h53 (c22.trans c26.symm)
  rcases fin3 (col 16) with c16 | c16 | c16
  exact h26 (c8.trans c16.symm)
  rcases fin3 (col 15) with c15 | c15 | c15
  rcases fin3 (col 13) with c13 | c13 | c13
  rcases fin3 (col 6) with c6 | c6 | c6
  exact h20 (c6.trans c13.symm)
  rcases fin3 (col 14) with c14 | c14 | c14
  exact h41 (c13.trans c14.symm)
  rcases fin3 (col 21) with c21 | c21 | c21
  exact h43 (c13.trans c21.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h0 (c0.trans c13.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  exact h23 (c7.trans c12.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h22 (c7.trans c9.symm)
  exact h52 (c21.trans c25.symm)
  exact h3 (c0.trans c25.symm)
  exact h35 (c9.trans c21.symm)
  exact h30 (c9.trans c14.symm)
  exact h14 (c4.trans c6.symm)
  exact h42 (c13.trans c16.symm)
  rcases fin3 (col 0) with c0 | c0 | c0
  exact h1 (c0.trans c15.symm)
  rcases fin3 (col 24) with c24 | c24 | c24
  rcases fin3 (col 12) with c12 | c12 | c12
  exact h39 (c12.trans c20.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  exact h38 (c12.trans c18.symm)
  rcases fin3 (col 25) with c25 | c25 | c25
  rcases fin3 (col 7) with c7 | c7 | c7
  exact h24 (c7.trans c25.symm)
  exact h23 (c7.trans c12.symm)
  exact h22 (c7.trans c9.symm)
  exact h3 (c0.trans c25.symm)
  exact h49 (c18.trans c25.symm)
  rcases fin3 (col 18) with c18 | c18 | c18
  exact h48 (c18.trans c24.symm)
  rcases fin3 (col 23) with c23 | c23 | c23
  rcases fin3 (col 5) with c5 | c5 | c5
  exact h19 (c5.trans c23.symm)
  exact h18 (c5.trans c18.symm)
  exact h17 (c5.trans c9.symm)
  exact h10 (c2.trans c23.symm)
  exact h40 (c12.trans c23.symm)
  exact h38 (c12.trans c18.symm)
  exact h2 (c0.trans c24.symm)
  exact h36 (c9.trans c24.symm)
  exact h0 (c0.trans c13.symm)
  exact h45 (c15.trans c16.symm)
  exact h31 (c9.trans c15.symm)
  exact h46 (c16.trans c26.symm)
  exact h27 (c8.trans c22.symm)
  exact h25 (c8.trans c9.symm)
  exact h7 (c1.trans c22.symm)
  exact h51 (c20.trans c27.symm)
  exact h34 (c9.trans c20.symm)
  exact h13 (c3.trans c17.symm)
  exact h32 (c9.trans c17.symm)
  exact h16 (c4.trans c27.symm)
  exact h12 (c3.trans c11.symm)
  exact h29 (c9.trans c11.symm)
  exact h11 (c3.trans c4.symm)
  exact h9 (c2.trans c9.symm)
