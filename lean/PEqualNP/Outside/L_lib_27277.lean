import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27277 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 14), (0, 21), (0, 23), (1, 8), (1, 11), (1, 13), (1, 14), (2, 4), (2, 16), (2, 17), (2, 19), (3, 12), (3, 13), (3, 16), (4, 17), (4, 19), (5, 8), (5, 11), (5, 21), (5, 23), (6, 10), (6, 14), (6, 23), (6, 24), (7, 9), (7, 13), (7, 17), (8, 20), (8, 22), (9, 12), (9, 17), (10, 15), (10, 22), (11, 13), (11, 21), (12, 17), (13, 16), (13, 19), (13, 21), (14, 22), (15, 18), (15, 24), (18, 20), (18, 22), (20, 23), (20, 24)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, h⟩
  have h0 : col 0 ≠ col 2 := h (0, 2) (by simp)
  have h1 : col 0 ≠ col 14 := h (0, 14) (by simp)
  have h2 : col 0 ≠ col 21 := h (0, 21) (by simp)
  have h3 : col 0 ≠ col 23 := h (0, 23) (by simp)
  have h4 : col 1 ≠ col 8 := h (1, 8) (by simp)
  have h5 : col 1 ≠ col 11 := h (1, 11) (by simp)
  have h6 : col 1 ≠ col 13 := h (1, 13) (by simp)
  have h7 : col 1 ≠ col 14 := h (1, 14) (by simp)
  have h8 : col 2 ≠ col 4 := h (2, 4) (by simp)
  have h9 : col 2 ≠ col 16 := h (2, 16) (by simp)
  have h10 : col 2 ≠ col 17 := h (2, 17) (by simp)
  have h11 : col 2 ≠ col 19 := h (2, 19) (by simp)
  have h12 : col 3 ≠ col 12 := h (3, 12) (by simp)
  have h13 : col 3 ≠ col 13 := h (3, 13) (by simp)
  have h14 : col 3 ≠ col 16 := h (3, 16) (by simp)
  have h15 : col 4 ≠ col 17 := h (4, 17) (by simp)
  have h16 : col 4 ≠ col 19 := h (4, 19) (by simp)
  have h17 : col 5 ≠ col 8 := h (5, 8) (by simp)
  have h18 : col 5 ≠ col 11 := h (5, 11) (by simp)
  have h19 : col 5 ≠ col 21 := h (5, 21) (by simp)
  have h20 : col 5 ≠ col 23 := h (5, 23) (by simp)
  have h21 : col 6 ≠ col 10 := h (6, 10) (by simp)
  have h22 : col 6 ≠ col 14 := h (6, 14) (by simp)
  have h23 : col 6 ≠ col 23 := h (6, 23) (by simp)
  have h24 : col 6 ≠ col 24 := h (6, 24) (by simp)
  have h25 : col 7 ≠ col 9 := h (7, 9) (by simp)
  have h26 : col 7 ≠ col 13 := h (7, 13) (by simp)
  have h27 : col 7 ≠ col 17 := h (7, 17) (by simp)
  have h28 : col 8 ≠ col 20 := h (8, 20) (by simp)
  have h29 : col 8 ≠ col 22 := h (8, 22) (by simp)
  have h30 : col 9 ≠ col 12 := h (9, 12) (by simp)
  have h31 : col 9 ≠ col 17 := h (9, 17) (by simp)
  have h32 : col 10 ≠ col 15 := h (10, 15) (by simp)
  have h33 : col 10 ≠ col 22 := h (10, 22) (by simp)
  have h34 : col 11 ≠ col 13 := h (11, 13) (by simp)
  have h35 : col 11 ≠ col 21 := h (11, 21) (by simp)
  have h36 : col 12 ≠ col 17 := h (12, 17) (by simp)
  have h37 : col 13 ≠ col 16 := h (13, 16) (by simp)
  have h38 : col 13 ≠ col 19 := h (13, 19) (by simp)
  have h39 : col 13 ≠ col 21 := h (13, 21) (by simp)
  have h40 : col 14 ≠ col 22 := h (14, 22) (by simp)
  have h41 : col 15 ≠ col 18 := h (15, 18) (by simp)
  have h42 : col 15 ≠ col 24 := h (15, 24) (by simp)
  have h43 : col 18 ≠ col 20 := h (18, 20) (by simp)
  have h44 : col 18 ≠ col 22 := h (18, 22) (by simp)
  have h45 : col 20 ≠ col 23 := h (20, 23) (by simp)
  have h46 : col 20 ≠ col 24 := h (20, 24) (by simp)
  have fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases fin3 (col 13) with c13 | c13 | c13
  · rcases fin3 (col 1) with c1 | c1 | c1
    · exact h6 (c1.trans c13.symm)
    · rcases fin3 (col 11) with c11 | c11 | c11
      · exact h34 (c11.trans c13.symm)
      · exact h5 (c1.trans c11.symm)
      · rcases fin3 (col 21) with c21 | c21 | c21
        · exact h39 (c13.trans c21.symm)
        · rcases fin3 (col 5) with c5 | c5 | c5
          · rcases fin3 (col 8) with c8 | c8 | c8
            · exact h17 (c5.trans c8.symm)
            · exact h4 (c1.trans c8.symm)
            · rcases fin3 (col 0) with c0 | c0 | c0
              · rcases fin3 (col 14) with c14 | c14 | c14
                · exact h1 (c0.trans c14.symm)
                · exact h7 (c1.trans c14.symm)
                · rcases fin3 (col 2) with c2 | c2 | c2
                  · exact h0 (c0.trans c2.symm)
                  · rcases fin3 (col 16) with c16 | c16 | c16
                    · exact h37 (c13.trans c16.symm)
                    · exact h9 (c2.trans c16.symm)
                    · rcases fin3 (col 3) with c3 | c3 | c3
                      · exact h13 (c3.trans c13.symm)
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · exact h38 (c13.trans c19.symm)
                        · exact h11 (c2.trans c19.symm)
                        · rcases fin3 (col 4) with c4 | c4 | c4
                          · rcases fin3 (col 17) with c17 | c17 | c17
                            · exact h15 (c4.trans c17.symm)
                            · exact h10 (c2.trans c17.symm)
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · exact h26 (c7.trans c13.symm)
                              · rcases fin3 (col 9) with c9 | c9 | c9
                                · rcases fin3 (col 12) with c12 | c12 | c12
                                  · exact h30 (c9.trans c12.symm)
                                  · exact h12 (c3.trans c12.symm)
                                  · exact h36 (c12.trans c17.symm)
                                · exact h25 (c7.trans c9.symm)
                                · exact h31 (c9.trans c17.symm)
                              · exact h27 (c7.trans c17.symm)
                          · exact h8 (c2.trans c4.symm)
                          · exact h16 (c4.trans c19.symm)
                      · exact h14 (c3.trans c16.symm)
                  · rcases fin3 (col 16) with c16 | c16 | c16
                    · exact h37 (c13.trans c16.symm)
                    · rcases fin3 (col 3) with c3 | c3 | c3
                      · exact h13 (c3.trans c13.symm)
                      · exact h14 (c3.trans c16.symm)
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · exact h38 (c13.trans c19.symm)
                        · rcases fin3 (col 4) with c4 | c4 | c4
                          · rcases fin3 (col 17) with c17 | c17 | c17
                            · exact h15 (c4.trans c17.symm)
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · exact h26 (c7.trans c13.symm)
                              · exact h27 (c7.trans c17.symm)
                              · rcases fin3 (col 9) with c9 | c9 | c9
                                · rcases fin3 (col 12) with c12 | c12 | c12
                                  · exact h30 (c9.trans c12.symm)
                                  · exact h36 (c12.trans c17.symm)
                                  · exact h12 (c3.trans c12.symm)
                                · exact h31 (c9.trans c17.symm)
                                · exact h25 (c7.trans c9.symm)
                            · exact h10 (c2.trans c17.symm)
                          · exact h16 (c4.trans c19.symm)
                          · exact h8 (c2.trans c4.symm)
                        · exact h11 (c2.trans c19.symm)
                    · exact h9 (c2.trans c16.symm)
              · exact h2 (c0.trans c21.symm)
              · rcases fin3 (col 14) with c14 | c14 | c14
                · rcases fin3 (col 22) with c22 | c22 | c22
                  · exact h40 (c14.trans c22.symm)
                  · rcases fin3 (col 23) with c23 | c23 | c23
                    · exact h20 (c5.trans c23.symm)
                    · rcases fin3 (col 6) with c6 | c6 | c6
                      · exact h22 (c6.trans c14.symm)
                      · exact h23 (c6.trans c23.symm)
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · rcases fin3 (col 10) with c10 | c10 | c10
                          · rcases fin3 (col 18) with c18 | c18 | c18
                            · exact h43 (c18.trans c20.symm)
                            · exact h44 (c18.trans c22.symm)
                            · rcases fin3 (col 15) with c15 | c15 | c15
                              · exact h32 (c10.trans c15.symm)
                              · rcases fin3 (col 24) with c24 | c24 | c24
                                · exact h46 (c20.trans c24.symm)
                                · exact h42 (c15.trans c24.symm)
                                · exact h24 (c6.trans c24.symm)
                              · exact h41 (c15.trans c18.symm)
                          · exact h33 (c10.trans c22.symm)
                          · exact h21 (c6.trans c10.symm)
                        · exact h45 (c20.trans c23.symm)
                        · exact h28 (c8.trans c20.symm)
                    · exact h3 (c0.trans c23.symm)
                  · exact h29 (c8.trans c22.symm)
                · exact h7 (c1.trans c14.symm)
                · exact h1 (c0.trans c14.symm)
          · exact h19 (c5.trans c21.symm)
          · exact h18 (c5.trans c11.symm)
        · exact h35 (c11.trans c21.symm)
    · rcases fin3 (col 11) with c11 | c11 | c11
      · exact h34 (c11.trans c13.symm)
      · rcases fin3 (col 21) with c21 | c21 | c21
        · exact h39 (c13.trans c21.symm)
        · exact h35 (c11.trans c21.symm)
        · rcases fin3 (col 5) with c5 | c5 | c5
          · rcases fin3 (col 8) with c8 | c8 | c8
            · exact h17 (c5.trans c8.symm)
            · rcases fin3 (col 0) with c0 | c0 | c0
              · rcases fin3 (col 14) with c14 | c14 | c14
                · exact h1 (c0.trans c14.symm)
                · rcases fin3 (col 2) with c2 | c2 | c2
                  · exact h0 (c0.trans c2.symm)
                  · rcases fin3 (col 16) with c16 | c16 | c16
                    · exact h37 (c13.trans c16.symm)
                    · exact h9 (c2.trans c16.symm)
                    · rcases fin3 (col 3) with c3 | c3 | c3
                      · exact h13 (c3.trans c13.symm)
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · exact h38 (c13.trans c19.symm)
                        · exact h11 (c2.trans c19.symm)
                        · rcases fin3 (col 4) with c4 | c4 | c4
                          · rcases fin3 (col 17) with c17 | c17 | c17
                            · exact h15 (c4.trans c17.symm)
                            · exact h10 (c2.trans c17.symm)
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · exact h26 (c7.trans c13.symm)
                              · rcases fin3 (col 9) with c9 | c9 | c9
                                · rcases fin3 (col 12) with c12 | c12 | c12
                                  · exact h30 (c9.trans c12.symm)
                                  · exact h12 (c3.trans c12.symm)
                                  · exact h36 (c12.trans c17.symm)
                                · exact h25 (c7.trans c9.symm)
                                · exact h31 (c9.trans c17.symm)
                              · exact h27 (c7.trans c17.symm)
                          · exact h8 (c2.trans c4.symm)
                          · exact h16 (c4.trans c19.symm)
                      · exact h14 (c3.trans c16.symm)
                  · rcases fin3 (col 16) with c16 | c16 | c16
                    · exact h37 (c13.trans c16.symm)
                    · rcases fin3 (col 3) with c3 | c3 | c3
                      · exact h13 (c3.trans c13.symm)
                      · exact h14 (c3.trans c16.symm)
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · exact h38 (c13.trans c19.symm)
                        · rcases fin3 (col 4) with c4 | c4 | c4
                          · rcases fin3 (col 17) with c17 | c17 | c17
                            · exact h15 (c4.trans c17.symm)
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · exact h26 (c7.trans c13.symm)
                              · exact h27 (c7.trans c17.symm)
                              · rcases fin3 (col 9) with c9 | c9 | c9
                                · rcases fin3 (col 12) with c12 | c12 | c12
                                  · exact h30 (c9.trans c12.symm)
                                  · exact h36 (c12.trans c17.symm)
                                  · exact h12 (c3.trans c12.symm)
                                · exact h31 (c9.trans c17.symm)
                                · exact h25 (c7.trans c9.symm)
                            · exact h10 (c2.trans c17.symm)
                          · exact h16 (c4.trans c19.symm)
                          · exact h8 (c2.trans c4.symm)
                        · exact h11 (c2.trans c19.symm)
                    · exact h9 (c2.trans c16.symm)
                · exact h7 (c1.trans c14.symm)
              · rcases fin3 (col 14) with c14 | c14 | c14
                · rcases fin3 (col 22) with c22 | c22 | c22
                  · exact h40 (c14.trans c22.symm)
                  · exact h29 (c8.trans c22.symm)
                  · rcases fin3 (col 23) with c23 | c23 | c23
                    · exact h20 (c5.trans c23.symm)
                    · exact h3 (c0.trans c23.symm)
                    · rcases fin3 (col 6) with c6 | c6 | c6
                      · exact h22 (c6.trans c14.symm)
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · rcases fin3 (col 10) with c10 | c10 | c10
                          · rcases fin3 (col 18) with c18 | c18 | c18
                            · exact h43 (c18.trans c20.symm)
                            · rcases fin3 (col 15) with c15 | c15 | c15
                              · exact h32 (c10.trans c15.symm)
                              · exact h41 (c15.trans c18.symm)
                              · rcases fin3 (col 24) with c24 | c24 | c24
                                · exact h46 (c20.trans c24.symm)
                                · exact h24 (c6.trans c24.symm)
                                · exact h42 (c15.trans c24.symm)
                            · exact h44 (c18.trans c22.symm)
                          · exact h21 (c6.trans c10.symm)
                          · exact h33 (c10.trans c22.symm)
                        · exact h28 (c8.trans c20.symm)
                        · exact h45 (c20.trans c23.symm)
                      · exact h23 (c6.trans c23.symm)
                · exact h1 (c0.trans c14.symm)
                · exact h7 (c1.trans c14.symm)
              · exact h2 (c0.trans c21.symm)
            · exact h4 (c1.trans c8.symm)
          · exact h18 (c5.trans c11.symm)
          · exact h19 (c5.trans c21.symm)
      · exact h5 (c1.trans c11.symm)
  · rcases fin3 (col 1) with c1 | c1 | c1
    · rcases fin3 (col 11) with c11 | c11 | c11
      · exact h5 (c1.trans c11.symm)
      · exact h34 (c11.trans c13.symm)
      · rcases fin3 (col 21) with c21 | c21 | c21
        · rcases fin3 (col 5) with c5 | c5 | c5
          · exact h19 (c5.trans c21.symm)
          · rcases fin3 (col 8) with c8 | c8 | c8
            · exact h4 (c1.trans c8.symm)
            · exact h17 (c5.trans c8.symm)
            · rcases fin3 (col 0) with c0 | c0 | c0
              · exact h2 (c0.trans c21.symm)
              · rcases fin3 (col 14) with c14 | c14 | c14
                · exact h7 (c1.trans c14.symm)
                · exact h1 (c0.trans c14.symm)
                · rcases fin3 (col 2) with c2 | c2 | c2
                  · rcases fin3 (col 16) with c16 | c16 | c16
                    · exact h9 (c2.trans c16.symm)
                    · exact h37 (c13.trans c16.symm)
                    · rcases fin3 (col 3) with c3 | c3 | c3
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · exact h11 (c2.trans c19.symm)
                        · exact h38 (c13.trans c19.symm)
                        · rcases fin3 (col 4) with c4 | c4 | c4
                          · exact h8 (c2.trans c4.symm)
                          · rcases fin3 (col 17) with c17 | c17 | c17
                            · exact h10 (c2.trans c17.symm)
                            · exact h15 (c4.trans c17.symm)
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · rcases fin3 (col 9) with c9 | c9 | c9
                                · exact h25 (c7.trans c9.symm)
                                · rcases fin3 (col 12) with c12 | c12 | c12
                                  · exact h12 (c3.trans c12.symm)
                                  · exact h30 (c9.trans c12.symm)
                                  · exact h36 (c12.trans c17.symm)
                                · exact h31 (c9.trans c17.symm)
                              · exact h26 (c7.trans c13.symm)
                              · exact h27 (c7.trans c17.symm)
                          · exact h16 (c4.trans c19.symm)
                      · exact h13 (c3.trans c13.symm)
                      · exact h14 (c3.trans c16.symm)
                  · exact h0 (c0.trans c2.symm)
                  · rcases fin3 (col 16) with c16 | c16 | c16
                    · rcases fin3 (col 3) with c3 | c3 | c3
                      · exact h14 (c3.trans c16.symm)
                      · exact h13 (c3.trans c13.symm)
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · rcases fin3 (col 4) with c4 | c4 | c4
                          · exact h16 (c4.trans c19.symm)
                          · rcases fin3 (col 17) with c17 | c17 | c17
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · exact h27 (c7.trans c17.symm)
                              · exact h26 (c7.trans c13.symm)
                              · rcases fin3 (col 9) with c9 | c9 | c9
                                · exact h31 (c9.trans c17.symm)
                                · rcases fin3 (col 12) with c12 | c12 | c12
                                  · exact h36 (c12.trans c17.symm)
                                  · exact h30 (c9.trans c12.symm)
                                  · exact h12 (c3.trans c12.symm)
                                · exact h25 (c7.trans c9.symm)
                            · exact h15 (c4.trans c17.symm)
                            · exact h10 (c2.trans c17.symm)
                          · exact h8 (c2.trans c4.symm)
                        · exact h38 (c13.trans c19.symm)
                        · exact h11 (c2.trans c19.symm)
                    · exact h37 (c13.trans c16.symm)
                    · exact h9 (c2.trans c16.symm)
              · rcases fin3 (col 14) with c14 | c14 | c14
                · exact h7 (c1.trans c14.symm)
                · rcases fin3 (col 22) with c22 | c22 | c22
                  · rcases fin3 (col 23) with c23 | c23 | c23
                    · rcases fin3 (col 6) with c6 | c6 | c6
                      · exact h23 (c6.trans c23.symm)
                      · exact h22 (c6.trans c14.symm)
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · exact h45 (c20.trans c23.symm)
                        · rcases fin3 (col 10) with c10 | c10 | c10
                          · exact h33 (c10.trans c22.symm)
                          · rcases fin3 (col 18) with c18 | c18 | c18
                            · exact h44 (c18.trans c22.symm)
                            · exact h43 (c18.trans c20.symm)
                            · rcases fin3 (col 15) with c15 | c15 | c15
                              · rcases fin3 (col 24) with c24 | c24 | c24
                                · exact h42 (c15.trans c24.symm)
                                · exact h46 (c20.trans c24.symm)
                                · exact h24 (c6.trans c24.symm)
                              · exact h32 (c10.trans c15.symm)
                              · exact h41 (c15.trans c18.symm)
                          · exact h21 (c6.trans c10.symm)
                        · exact h28 (c8.trans c20.symm)
                    · exact h20 (c5.trans c23.symm)
                    · exact h3 (c0.trans c23.symm)
                  · exact h40 (c14.trans c22.symm)
                  · exact h29 (c8.trans c22.symm)
                · exact h1 (c0.trans c14.symm)
          · exact h18 (c5.trans c11.symm)
        · exact h39 (c13.trans c21.symm)
        · exact h35 (c11.trans c21.symm)
    · exact h6 (c1.trans c13.symm)
    · rcases fin3 (col 11) with c11 | c11 | c11
      · rcases fin3 (col 21) with c21 | c21 | c21
        · exact h35 (c11.trans c21.symm)
        · exact h39 (c13.trans c21.symm)
        · rcases fin3 (col 5) with c5 | c5 | c5
          · exact h18 (c5.trans c11.symm)
          · rcases fin3 (col 8) with c8 | c8 | c8
            · rcases fin3 (col 0) with c0 | c0 | c0
              · rcases fin3 (col 14) with c14 | c14 | c14
                · exact h1 (c0.trans c14.symm)
                · rcases fin3 (col 22) with c22 | c22 | c22
                  · exact h29 (c8.trans c22.symm)
                  · exact h40 (c14.trans c22.symm)
                  · rcases fin3 (col 23) with c23 | c23 | c23
                    · exact h3 (c0.trans c23.symm)
                    · exact h20 (c5.trans c23.symm)
                    · rcases fin3 (col 6) with c6 | c6 | c6
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · exact h28 (c8.trans c20.symm)
                        · rcases fin3 (col 10) with c10 | c10 | c10
                          · exact h21 (c6.trans c10.symm)
                          · rcases fin3 (col 18) with c18 | c18 | c18
                            · rcases fin3 (col 15) with c15 | c15 | c15
                              · exact h41 (c15.trans c18.symm)
                              · exact h32 (c10.trans c15.symm)
                              · rcases fin3 (col 24) with c24 | c24 | c24
                                · exact h24 (c6.trans c24.symm)
                                · exact h46 (c20.trans c24.symm)
                                · exact h42 (c15.trans c24.symm)
                            · exact h43 (c18.trans c20.symm)
                            · exact h44 (c18.trans c22.symm)
                          · exact h33 (c10.trans c22.symm)
                        · exact h45 (c20.trans c23.symm)
                      · exact h22 (c6.trans c14.symm)
                      · exact h23 (c6.trans c23.symm)
                · exact h7 (c1.trans c14.symm)
              · rcases fin3 (col 14) with c14 | c14 | c14
                · rcases fin3 (col 2) with c2 | c2 | c2
                  · rcases fin3 (col 16) with c16 | c16 | c16
                    · exact h9 (c2.trans c16.symm)
                    · exact h37 (c13.trans c16.symm)
                    · rcases fin3 (col 3) with c3 | c3 | c3
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · exact h11 (c2.trans c19.symm)
                        · exact h38 (c13.trans c19.symm)
                        · rcases fin3 (col 4) with c4 | c4 | c4
                          · exact h8 (c2.trans c4.symm)
                          · rcases fin3 (col 17) with c17 | c17 | c17
                            · exact h10 (c2.trans c17.symm)
                            · exact h15 (c4.trans c17.symm)
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · rcases fin3 (col 9) with c9 | c9 | c9
                                · exact h25 (c7.trans c9.symm)
                                · rcases fin3 (col 12) with c12 | c12 | c12
                                  · exact h12 (c3.trans c12.symm)
                                  · exact h30 (c9.trans c12.symm)
                                  · exact h36 (c12.trans c17.symm)
                                · exact h31 (c9.trans c17.symm)
                              · exact h26 (c7.trans c13.symm)
                              · exact h27 (c7.trans c17.symm)
                          · exact h16 (c4.trans c19.symm)
                      · exact h13 (c3.trans c13.symm)
                      · exact h14 (c3.trans c16.symm)
                  · exact h0 (c0.trans c2.symm)
                  · rcases fin3 (col 16) with c16 | c16 | c16
                    · rcases fin3 (col 3) with c3 | c3 | c3
                      · exact h14 (c3.trans c16.symm)
                      · exact h13 (c3.trans c13.symm)
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · rcases fin3 (col 4) with c4 | c4 | c4
                          · exact h16 (c4.trans c19.symm)
                          · rcases fin3 (col 17) with c17 | c17 | c17
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · exact h27 (c7.trans c17.symm)
                              · exact h26 (c7.trans c13.symm)
                              · rcases fin3 (col 9) with c9 | c9 | c9
                                · exact h31 (c9.trans c17.symm)
                                · rcases fin3 (col 12) with c12 | c12 | c12
                                  · exact h36 (c12.trans c17.symm)
                                  · exact h30 (c9.trans c12.symm)
                                  · exact h12 (c3.trans c12.symm)
                                · exact h25 (c7.trans c9.symm)
                            · exact h15 (c4.trans c17.symm)
                            · exact h10 (c2.trans c17.symm)
                          · exact h8 (c2.trans c4.symm)
                        · exact h38 (c13.trans c19.symm)
                        · exact h11 (c2.trans c19.symm)
                    · exact h37 (c13.trans c16.symm)
                    · exact h9 (c2.trans c16.symm)
                · exact h1 (c0.trans c14.symm)
                · exact h7 (c1.trans c14.symm)
              · exact h2 (c0.trans c21.symm)
            · exact h17 (c5.trans c8.symm)
            · exact h4 (c1.trans c8.symm)
          · exact h19 (c5.trans c21.symm)
      · exact h34 (c11.trans c13.symm)
      · exact h5 (c1.trans c11.symm)
  · rcases fin3 (col 1) with c1 | c1 | c1
    · rcases fin3 (col 11) with c11 | c11 | c11
      · exact h5 (c1.trans c11.symm)
      · rcases fin3 (col 21) with c21 | c21 | c21
        · rcases fin3 (col 5) with c5 | c5 | c5
          · exact h19 (c5.trans c21.symm)
          · exact h18 (c5.trans c11.symm)
          · rcases fin3 (col 8) with c8 | c8 | c8
            · exact h4 (c1.trans c8.symm)
            · rcases fin3 (col 0) with c0 | c0 | c0
              · exact h2 (c0.trans c21.symm)
              · rcases fin3 (col 14) with c14 | c14 | c14
                · exact h7 (c1.trans c14.symm)
                · exact h1 (c0.trans c14.symm)
                · rcases fin3 (col 22) with c22 | c22 | c22
                  · rcases fin3 (col 23) with c23 | c23 | c23
                    · rcases fin3 (col 6) with c6 | c6 | c6
                      · exact h23 (c6.trans c23.symm)
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · exact h45 (c20.trans c23.symm)
                        · exact h28 (c8.trans c20.symm)
                        · rcases fin3 (col 10) with c10 | c10 | c10
                          · exact h33 (c10.trans c22.symm)
                          · exact h21 (c6.trans c10.symm)
                          · rcases fin3 (col 18) with c18 | c18 | c18
                            · exact h44 (c18.trans c22.symm)
                            · rcases fin3 (col 15) with c15 | c15 | c15
                              · rcases fin3 (col 24) with c24 | c24 | c24
                                · exact h42 (c15.trans c24.symm)
                                · exact h24 (c6.trans c24.symm)
                                · exact h46 (c20.trans c24.symm)
                              · exact h41 (c15.trans c18.symm)
                              · exact h32 (c10.trans c15.symm)
                            · exact h43 (c18.trans c20.symm)
                      · exact h22 (c6.trans c14.symm)
                    · exact h3 (c0.trans c23.symm)
                    · exact h20 (c5.trans c23.symm)
                  · exact h29 (c8.trans c22.symm)
                  · exact h40 (c14.trans c22.symm)
              · rcases fin3 (col 14) with c14 | c14 | c14
                · exact h7 (c1.trans c14.symm)
                · rcases fin3 (col 2) with c2 | c2 | c2
                  · rcases fin3 (col 16) with c16 | c16 | c16
                    · exact h9 (c2.trans c16.symm)
                    · rcases fin3 (col 3) with c3 | c3 | c3
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · exact h11 (c2.trans c19.symm)
                        · rcases fin3 (col 4) with c4 | c4 | c4
                          · exact h8 (c2.trans c4.symm)
                          · exact h16 (c4.trans c19.symm)
                          · rcases fin3 (col 17) with c17 | c17 | c17
                            · exact h10 (c2.trans c17.symm)
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · rcases fin3 (col 9) with c9 | c9 | c9
                                · exact h25 (c7.trans c9.symm)
                                · exact h31 (c9.trans c17.symm)
                                · rcases fin3 (col 12) with c12 | c12 | c12
                                  · exact h12 (c3.trans c12.symm)
                                  · exact h36 (c12.trans c17.symm)
                                  · exact h30 (c9.trans c12.symm)
                              · exact h27 (c7.trans c17.symm)
                              · exact h26 (c7.trans c13.symm)
                            · exact h15 (c4.trans c17.symm)
                        · exact h38 (c13.trans c19.symm)
                      · exact h14 (c3.trans c16.symm)
                      · exact h13 (c3.trans c13.symm)
                    · exact h37 (c13.trans c16.symm)
                  · rcases fin3 (col 16) with c16 | c16 | c16
                    · rcases fin3 (col 3) with c3 | c3 | c3
                      · exact h14 (c3.trans c16.symm)
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · rcases fin3 (col 4) with c4 | c4 | c4
                          · exact h16 (c4.trans c19.symm)
                          · exact h8 (c2.trans c4.symm)
                          · rcases fin3 (col 17) with c17 | c17 | c17
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · exact h27 (c7.trans c17.symm)
                              · rcases fin3 (col 9) with c9 | c9 | c9
                                · exact h31 (c9.trans c17.symm)
                                · exact h25 (c7.trans c9.symm)
                                · rcases fin3 (col 12) with c12 | c12 | c12
                                  · exact h36 (c12.trans c17.symm)
                                  · exact h12 (c3.trans c12.symm)
                                  · exact h30 (c9.trans c12.symm)
                              · exact h26 (c7.trans c13.symm)
                            · exact h10 (c2.trans c17.symm)
                            · exact h15 (c4.trans c17.symm)
                        · exact h11 (c2.trans c19.symm)
                        · exact h38 (c13.trans c19.symm)
                      · exact h13 (c3.trans c13.symm)
                    · exact h9 (c2.trans c16.symm)
                    · exact h37 (c13.trans c16.symm)
                  · exact h0 (c0.trans c2.symm)
                · exact h1 (c0.trans c14.symm)
            · exact h17 (c5.trans c8.symm)
        · exact h35 (c11.trans c21.symm)
        · exact h39 (c13.trans c21.symm)
      · exact h34 (c11.trans c13.symm)
    · rcases fin3 (col 11) with c11 | c11 | c11
      · rcases fin3 (col 21) with c21 | c21 | c21
        · exact h35 (c11.trans c21.symm)
        · rcases fin3 (col 5) with c5 | c5 | c5
          · exact h18 (c5.trans c11.symm)
          · exact h19 (c5.trans c21.symm)
          · rcases fin3 (col 8) with c8 | c8 | c8
            · rcases fin3 (col 0) with c0 | c0 | c0
              · rcases fin3 (col 14) with c14 | c14 | c14
                · exact h1 (c0.trans c14.symm)
                · exact h7 (c1.trans c14.symm)
                · rcases fin3 (col 22) with c22 | c22 | c22
                  · exact h29 (c8.trans c22.symm)
                  · rcases fin3 (col 23) with c23 | c23 | c23
                    · exact h3 (c0.trans c23.symm)
                    · rcases fin3 (col 6) with c6 | c6 | c6
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · exact h28 (c8.trans c20.symm)
                        · exact h45 (c20.trans c23.symm)
                        · rcases fin3 (col 10) with c10 | c10 | c10
                          · exact h21 (c6.trans c10.symm)
                          · exact h33 (c10.trans c22.symm)
                          · rcases fin3 (col 18) with c18 | c18 | c18
                            · rcases fin3 (col 15) with c15 | c15 | c15
                              · exact h41 (c15.trans c18.symm)
                              · rcases fin3 (col 24) with c24 | c24 | c24
                                · exact h24 (c6.trans c24.symm)
                                · exact h42 (c15.trans c24.symm)
                                · exact h46 (c20.trans c24.symm)
                              · exact h32 (c10.trans c15.symm)
                            · exact h44 (c18.trans c22.symm)
                            · exact h43 (c18.trans c20.symm)
                      · exact h23 (c6.trans c23.symm)
                      · exact h22 (c6.trans c14.symm)
                    · exact h20 (c5.trans c23.symm)
                  · exact h40 (c14.trans c22.symm)
              · exact h2 (c0.trans c21.symm)
              · rcases fin3 (col 14) with c14 | c14 | c14
                · rcases fin3 (col 2) with c2 | c2 | c2
                  · rcases fin3 (col 16) with c16 | c16 | c16
                    · exact h9 (c2.trans c16.symm)
                    · rcases fin3 (col 3) with c3 | c3 | c3
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · exact h11 (c2.trans c19.symm)
                        · rcases fin3 (col 4) with c4 | c4 | c4
                          · exact h8 (c2.trans c4.symm)
                          · exact h16 (c4.trans c19.symm)
                          · rcases fin3 (col 17) with c17 | c17 | c17
                            · exact h10 (c2.trans c17.symm)
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · rcases fin3 (col 9) with c9 | c9 | c9
                                · exact h25 (c7.trans c9.symm)
                                · exact h31 (c9.trans c17.symm)
                                · rcases fin3 (col 12) with c12 | c12 | c12
                                  · exact h12 (c3.trans c12.symm)
                                  · exact h36 (c12.trans c17.symm)
                                  · exact h30 (c9.trans c12.symm)
                              · exact h27 (c7.trans c17.symm)
                              · exact h26 (c7.trans c13.symm)
                            · exact h15 (c4.trans c17.symm)
                        · exact h38 (c13.trans c19.symm)
                      · exact h14 (c3.trans c16.symm)
                      · exact h13 (c3.trans c13.symm)
                    · exact h37 (c13.trans c16.symm)
                  · rcases fin3 (col 16) with c16 | c16 | c16
                    · rcases fin3 (col 3) with c3 | c3 | c3
                      · exact h14 (c3.trans c16.symm)
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · rcases fin3 (col 4) with c4 | c4 | c4
                          · exact h16 (c4.trans c19.symm)
                          · exact h8 (c2.trans c4.symm)
                          · rcases fin3 (col 17) with c17 | c17 | c17
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · exact h27 (c7.trans c17.symm)
                              · rcases fin3 (col 9) with c9 | c9 | c9
                                · exact h31 (c9.trans c17.symm)
                                · exact h25 (c7.trans c9.symm)
                                · rcases fin3 (col 12) with c12 | c12 | c12
                                  · exact h36 (c12.trans c17.symm)
                                  · exact h12 (c3.trans c12.symm)
                                  · exact h30 (c9.trans c12.symm)
                              · exact h26 (c7.trans c13.symm)
                            · exact h10 (c2.trans c17.symm)
                            · exact h15 (c4.trans c17.symm)
                        · exact h11 (c2.trans c19.symm)
                        · exact h38 (c13.trans c19.symm)
                      · exact h13 (c3.trans c13.symm)
                    · exact h9 (c2.trans c16.symm)
                    · exact h37 (c13.trans c16.symm)
                  · exact h0 (c0.trans c2.symm)
                · exact h7 (c1.trans c14.symm)
                · exact h1 (c0.trans c14.symm)
            · exact h4 (c1.trans c8.symm)
            · exact h17 (c5.trans c8.symm)
        · exact h39 (c13.trans c21.symm)
      · exact h5 (c1.trans c11.symm)
      · exact h34 (c11.trans c13.symm)
    · exact h6 (c1.trans c13.symm)
