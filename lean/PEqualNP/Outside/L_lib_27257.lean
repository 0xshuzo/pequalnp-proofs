import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27257 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 5), (0, 8), (0, 19), (0, 23), (1, 2), (1, 3), (1, 7), (1, 17), (2, 6), (2, 11), (3, 9), (3, 11), (4, 6), (4, 7), (4, 9), (4, 17), (5, 13), (5, 15), (5, 21), (6, 8), (6, 14), (7, 12), (7, 17), (7, 22), (7, 23), (8, 10), (8, 13), (9, 14), (9, 17), (10, 16), (10, 22), (11, 14), (12, 16), (12, 18), (13, 16), (15, 16), (15, 18), (16, 19), (16, 20), (16, 23), (18, 21), (18, 22), (19, 21), (20, 21), (20, 22)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, h⟩
  have h0 : col 0 ≠ col 5 := h (0, 5) (by simp)
  have h1 : col 0 ≠ col 8 := h (0, 8) (by simp)
  have h2 : col 0 ≠ col 19 := h (0, 19) (by simp)
  have h3 : col 0 ≠ col 23 := h (0, 23) (by simp)
  have h4 : col 1 ≠ col 2 := h (1, 2) (by simp)
  have h5 : col 1 ≠ col 3 := h (1, 3) (by simp)
  have h6 : col 1 ≠ col 7 := h (1, 7) (by simp)
  have h7 : col 1 ≠ col 17 := h (1, 17) (by simp)
  have h8 : col 2 ≠ col 6 := h (2, 6) (by simp)
  have h9 : col 2 ≠ col 11 := h (2, 11) (by simp)
  have h10 : col 3 ≠ col 9 := h (3, 9) (by simp)
  have h11 : col 3 ≠ col 11 := h (3, 11) (by simp)
  have h12 : col 4 ≠ col 6 := h (4, 6) (by simp)
  have h13 : col 4 ≠ col 7 := h (4, 7) (by simp)
  have h14 : col 4 ≠ col 9 := h (4, 9) (by simp)
  have h15 : col 4 ≠ col 17 := h (4, 17) (by simp)
  have h16 : col 5 ≠ col 13 := h (5, 13) (by simp)
  have h17 : col 5 ≠ col 15 := h (5, 15) (by simp)
  have h18 : col 5 ≠ col 21 := h (5, 21) (by simp)
  have h19 : col 6 ≠ col 8 := h (6, 8) (by simp)
  have h20 : col 6 ≠ col 14 := h (6, 14) (by simp)
  have h21 : col 7 ≠ col 12 := h (7, 12) (by simp)
  have h22 : col 7 ≠ col 17 := h (7, 17) (by simp)
  have h23 : col 7 ≠ col 22 := h (7, 22) (by simp)
  have h24 : col 7 ≠ col 23 := h (7, 23) (by simp)
  have h25 : col 8 ≠ col 10 := h (8, 10) (by simp)
  have h26 : col 8 ≠ col 13 := h (8, 13) (by simp)
  have h27 : col 9 ≠ col 14 := h (9, 14) (by simp)
  have h28 : col 9 ≠ col 17 := h (9, 17) (by simp)
  have h29 : col 10 ≠ col 16 := h (10, 16) (by simp)
  have h30 : col 10 ≠ col 22 := h (10, 22) (by simp)
  have h31 : col 11 ≠ col 14 := h (11, 14) (by simp)
  have h32 : col 12 ≠ col 16 := h (12, 16) (by simp)
  have h33 : col 12 ≠ col 18 := h (12, 18) (by simp)
  have h34 : col 13 ≠ col 16 := h (13, 16) (by simp)
  have h35 : col 15 ≠ col 16 := h (15, 16) (by simp)
  have h36 : col 15 ≠ col 18 := h (15, 18) (by simp)
  have h37 : col 16 ≠ col 19 := h (16, 19) (by simp)
  have h38 : col 16 ≠ col 20 := h (16, 20) (by simp)
  have h39 : col 16 ≠ col 23 := h (16, 23) (by simp)
  have h40 : col 18 ≠ col 21 := h (18, 21) (by simp)
  have h41 : col 18 ≠ col 22 := h (18, 22) (by simp)
  have h42 : col 19 ≠ col 21 := h (19, 21) (by simp)
  have h43 : col 20 ≠ col 21 := h (20, 21) (by simp)
  have h44 : col 20 ≠ col 22 := h (20, 22) (by simp)
  have fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases fin3 (col 16) with c16 | c16 | c16
  · rcases fin3 (col 10) with c10 | c10 | c10
    · exact h29 (c10.trans c16.symm)
    · rcases fin3 (col 8) with c8 | c8 | c8
      · rcases fin3 (col 0) with c0 | c0 | c0
        · exact h1 (c0.trans c8.symm)
        · rcases fin3 (col 19) with c19 | c19 | c19
          · exact h37 (c16.trans c19.symm)
          · exact h2 (c0.trans c19.symm)
          · rcases fin3 (col 23) with c23 | c23 | c23
            · exact h39 (c16.trans c23.symm)
            · exact h3 (c0.trans c23.symm)
            · rcases fin3 (col 7) with c7 | c7 | c7
              · rcases fin3 (col 22) with c22 | c22 | c22
                · exact h23 (c7.trans c22.symm)
                · exact h30 (c10.trans c22.symm)
                · rcases fin3 (col 20) with c20 | c20 | c20
                  · exact h38 (c16.trans c20.symm)
                  · rcases fin3 (col 21) with c21 | c21 | c21
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · exact h18 (c5.trans c21.symm)
                      · exact h0 (c0.trans c5.symm)
                      · rcases fin3 (col 18) with c18 | c18 | c18
                        · exact h40 (c18.trans c21.symm)
                        · rcases fin3 (col 15) with c15 | c15 | c15
                          · exact h35 (c15.trans c16.symm)
                          · exact h36 (c15.trans c18.symm)
                          · exact h17 (c5.trans c15.symm)
                        · exact h41 (c18.trans c22.symm)
                    · exact h43 (c20.trans c21.symm)
                    · exact h42 (c19.trans c21.symm)
                  · exact h44 (c20.trans c22.symm)
              · rcases fin3 (col 12) with c12 | c12 | c12
                · exact h32 (c12.trans c16.symm)
                · exact h21 (c7.trans c12.symm)
                · rcases fin3 (col 1) with c1 | c1 | c1
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact h7 (c1.trans c17.symm)
                    · exact h22 (c7.trans c17.symm)
                    · rcases fin3 (col 4) with c4 | c4 | c4
                      · rcases fin3 (col 9) with c9 | c9 | c9
                        · exact h14 (c4.trans c9.symm)
                        · rcases fin3 (col 3) with c3 | c3 | c3
                          · exact h5 (c1.trans c3.symm)
                          · exact h10 (c3.trans c9.symm)
                          · rcases fin3 (col 5) with c5 | c5 | c5
                            · rcases fin3 (col 21) with c21 | c21 | c21
                              · exact h18 (c5.trans c21.symm)
                              · rcases fin3 (col 18) with c18 | c18 | c18
                                · rcases fin3 (col 22) with c22 | c22 | c22
                                  · exact h41 (c18.trans c22.symm)
                                  · exact h23 (c7.trans c22.symm)
                                  · rcases fin3 (col 20) with c20 | c20 | c20
                                    · exact h38 (c16.trans c20.symm)
                                    · exact h43 (c20.trans c21.symm)
                                    · exact h44 (c20.trans c22.symm)
                                · exact h40 (c18.trans c21.symm)
                                · exact h33 (c12.trans c18.symm)
                              · exact h42 (c19.trans c21.symm)
                            · exact h0 (c0.trans c5.symm)
                            · rcases fin3 (col 13) with c13 | c13 | c13
                              · exact h26 (c8.trans c13.symm)
                              · rcases fin3 (col 15) with c15 | c15 | c15
                                · exact h35 (c15.trans c16.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h40 (c18.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h41 (c18.trans c22.symm)
                                      · exact h23 (c7.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h44 (c20.trans c22.symm)
                                    · exact h18 (c5.trans c21.symm)
                                  · exact h36 (c15.trans c18.symm)
                                  · exact h33 (c12.trans c18.symm)
                                · exact h17 (c5.trans c15.symm)
                              · exact h16 (c5.trans c13.symm)
                        · exact h28 (c9.trans c17.symm)
                      · exact h13 (c4.trans c7.symm)
                      · exact h15 (c4.trans c17.symm)
                  · exact h6 (c1.trans c7.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 4) with c4 | c4 | c4
                      · exact h15 (c4.trans c17.symm)
                      · exact h13 (c4.trans c7.symm)
                      · rcases fin3 (col 6) with c6 | c6 | c6
                        · exact h19 (c6.trans c8.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · rcases fin3 (col 5) with c5 | c5 | c5
                                · rcases fin3 (col 21) with c21 | c21 | c21
                                  · exact h18 (c5.trans c21.symm)
                                  · rcases fin3 (col 18) with c18 | c18 | c18
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h41 (c18.trans c22.symm)
                                      · exact h23 (c7.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h44 (c20.trans c22.symm)
                                    · exact h40 (c18.trans c21.symm)
                                    · exact h33 (c12.trans c18.symm)
                                  · exact h42 (c19.trans c21.symm)
                                · exact h0 (c0.trans c5.symm)
                                · rcases fin3 (col 13) with c13 | c13 | c13
                                  · exact h26 (c8.trans c13.symm)
                                  · rcases fin3 (col 15) with c15 | c15 | c15
                                    · exact h35 (c15.trans c16.symm)
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · rcases fin3 (col 21) with c21 | c21 | c21
                                        · exact h40 (c18.trans c21.symm)
                                        · rcases fin3 (col 22) with c22 | c22 | c22
                                          · exact h41 (c18.trans c22.symm)
                                          · exact h23 (c7.trans c22.symm)
                                          · rcases fin3 (col 20) with c20 | c20 | c20
                                            · exact h38 (c16.trans c20.symm)
                                            · exact h43 (c20.trans c21.symm)
                                            · exact h44 (c20.trans c22.symm)
                                        · exact h18 (c5.trans c21.symm)
                                      · exact h36 (c15.trans c18.symm)
                                      · exact h33 (c12.trans c18.symm)
                                    · exact h17 (c5.trans c15.symm)
                                  · exact h16 (c5.trans c13.symm)
                              · exact h10 (c3.trans c9.symm)
                              · exact h5 (c1.trans c3.symm)
                            · exact h8 (c2.trans c6.symm)
                            · exact h4 (c1.trans c2.symm)
                          · exact h14 (c4.trans c9.symm)
                        · exact h12 (c4.trans c6.symm)
                    · exact h22 (c7.trans c17.symm)
                    · exact h7 (c1.trans c17.symm)
              · exact h24 (c7.trans c23.symm)
        · rcases fin3 (col 19) with c19 | c19 | c19
          · exact h37 (c16.trans c19.symm)
          · rcases fin3 (col 23) with c23 | c23 | c23
            · exact h39 (c16.trans c23.symm)
            · rcases fin3 (col 7) with c7 | c7 | c7
              · rcases fin3 (col 22) with c22 | c22 | c22
                · exact h23 (c7.trans c22.symm)
                · exact h30 (c10.trans c22.symm)
                · rcases fin3 (col 20) with c20 | c20 | c20
                  · exact h38 (c16.trans c20.symm)
                  · rcases fin3 (col 1) with c1 | c1 | c1
                    · exact h6 (c1.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · exact h7 (c1.trans c17.symm)
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · exact h13 (c4.trans c7.symm)
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · exact h19 (c6.trans c8.symm)
                          · exact h12 (c4.trans c6.symm)
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · exact h10 (c3.trans c9.symm)
                                · exact h5 (c1.trans c3.symm)
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact h9 (c2.trans c11.symm)
                                  · rcases fin3 (col 14) with c14 | c14 | c14
                                    · exact h27 (c9.trans c14.symm)
                                    · exact h31 (c11.trans c14.symm)
                                    · exact h20 (c6.trans c14.symm)
                                  · exact h11 (c3.trans c11.symm)
                              · exact h4 (c1.trans c2.symm)
                              · exact h8 (c2.trans c6.symm)
                            · exact h14 (c4.trans c9.symm)
                            · exact h28 (c9.trans c17.symm)
                        · exact h15 (c4.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · exact h13 (c4.trans c7.symm)
                        · exact h15 (c4.trans c17.symm)
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · exact h19 (c6.trans c8.symm)
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · exact h10 (c3.trans c9.symm)
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact h9 (c2.trans c11.symm)
                                  · exact h11 (c3.trans c11.symm)
                                  · rcases fin3 (col 14) with c14 | c14 | c14
                                    · exact h27 (c9.trans c14.symm)
                                    · exact h20 (c6.trans c14.symm)
                                    · exact h31 (c11.trans c14.symm)
                                · exact h5 (c1.trans c3.symm)
                              · exact h8 (c2.trans c6.symm)
                              · exact h4 (c1.trans c2.symm)
                            · exact h28 (c9.trans c17.symm)
                            · exact h14 (c4.trans c9.symm)
                          · exact h12 (c4.trans c6.symm)
                      · exact h7 (c1.trans c17.symm)
                  · exact h44 (c20.trans c22.symm)
              · exact h24 (c7.trans c23.symm)
              · rcases fin3 (col 22) with c22 | c22 | c22
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact h32 (c12.trans c16.symm)
                  · rcases fin3 (col 18) with c18 | c18 | c18
                    · exact h41 (c18.trans c22.symm)
                    · exact h33 (c12.trans c18.symm)
                    · rcases fin3 (col 21) with c21 | c21 | c21
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · exact h18 (c5.trans c21.symm)
                        · rcases fin3 (col 15) with c15 | c15 | c15
                          · exact h35 (c15.trans c16.symm)
                          · exact h17 (c5.trans c15.symm)
                          · exact h36 (c15.trans c18.symm)
                        · exact h0 (c0.trans c5.symm)
                      · exact h42 (c19.trans c21.symm)
                      · exact h40 (c18.trans c21.symm)
                  · exact h21 (c7.trans c12.symm)
                · exact h30 (c10.trans c22.symm)
                · exact h23 (c7.trans c22.symm)
            · exact h3 (c0.trans c23.symm)
          · exact h2 (c0.trans c19.symm)
      · exact h25 (c8.trans c10.symm)
      · rcases fin3 (col 13) with c13 | c13 | c13
        · exact h34 (c13.trans c16.symm)
        · rcases fin3 (col 0) with c0 | c0 | c0
          · rcases fin3 (col 5) with c5 | c5 | c5
            · exact h0 (c0.trans c5.symm)
            · exact h16 (c5.trans c13.symm)
            · rcases fin3 (col 15) with c15 | c15 | c15
              · exact h35 (c15.trans c16.symm)
              · rcases fin3 (col 6) with c6 | c6 | c6
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · exact h12 (c4.trans c6.symm)
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h6 (c1.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h23 (c7.trans c22.symm)
                            · exact h30 (c10.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact h40 (c18.trans c21.symm)
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h38 (c16.trans c20.symm)
                                  · exact h43 (c20.trans c21.symm)
                                  · exact h44 (c20.trans c22.symm)
                                · exact h18 (c5.trans c21.symm)
                              · exact h36 (c15.trans c18.symm)
                              · exact h41 (c18.trans c22.symm)
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h7 (c1.trans c17.symm)
                    · exact h13 (c4.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h7 (c1.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h41 (c18.trans c22.symm)
                              · exact h36 (c15.trans c18.symm)
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · exact h8 (c2.trans c6.symm)
                                · exact h4 (c1.trans c2.symm)
                                · rcases fin3 (col 3) with c3 | c3 | c3
                                  · rcases fin3 (col 11) with c11 | c11 | c11
                                    · exact h11 (c3.trans c11.symm)
                                    · rcases fin3 (col 14) with c14 | c14 | c14
                                      · exact h20 (c6.trans c14.symm)
                                      · exact h31 (c11.trans c14.symm)
                                      · exact h27 (c9.trans c14.symm)
                                    · exact h9 (c2.trans c11.symm)
                                  · exact h5 (c1.trans c3.symm)
                                  · exact h10 (c3.trans c9.symm)
                            · exact h30 (c10.trans c22.symm)
                            · exact h23 (c7.trans c22.symm)
                        · exact h6 (c1.trans c7.symm)
                      · exact h15 (c4.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h6 (c1.trans c7.symm)
                        · exact h7 (c1.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h23 (c7.trans c22.symm)
                            · exact h30 (c10.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact h40 (c18.trans c21.symm)
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h38 (c16.trans c20.symm)
                                  · exact h43 (c20.trans c21.symm)
                                  · exact h44 (c20.trans c22.symm)
                                · exact h18 (c5.trans c21.symm)
                              · exact h36 (c15.trans c18.symm)
                              · exact h41 (c18.trans c22.symm)
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h15 (c4.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h7 (c1.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · exact h8 (c2.trans c6.symm)
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · rcases fin3 (col 11) with c11 | c11 | c11
                                · exact h11 (c3.trans c11.symm)
                                · exact h9 (c2.trans c11.symm)
                                · rcases fin3 (col 14) with c14 | c14 | c14
                                  · exact h20 (c6.trans c14.symm)
                                  · exact h27 (c9.trans c14.symm)
                                  · exact h31 (c11.trans c14.symm)
                              · exact h10 (c3.trans c9.symm)
                              · exact h5 (c1.trans c3.symm)
                            · exact h4 (c1.trans c2.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h22 (c7.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                    · exact h13 (c4.trans c7.symm)
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · exact h13 (c4.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h15 (c4.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · exact h4 (c1.trans c2.symm)
                            · exact h8 (c2.trans c6.symm)
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · exact h5 (c1.trans c3.symm)
                              · exact h10 (c3.trans c9.symm)
                              · rcases fin3 (col 12) with c12 | c12 | c12
                                · exact h32 (c12.trans c16.symm)
                                · exact h21 (c7.trans c12.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h40 (c18.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h41 (c18.trans c22.symm)
                                      · exact h23 (c7.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h44 (c20.trans c22.symm)
                                    · exact h18 (c5.trans c21.symm)
                                  · exact h36 (c15.trans c18.symm)
                                  · exact h33 (c12.trans c18.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                        · exact h7 (c1.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h41 (c18.trans c22.symm)
                              · exact h36 (c15.trans c18.symm)
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · exact h4 (c1.trans c2.symm)
                                · exact h8 (c2.trans c6.symm)
                                · rcases fin3 (col 3) with c3 | c3 | c3
                                  · exact h5 (c1.trans c3.symm)
                                  · rcases fin3 (col 11) with c11 | c11 | c11
                                    · rcases fin3 (col 14) with c14 | c14 | c14
                                      · exact h31 (c11.trans c14.symm)
                                      · exact h20 (c6.trans c14.symm)
                                      · exact h27 (c9.trans c14.symm)
                                    · exact h11 (c3.trans c11.symm)
                                    · exact h9 (c2.trans c11.symm)
                                  · exact h10 (c3.trans c9.symm)
                            · exact h30 (c10.trans c22.symm)
                            · exact h23 (c7.trans c22.symm)
                        · exact h7 (c1.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                      · exact h22 (c7.trans c17.symm)
                  · exact h12 (c4.trans c6.symm)
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h6 (c1.trans c7.symm)
                        · exact h7 (c1.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h23 (c7.trans c22.symm)
                            · exact h30 (c10.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact h40 (c18.trans c21.symm)
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h38 (c16.trans c20.symm)
                                  · exact h43 (c20.trans c21.symm)
                                  · exact h44 (c20.trans c22.symm)
                                · exact h18 (c5.trans c21.symm)
                              · exact h36 (c15.trans c18.symm)
                              · exact h41 (c18.trans c22.symm)
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h15 (c4.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h7 (c1.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · rcases fin3 (col 12) with c12 | c12 | c12
                                · exact h32 (c12.trans c16.symm)
                                · exact h21 (c7.trans c12.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h40 (c18.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h41 (c18.trans c22.symm)
                                      · exact h23 (c7.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h44 (c20.trans c22.symm)
                                    · exact h18 (c5.trans c21.symm)
                                  · exact h36 (c15.trans c18.symm)
                                  · exact h33 (c12.trans c18.symm)
                              · exact h10 (c3.trans c9.symm)
                              · exact h5 (c1.trans c3.symm)
                            · exact h8 (c2.trans c6.symm)
                            · exact h4 (c1.trans c2.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h22 (c7.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                    · exact h13 (c4.trans c7.symm)
                · exact h19 (c6.trans c8.symm)
              · exact h17 (c5.trans c15.symm)
          · rcases fin3 (col 19) with c19 | c19 | c19
            · exact h37 (c16.trans c19.symm)
            · exact h2 (c0.trans c19.symm)
            · rcases fin3 (col 23) with c23 | c23 | c23
              · exact h39 (c16.trans c23.symm)
              · exact h3 (c0.trans c23.symm)
              · rcases fin3 (col 7) with c7 | c7 | c7
                · rcases fin3 (col 22) with c22 | c22 | c22
                  · exact h23 (c7.trans c22.symm)
                  · exact h30 (c10.trans c22.symm)
                  · rcases fin3 (col 20) with c20 | c20 | c20
                    · exact h38 (c16.trans c20.symm)
                    · rcases fin3 (col 21) with c21 | c21 | c21
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · exact h18 (c5.trans c21.symm)
                        · exact h0 (c0.trans c5.symm)
                        · rcases fin3 (col 18) with c18 | c18 | c18
                          · exact h40 (c18.trans c21.symm)
                          · rcases fin3 (col 15) with c15 | c15 | c15
                            · exact h35 (c15.trans c16.symm)
                            · exact h36 (c15.trans c18.symm)
                            · exact h17 (c5.trans c15.symm)
                          · exact h41 (c18.trans c22.symm)
                      · exact h43 (c20.trans c21.symm)
                      · exact h42 (c19.trans c21.symm)
                    · exact h44 (c20.trans c22.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact h32 (c12.trans c16.symm)
                  · exact h21 (c7.trans c12.symm)
                  · rcases fin3 (col 1) with c1 | c1 | c1
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h7 (c1.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · exact h12 (c4.trans c6.symm)
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · exact h14 (c4.trans c9.symm)
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · exact h4 (c1.trans c2.symm)
                              · exact h8 (c2.trans c6.symm)
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · exact h5 (c1.trans c3.symm)
                                · exact h10 (c3.trans c9.symm)
                                · rcases fin3 (col 5) with c5 | c5 | c5
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h18 (c5.trans c21.symm)
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · rcases fin3 (col 22) with c22 | c22 | c22
                                        · exact h41 (c18.trans c22.symm)
                                        · exact h23 (c7.trans c22.symm)
                                        · rcases fin3 (col 20) with c20 | c20 | c20
                                          · exact h38 (c16.trans c20.symm)
                                          · exact h43 (c20.trans c21.symm)
                                          · exact h44 (c20.trans c22.symm)
                                      · exact h40 (c18.trans c21.symm)
                                      · exact h33 (c12.trans c18.symm)
                                    · exact h42 (c19.trans c21.symm)
                                  · exact h0 (c0.trans c5.symm)
                                  · rcases fin3 (col 15) with c15 | c15 | c15
                                    · exact h35 (c15.trans c16.symm)
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · rcases fin3 (col 21) with c21 | c21 | c21
                                        · exact h40 (c18.trans c21.symm)
                                        · rcases fin3 (col 22) with c22 | c22 | c22
                                          · exact h41 (c18.trans c22.symm)
                                          · exact h23 (c7.trans c22.symm)
                                          · rcases fin3 (col 20) with c20 | c20 | c20
                                            · exact h38 (c16.trans c20.symm)
                                            · exact h43 (c20.trans c21.symm)
                                            · exact h44 (c20.trans c22.symm)
                                        · exact h18 (c5.trans c21.symm)
                                      · exact h36 (c15.trans c18.symm)
                                      · exact h33 (c12.trans c18.symm)
                                    · exact h17 (c5.trans c15.symm)
                            · exact h28 (c9.trans c17.symm)
                          · exact h19 (c6.trans c8.symm)
                        · exact h13 (c4.trans c7.symm)
                        · exact h15 (c4.trans c17.symm)
                    · exact h6 (c1.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · exact h15 (c4.trans c17.symm)
                        · exact h13 (c4.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 3) with c3 | c3 | c3
                            · rcases fin3 (col 5) with c5 | c5 | c5
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact h18 (c5.trans c21.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · rcases fin3 (col 22) with c22 | c22 | c22
                                    · exact h41 (c18.trans c22.symm)
                                    · exact h23 (c7.trans c22.symm)
                                    · rcases fin3 (col 20) with c20 | c20 | c20
                                      · exact h38 (c16.trans c20.symm)
                                      · exact h43 (c20.trans c21.symm)
                                      · exact h44 (c20.trans c22.symm)
                                  · exact h40 (c18.trans c21.symm)
                                  · exact h33 (c12.trans c18.symm)
                                · exact h42 (c19.trans c21.symm)
                              · exact h0 (c0.trans c5.symm)
                              · rcases fin3 (col 15) with c15 | c15 | c15
                                · exact h35 (c15.trans c16.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h40 (c18.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h41 (c18.trans c22.symm)
                                      · exact h23 (c7.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h44 (c20.trans c22.symm)
                                    · exact h18 (c5.trans c21.symm)
                                  · exact h36 (c15.trans c18.symm)
                                  · exact h33 (c12.trans c18.symm)
                                · exact h17 (c5.trans c15.symm)
                            · exact h10 (c3.trans c9.symm)
                            · exact h5 (c1.trans c3.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h22 (c7.trans c17.symm)
                      · exact h7 (c1.trans c17.symm)
                · exact h24 (c7.trans c23.symm)
          · exact h1 (c0.trans c8.symm)
        · exact h26 (c8.trans c13.symm)
    · rcases fin3 (col 8) with c8 | c8 | c8
      · rcases fin3 (col 0) with c0 | c0 | c0
        · exact h1 (c0.trans c8.symm)
        · rcases fin3 (col 19) with c19 | c19 | c19
          · exact h37 (c16.trans c19.symm)
          · exact h2 (c0.trans c19.symm)
          · rcases fin3 (col 23) with c23 | c23 | c23
            · exact h39 (c16.trans c23.symm)
            · exact h3 (c0.trans c23.symm)
            · rcases fin3 (col 7) with c7 | c7 | c7
              · rcases fin3 (col 22) with c22 | c22 | c22
                · exact h23 (c7.trans c22.symm)
                · rcases fin3 (col 20) with c20 | c20 | c20
                  · exact h38 (c16.trans c20.symm)
                  · exact h44 (c20.trans c22.symm)
                  · rcases fin3 (col 1) with c1 | c1 | c1
                    · exact h6 (c1.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · exact h7 (c1.trans c17.symm)
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · exact h13 (c4.trans c7.symm)
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · exact h19 (c6.trans c8.symm)
                          · exact h12 (c4.trans c6.symm)
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · exact h10 (c3.trans c9.symm)
                                · exact h5 (c1.trans c3.symm)
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact h9 (c2.trans c11.symm)
                                  · rcases fin3 (col 14) with c14 | c14 | c14
                                    · exact h27 (c9.trans c14.symm)
                                    · exact h31 (c11.trans c14.symm)
                                    · exact h20 (c6.trans c14.symm)
                                  · exact h11 (c3.trans c11.symm)
                              · exact h4 (c1.trans c2.symm)
                              · exact h8 (c2.trans c6.symm)
                            · exact h14 (c4.trans c9.symm)
                            · exact h28 (c9.trans c17.symm)
                        · exact h15 (c4.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · exact h13 (c4.trans c7.symm)
                        · exact h15 (c4.trans c17.symm)
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · exact h19 (c6.trans c8.symm)
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · exact h10 (c3.trans c9.symm)
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact h9 (c2.trans c11.symm)
                                  · exact h11 (c3.trans c11.symm)
                                  · rcases fin3 (col 14) with c14 | c14 | c14
                                    · exact h27 (c9.trans c14.symm)
                                    · exact h20 (c6.trans c14.symm)
                                    · exact h31 (c11.trans c14.symm)
                                · exact h5 (c1.trans c3.symm)
                              · exact h8 (c2.trans c6.symm)
                              · exact h4 (c1.trans c2.symm)
                            · exact h28 (c9.trans c17.symm)
                            · exact h14 (c4.trans c9.symm)
                          · exact h12 (c4.trans c6.symm)
                      · exact h7 (c1.trans c17.symm)
                · exact h30 (c10.trans c22.symm)
              · rcases fin3 (col 22) with c22 | c22 | c22
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact h32 (c12.trans c16.symm)
                  · exact h21 (c7.trans c12.symm)
                  · rcases fin3 (col 18) with c18 | c18 | c18
                    · exact h41 (c18.trans c22.symm)
                    · rcases fin3 (col 21) with c21 | c21 | c21
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · exact h18 (c5.trans c21.symm)
                        · exact h0 (c0.trans c5.symm)
                        · rcases fin3 (col 15) with c15 | c15 | c15
                          · exact h35 (c15.trans c16.symm)
                          · exact h36 (c15.trans c18.symm)
                          · exact h17 (c5.trans c15.symm)
                      · exact h40 (c18.trans c21.symm)
                      · exact h42 (c19.trans c21.symm)
                    · exact h33 (c12.trans c18.symm)
                · exact h23 (c7.trans c22.symm)
                · exact h30 (c10.trans c22.symm)
              · exact h24 (c7.trans c23.symm)
        · rcases fin3 (col 19) with c19 | c19 | c19
          · exact h37 (c16.trans c19.symm)
          · rcases fin3 (col 23) with c23 | c23 | c23
            · exact h39 (c16.trans c23.symm)
            · rcases fin3 (col 7) with c7 | c7 | c7
              · rcases fin3 (col 22) with c22 | c22 | c22
                · exact h23 (c7.trans c22.symm)
                · rcases fin3 (col 20) with c20 | c20 | c20
                  · exact h38 (c16.trans c20.symm)
                  · exact h44 (c20.trans c22.symm)
                  · rcases fin3 (col 21) with c21 | c21 | c21
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · exact h18 (c5.trans c21.symm)
                      · rcases fin3 (col 18) with c18 | c18 | c18
                        · exact h40 (c18.trans c21.symm)
                        · exact h41 (c18.trans c22.symm)
                        · rcases fin3 (col 15) with c15 | c15 | c15
                          · exact h35 (c15.trans c16.symm)
                          · exact h17 (c5.trans c15.symm)
                          · exact h36 (c15.trans c18.symm)
                      · exact h0 (c0.trans c5.symm)
                    · exact h42 (c19.trans c21.symm)
                    · exact h43 (c20.trans c21.symm)
                · exact h30 (c10.trans c22.symm)
              · exact h24 (c7.trans c23.symm)
              · rcases fin3 (col 12) with c12 | c12 | c12
                · exact h32 (c12.trans c16.symm)
                · rcases fin3 (col 1) with c1 | c1 | c1
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact h7 (c1.trans c17.symm)
                    · rcases fin3 (col 4) with c4 | c4 | c4
                      · rcases fin3 (col 9) with c9 | c9 | c9
                        · exact h14 (c4.trans c9.symm)
                        · exact h28 (c9.trans c17.symm)
                        · rcases fin3 (col 3) with c3 | c3 | c3
                          · exact h5 (c1.trans c3.symm)
                          · rcases fin3 (col 5) with c5 | c5 | c5
                            · rcases fin3 (col 21) with c21 | c21 | c21
                              · exact h18 (c5.trans c21.symm)
                              · exact h42 (c19.trans c21.symm)
                              · rcases fin3 (col 18) with c18 | c18 | c18
                                · rcases fin3 (col 22) with c22 | c22 | c22
                                  · exact h41 (c18.trans c22.symm)
                                  · rcases fin3 (col 20) with c20 | c20 | c20
                                    · exact h38 (c16.trans c20.symm)
                                    · exact h44 (c20.trans c22.symm)
                                    · exact h43 (c20.trans c21.symm)
                                  · exact h23 (c7.trans c22.symm)
                                · exact h33 (c12.trans c18.symm)
                                · exact h40 (c18.trans c21.symm)
                            · rcases fin3 (col 13) with c13 | c13 | c13
                              · exact h26 (c8.trans c13.symm)
                              · exact h16 (c5.trans c13.symm)
                              · rcases fin3 (col 15) with c15 | c15 | c15
                                · exact h35 (c15.trans c16.symm)
                                · exact h17 (c5.trans c15.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h40 (c18.trans c21.symm)
                                    · exact h18 (c5.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h41 (c18.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h43 (c20.trans c21.symm)
                                      · exact h23 (c7.trans c22.symm)
                                  · exact h33 (c12.trans c18.symm)
                                  · exact h36 (c15.trans c18.symm)
                            · exact h0 (c0.trans c5.symm)
                          · exact h10 (c3.trans c9.symm)
                      · exact h15 (c4.trans c17.symm)
                      · exact h13 (c4.trans c7.symm)
                    · exact h22 (c7.trans c17.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 4) with c4 | c4 | c4
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 6) with c6 | c6 | c6
                        · exact h19 (c6.trans c8.symm)
                        · exact h12 (c4.trans c6.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · rcases fin3 (col 5) with c5 | c5 | c5
                                · rcases fin3 (col 21) with c21 | c21 | c21
                                  · exact h18 (c5.trans c21.symm)
                                  · exact h42 (c19.trans c21.symm)
                                  · rcases fin3 (col 18) with c18 | c18 | c18
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h41 (c18.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h43 (c20.trans c21.symm)
                                      · exact h23 (c7.trans c22.symm)
                                    · exact h33 (c12.trans c18.symm)
                                    · exact h40 (c18.trans c21.symm)
                                · rcases fin3 (col 13) with c13 | c13 | c13
                                  · exact h26 (c8.trans c13.symm)
                                  · exact h16 (c5.trans c13.symm)
                                  · rcases fin3 (col 15) with c15 | c15 | c15
                                    · exact h35 (c15.trans c16.symm)
                                    · exact h17 (c5.trans c15.symm)
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · rcases fin3 (col 21) with c21 | c21 | c21
                                        · exact h40 (c18.trans c21.symm)
                                        · exact h18 (c5.trans c21.symm)
                                        · rcases fin3 (col 22) with c22 | c22 | c22
                                          · exact h41 (c18.trans c22.symm)
                                          · rcases fin3 (col 20) with c20 | c20 | c20
                                            · exact h38 (c16.trans c20.symm)
                                            · exact h44 (c20.trans c22.symm)
                                            · exact h43 (c20.trans c21.symm)
                                          · exact h23 (c7.trans c22.symm)
                                      · exact h33 (c12.trans c18.symm)
                                      · exact h36 (c15.trans c18.symm)
                                · exact h0 (c0.trans c5.symm)
                              · exact h5 (c1.trans c3.symm)
                              · exact h10 (c3.trans c9.symm)
                            · exact h4 (c1.trans c2.symm)
                            · exact h8 (c2.trans c6.symm)
                      · exact h13 (c4.trans c7.symm)
                    · exact h7 (c1.trans c17.symm)
                    · exact h22 (c7.trans c17.symm)
                  · exact h6 (c1.trans c7.symm)
                · exact h21 (c7.trans c12.symm)
            · exact h3 (c0.trans c23.symm)
          · exact h2 (c0.trans c19.symm)
      · rcases fin3 (col 13) with c13 | c13 | c13
        · exact h34 (c13.trans c16.symm)
        · exact h26 (c8.trans c13.symm)
        · rcases fin3 (col 0) with c0 | c0 | c0
          · rcases fin3 (col 5) with c5 | c5 | c5
            · exact h0 (c0.trans c5.symm)
            · rcases fin3 (col 15) with c15 | c15 | c15
              · exact h35 (c15.trans c16.symm)
              · exact h17 (c5.trans c15.symm)
              · rcases fin3 (col 6) with c6 | c6 | c6
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · exact h12 (c4.trans c6.symm)
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h6 (c1.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h23 (c7.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact h40 (c18.trans c21.symm)
                                · exact h18 (c5.trans c21.symm)
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h38 (c16.trans c20.symm)
                                  · exact h44 (c20.trans c22.symm)
                                  · exact h43 (c20.trans c21.symm)
                              · exact h41 (c18.trans c22.symm)
                              · exact h36 (c15.trans c18.symm)
                            · exact h30 (c10.trans c22.symm)
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h7 (c1.trans c17.symm)
                    · exact h13 (c4.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h7 (c1.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · exact h8 (c2.trans c6.symm)
                            · exact h4 (c1.trans c2.symm)
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · rcases fin3 (col 11) with c11 | c11 | c11
                                · exact h11 (c3.trans c11.symm)
                                · rcases fin3 (col 14) with c14 | c14 | c14
                                  · exact h20 (c6.trans c14.symm)
                                  · exact h31 (c11.trans c14.symm)
                                  · exact h27 (c9.trans c14.symm)
                                · exact h9 (c2.trans c11.symm)
                              · exact h5 (c1.trans c3.symm)
                              · exact h10 (c3.trans c9.symm)
                        · exact h6 (c1.trans c7.symm)
                      · exact h15 (c4.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h6 (c1.trans c7.symm)
                        · exact h7 (c1.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h23 (c7.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact h40 (c18.trans c21.symm)
                                · exact h18 (c5.trans c21.symm)
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h38 (c16.trans c20.symm)
                                  · exact h44 (c20.trans c22.symm)
                                  · exact h43 (c20.trans c21.symm)
                              · exact h41 (c18.trans c22.symm)
                              · exact h36 (c15.trans c18.symm)
                            · exact h30 (c10.trans c22.symm)
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h15 (c4.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h7 (c1.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h41 (c18.trans c22.symm)
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · exact h8 (c2.trans c6.symm)
                                · rcases fin3 (col 3) with c3 | c3 | c3
                                  · rcases fin3 (col 11) with c11 | c11 | c11
                                    · exact h11 (c3.trans c11.symm)
                                    · exact h9 (c2.trans c11.symm)
                                    · rcases fin3 (col 14) with c14 | c14 | c14
                                      · exact h20 (c6.trans c14.symm)
                                      · exact h27 (c9.trans c14.symm)
                                      · exact h31 (c11.trans c14.symm)
                                  · exact h10 (c3.trans c9.symm)
                                  · exact h5 (c1.trans c3.symm)
                                · exact h4 (c1.trans c2.symm)
                              · exact h36 (c15.trans c18.symm)
                            · exact h23 (c7.trans c22.symm)
                            · exact h30 (c10.trans c22.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h22 (c7.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                    · exact h13 (c4.trans c7.symm)
                · exact h19 (c6.trans c8.symm)
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · exact h13 (c4.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h15 (c4.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h41 (c18.trans c22.symm)
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · exact h4 (c1.trans c2.symm)
                                · rcases fin3 (col 3) with c3 | c3 | c3
                                  · exact h5 (c1.trans c3.symm)
                                  · exact h10 (c3.trans c9.symm)
                                  · rcases fin3 (col 11) with c11 | c11 | c11
                                    · rcases fin3 (col 14) with c14 | c14 | c14
                                      · exact h31 (c11.trans c14.symm)
                                      · exact h27 (c9.trans c14.symm)
                                      · exact h20 (c6.trans c14.symm)
                                    · exact h9 (c2.trans c11.symm)
                                    · exact h11 (c3.trans c11.symm)
                                · exact h8 (c2.trans c6.symm)
                              · exact h36 (c15.trans c18.symm)
                            · exact h23 (c7.trans c22.symm)
                            · exact h30 (c10.trans c22.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                        · exact h7 (c1.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · exact h4 (c1.trans c2.symm)
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · exact h5 (c1.trans c3.symm)
                              · rcases fin3 (col 12) with c12 | c12 | c12
                                · exact h32 (c12.trans c16.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h40 (c18.trans c21.symm)
                                    · exact h18 (c5.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h41 (c18.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h43 (c20.trans c21.symm)
                                      · exact h23 (c7.trans c22.symm)
                                  · exact h33 (c12.trans c18.symm)
                                  · exact h36 (c15.trans c18.symm)
                                · exact h21 (c7.trans c12.symm)
                              · exact h10 (c3.trans c9.symm)
                            · exact h8 (c2.trans c6.symm)
                        · exact h7 (c1.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                      · exact h22 (c7.trans c17.symm)
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h6 (c1.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h23 (c7.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact h40 (c18.trans c21.symm)
                                · exact h18 (c5.trans c21.symm)
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h38 (c16.trans c20.symm)
                                  · exact h44 (c20.trans c22.symm)
                                  · exact h43 (c20.trans c21.symm)
                              · exact h41 (c18.trans c22.symm)
                              · exact h36 (c15.trans c18.symm)
                            · exact h30 (c10.trans c22.symm)
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h7 (c1.trans c17.symm)
                    · exact h13 (c4.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h7 (c1.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · rcases fin3 (col 12) with c12 | c12 | c12
                                · exact h32 (c12.trans c16.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h40 (c18.trans c21.symm)
                                    · exact h18 (c5.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h41 (c18.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h43 (c20.trans c21.symm)
                                      · exact h23 (c7.trans c22.symm)
                                  · exact h33 (c12.trans c18.symm)
                                  · exact h36 (c15.trans c18.symm)
                                · exact h21 (c7.trans c12.symm)
                              · exact h5 (c1.trans c3.symm)
                              · exact h10 (c3.trans c9.symm)
                            · exact h4 (c1.trans c2.symm)
                            · exact h8 (c2.trans c6.symm)
                        · exact h6 (c1.trans c7.symm)
                      · exact h15 (c4.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                  · exact h12 (c4.trans c6.symm)
            · exact h16 (c5.trans c13.symm)
          · exact h1 (c0.trans c8.symm)
          · rcases fin3 (col 19) with c19 | c19 | c19
            · exact h37 (c16.trans c19.symm)
            · rcases fin3 (col 23) with c23 | c23 | c23
              · exact h39 (c16.trans c23.symm)
              · rcases fin3 (col 7) with c7 | c7 | c7
                · rcases fin3 (col 22) with c22 | c22 | c22
                  · exact h23 (c7.trans c22.symm)
                  · rcases fin3 (col 20) with c20 | c20 | c20
                    · exact h38 (c16.trans c20.symm)
                    · exact h44 (c20.trans c22.symm)
                    · rcases fin3 (col 21) with c21 | c21 | c21
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · exact h18 (c5.trans c21.symm)
                        · rcases fin3 (col 18) with c18 | c18 | c18
                          · exact h40 (c18.trans c21.symm)
                          · exact h41 (c18.trans c22.symm)
                          · rcases fin3 (col 15) with c15 | c15 | c15
                            · exact h35 (c15.trans c16.symm)
                            · exact h17 (c5.trans c15.symm)
                            · exact h36 (c15.trans c18.symm)
                        · exact h0 (c0.trans c5.symm)
                      · exact h42 (c19.trans c21.symm)
                      · exact h43 (c20.trans c21.symm)
                  · exact h30 (c10.trans c22.symm)
                · exact h24 (c7.trans c23.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact h32 (c12.trans c16.symm)
                  · rcases fin3 (col 1) with c1 | c1 | c1
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h7 (c1.trans c17.symm)
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · exact h12 (c4.trans c6.symm)
                          · exact h19 (c6.trans c8.symm)
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · exact h14 (c4.trans c9.symm)
                            · exact h28 (c9.trans c17.symm)
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · exact h4 (c1.trans c2.symm)
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · exact h5 (c1.trans c3.symm)
                                · rcases fin3 (col 5) with c5 | c5 | c5
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h18 (c5.trans c21.symm)
                                    · exact h42 (c19.trans c21.symm)
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · rcases fin3 (col 22) with c22 | c22 | c22
                                        · exact h41 (c18.trans c22.symm)
                                        · rcases fin3 (col 20) with c20 | c20 | c20
                                          · exact h38 (c16.trans c20.symm)
                                          · exact h44 (c20.trans c22.symm)
                                          · exact h43 (c20.trans c21.symm)
                                        · exact h23 (c7.trans c22.symm)
                                      · exact h33 (c12.trans c18.symm)
                                      · exact h40 (c18.trans c21.symm)
                                  · rcases fin3 (col 15) with c15 | c15 | c15
                                    · exact h35 (c15.trans c16.symm)
                                    · exact h17 (c5.trans c15.symm)
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · rcases fin3 (col 21) with c21 | c21 | c21
                                        · exact h40 (c18.trans c21.symm)
                                        · exact h18 (c5.trans c21.symm)
                                        · rcases fin3 (col 22) with c22 | c22 | c22
                                          · exact h41 (c18.trans c22.symm)
                                          · rcases fin3 (col 20) with c20 | c20 | c20
                                            · exact h38 (c16.trans c20.symm)
                                            · exact h44 (c20.trans c22.symm)
                                            · exact h43 (c20.trans c21.symm)
                                          · exact h23 (c7.trans c22.symm)
                                      · exact h33 (c12.trans c18.symm)
                                      · exact h36 (c15.trans c18.symm)
                                  · exact h0 (c0.trans c5.symm)
                                · exact h10 (c3.trans c9.symm)
                              · exact h8 (c2.trans c6.symm)
                        · exact h15 (c4.trans c17.symm)
                        · exact h13 (c4.trans c7.symm)
                      · exact h22 (c7.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · exact h15 (c4.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 3) with c3 | c3 | c3
                            · rcases fin3 (col 5) with c5 | c5 | c5
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact h18 (c5.trans c21.symm)
                                · exact h42 (c19.trans c21.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · rcases fin3 (col 22) with c22 | c22 | c22
                                    · exact h41 (c18.trans c22.symm)
                                    · rcases fin3 (col 20) with c20 | c20 | c20
                                      · exact h38 (c16.trans c20.symm)
                                      · exact h44 (c20.trans c22.symm)
                                      · exact h43 (c20.trans c21.symm)
                                    · exact h23 (c7.trans c22.symm)
                                  · exact h33 (c12.trans c18.symm)
                                  · exact h40 (c18.trans c21.symm)
                              · rcases fin3 (col 15) with c15 | c15 | c15
                                · exact h35 (c15.trans c16.symm)
                                · exact h17 (c5.trans c15.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h40 (c18.trans c21.symm)
                                    · exact h18 (c5.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h41 (c18.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h43 (c20.trans c21.symm)
                                      · exact h23 (c7.trans c22.symm)
                                  · exact h33 (c12.trans c18.symm)
                                  · exact h36 (c15.trans c18.symm)
                              · exact h0 (c0.trans c5.symm)
                            · exact h5 (c1.trans c3.symm)
                            · exact h10 (c3.trans c9.symm)
                        · exact h13 (c4.trans c7.symm)
                      · exact h7 (c1.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                    · exact h6 (c1.trans c7.symm)
                  · exact h21 (c7.trans c12.symm)
              · exact h3 (c0.trans c23.symm)
            · exact h2 (c0.trans c19.symm)
      · exact h25 (c8.trans c10.symm)
  · rcases fin3 (col 10) with c10 | c10 | c10
    · rcases fin3 (col 8) with c8 | c8 | c8
      · exact h25 (c8.trans c10.symm)
      · rcases fin3 (col 0) with c0 | c0 | c0
        · rcases fin3 (col 19) with c19 | c19 | c19
          · exact h2 (c0.trans c19.symm)
          · exact h37 (c16.trans c19.symm)
          · rcases fin3 (col 23) with c23 | c23 | c23
            · exact h3 (c0.trans c23.symm)
            · exact h39 (c16.trans c23.symm)
            · rcases fin3 (col 7) with c7 | c7 | c7
              · rcases fin3 (col 12) with c12 | c12 | c12
                · exact h21 (c7.trans c12.symm)
                · exact h32 (c12.trans c16.symm)
                · rcases fin3 (col 1) with c1 | c1 | c1
                  · exact h6 (c1.trans c7.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact h22 (c7.trans c17.symm)
                    · exact h7 (c1.trans c17.symm)
                    · rcases fin3 (col 4) with c4 | c4 | c4
                      · exact h13 (c4.trans c7.symm)
                      · rcases fin3 (col 9) with c9 | c9 | c9
                        · rcases fin3 (col 3) with c3 | c3 | c3
                          · exact h10 (c3.trans c9.symm)
                          · exact h5 (c1.trans c3.symm)
                          · rcases fin3 (col 5) with c5 | c5 | c5
                            · exact h0 (c0.trans c5.symm)
                            · rcases fin3 (col 21) with c21 | c21 | c21
                              · rcases fin3 (col 18) with c18 | c18 | c18
                                · exact h40 (c18.trans c21.symm)
                                · rcases fin3 (col 22) with c22 | c22 | c22
                                  · exact h23 (c7.trans c22.symm)
                                  · exact h41 (c18.trans c22.symm)
                                  · rcases fin3 (col 20) with c20 | c20 | c20
                                    · exact h43 (c20.trans c21.symm)
                                    · exact h38 (c16.trans c20.symm)
                                    · exact h44 (c20.trans c22.symm)
                                · exact h33 (c12.trans c18.symm)
                              · exact h18 (c5.trans c21.symm)
                              · exact h42 (c19.trans c21.symm)
                            · rcases fin3 (col 13) with c13 | c13 | c13
                              · rcases fin3 (col 15) with c15 | c15 | c15
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h36 (c15.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h23 (c7.trans c22.symm)
                                      · exact h41 (c18.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h44 (c20.trans c22.symm)
                                    · exact h40 (c18.trans c21.symm)
                                    · exact h18 (c5.trans c21.symm)
                                  · exact h33 (c12.trans c18.symm)
                                · exact h35 (c15.trans c16.symm)
                                · exact h17 (c5.trans c15.symm)
                              · exact h26 (c8.trans c13.symm)
                              · exact h16 (c5.trans c13.symm)
                        · exact h14 (c4.trans c9.symm)
                        · exact h28 (c9.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact h22 (c7.trans c17.symm)
                    · rcases fin3 (col 4) with c4 | c4 | c4
                      · exact h13 (c4.trans c7.symm)
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 6) with c6 | c6 | c6
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · exact h8 (c2.trans c6.symm)
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · exact h10 (c3.trans c9.symm)
                              · rcases fin3 (col 5) with c5 | c5 | c5
                                · exact h0 (c0.trans c5.symm)
                                · rcases fin3 (col 21) with c21 | c21 | c21
                                  · rcases fin3 (col 18) with c18 | c18 | c18
                                    · exact h40 (c18.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h23 (c7.trans c22.symm)
                                      · exact h41 (c18.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h44 (c20.trans c22.symm)
                                    · exact h33 (c12.trans c18.symm)
                                  · exact h18 (c5.trans c21.symm)
                                  · exact h42 (c19.trans c21.symm)
                                · rcases fin3 (col 13) with c13 | c13 | c13
                                  · rcases fin3 (col 15) with c15 | c15 | c15
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · exact h36 (c15.trans c18.symm)
                                      · rcases fin3 (col 21) with c21 | c21 | c21
                                        · rcases fin3 (col 22) with c22 | c22 | c22
                                          · exact h23 (c7.trans c22.symm)
                                          · exact h41 (c18.trans c22.symm)
                                          · rcases fin3 (col 20) with c20 | c20 | c20
                                            · exact h43 (c20.trans c21.symm)
                                            · exact h38 (c16.trans c20.symm)
                                            · exact h44 (c20.trans c22.symm)
                                        · exact h40 (c18.trans c21.symm)
                                        · exact h18 (c5.trans c21.symm)
                                      · exact h33 (c12.trans c18.symm)
                                    · exact h35 (c15.trans c16.symm)
                                    · exact h17 (c5.trans c15.symm)
                                  · exact h26 (c8.trans c13.symm)
                                  · exact h16 (c5.trans c13.symm)
                              · exact h5 (c1.trans c3.symm)
                            · exact h4 (c1.trans c2.symm)
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                        · exact h19 (c6.trans c8.symm)
                        · exact h12 (c4.trans c6.symm)
                    · exact h7 (c1.trans c17.symm)
              · rcases fin3 (col 22) with c22 | c22 | c22
                · exact h30 (c10.trans c22.symm)
                · exact h23 (c7.trans c22.symm)
                · rcases fin3 (col 20) with c20 | c20 | c20
                  · rcases fin3 (col 21) with c21 | c21 | c21
                    · exact h43 (c20.trans c21.symm)
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · exact h0 (c0.trans c5.symm)
                      · exact h18 (c5.trans c21.symm)
                      · rcases fin3 (col 18) with c18 | c18 | c18
                        · rcases fin3 (col 15) with c15 | c15 | c15
                          · exact h36 (c15.trans c18.symm)
                          · exact h35 (c15.trans c16.symm)
                          · exact h17 (c5.trans c15.symm)
                        · exact h40 (c18.trans c21.symm)
                        · exact h41 (c18.trans c22.symm)
                    · exact h42 (c19.trans c21.symm)
                  · exact h38 (c16.trans c20.symm)
                  · exact h44 (c20.trans c22.symm)
              · exact h24 (c7.trans c23.symm)
        · exact h1 (c0.trans c8.symm)
        · rcases fin3 (col 19) with c19 | c19 | c19
          · rcases fin3 (col 23) with c23 | c23 | c23
            · rcases fin3 (col 7) with c7 | c7 | c7
              · exact h24 (c7.trans c23.symm)
              · rcases fin3 (col 22) with c22 | c22 | c22
                · exact h30 (c10.trans c22.symm)
                · exact h23 (c7.trans c22.symm)
                · rcases fin3 (col 20) with c20 | c20 | c20
                  · rcases fin3 (col 1) with c1 | c1 | c1
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h7 (c1.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · exact h12 (c4.trans c6.symm)
                          · exact h19 (c6.trans c8.symm)
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · exact h14 (c4.trans c9.symm)
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · exact h4 (c1.trans c2.symm)
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · exact h5 (c1.trans c3.symm)
                                · exact h10 (c3.trans c9.symm)
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · rcases fin3 (col 14) with c14 | c14 | c14
                                    · exact h31 (c11.trans c14.symm)
                                    · exact h27 (c9.trans c14.symm)
                                    · exact h20 (c6.trans c14.symm)
                                  · exact h9 (c2.trans c11.symm)
                                  · exact h11 (c3.trans c11.symm)
                              · exact h8 (c2.trans c6.symm)
                            · exact h28 (c9.trans c17.symm)
                        · exact h13 (c4.trans c7.symm)
                        · exact h15 (c4.trans c17.symm)
                    · exact h6 (c1.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · exact h15 (c4.trans c17.symm)
                        · exact h13 (c4.trans c7.symm)
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · exact h28 (c9.trans c17.symm)
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · exact h8 (c2.trans c6.symm)
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact h11 (c3.trans c11.symm)
                                  · exact h9 (c2.trans c11.symm)
                                  · rcases fin3 (col 14) with c14 | c14 | c14
                                    · exact h20 (c6.trans c14.symm)
                                    · exact h27 (c9.trans c14.symm)
                                    · exact h31 (c11.trans c14.symm)
                                · exact h10 (c3.trans c9.symm)
                                · exact h5 (c1.trans c3.symm)
                              · exact h4 (c1.trans c2.symm)
                            · exact h14 (c4.trans c9.symm)
                          · exact h19 (c6.trans c8.symm)
                          · exact h12 (c4.trans c6.symm)
                      · exact h22 (c7.trans c17.symm)
                      · exact h7 (c1.trans c17.symm)
                  · exact h38 (c16.trans c20.symm)
                  · exact h44 (c20.trans c22.symm)
              · rcases fin3 (col 22) with c22 | c22 | c22
                · exact h30 (c10.trans c22.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · rcases fin3 (col 18) with c18 | c18 | c18
                    · exact h33 (c12.trans c18.symm)
                    · exact h41 (c18.trans c22.symm)
                    · rcases fin3 (col 21) with c21 | c21 | c21
                      · exact h42 (c19.trans c21.symm)
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · rcases fin3 (col 15) with c15 | c15 | c15
                          · exact h17 (c5.trans c15.symm)
                          · exact h35 (c15.trans c16.symm)
                          · exact h36 (c15.trans c18.symm)
                        · exact h18 (c5.trans c21.symm)
                        · exact h0 (c0.trans c5.symm)
                      · exact h40 (c18.trans c21.symm)
                  · exact h32 (c12.trans c16.symm)
                  · exact h21 (c7.trans c12.symm)
                · exact h23 (c7.trans c22.symm)
            · exact h39 (c16.trans c23.symm)
            · exact h3 (c0.trans c23.symm)
          · exact h37 (c16.trans c19.symm)
          · exact h2 (c0.trans c19.symm)
      · rcases fin3 (col 13) with c13 | c13 | c13
        · rcases fin3 (col 0) with c0 | c0 | c0
          · rcases fin3 (col 19) with c19 | c19 | c19
            · exact h2 (c0.trans c19.symm)
            · exact h37 (c16.trans c19.symm)
            · rcases fin3 (col 23) with c23 | c23 | c23
              · exact h3 (c0.trans c23.symm)
              · exact h39 (c16.trans c23.symm)
              · rcases fin3 (col 7) with c7 | c7 | c7
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact h21 (c7.trans c12.symm)
                  · exact h32 (c12.trans c16.symm)
                  · rcases fin3 (col 1) with c1 | c1 | c1
                    · exact h6 (c1.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · exact h7 (c1.trans c17.symm)
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · exact h13 (c4.trans c7.symm)
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · exact h8 (c2.trans c6.symm)
                              · exact h4 (c1.trans c2.symm)
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · exact h10 (c3.trans c9.symm)
                                · exact h5 (c1.trans c3.symm)
                                · rcases fin3 (col 5) with c5 | c5 | c5
                                  · exact h0 (c0.trans c5.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · exact h40 (c18.trans c21.symm)
                                      · rcases fin3 (col 22) with c22 | c22 | c22
                                        · exact h23 (c7.trans c22.symm)
                                        · exact h41 (c18.trans c22.symm)
                                        · rcases fin3 (col 20) with c20 | c20 | c20
                                          · exact h43 (c20.trans c21.symm)
                                          · exact h38 (c16.trans c20.symm)
                                          · exact h44 (c20.trans c22.symm)
                                      · exact h33 (c12.trans c18.symm)
                                    · exact h18 (c5.trans c21.symm)
                                    · exact h42 (c19.trans c21.symm)
                                  · rcases fin3 (col 15) with c15 | c15 | c15
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · exact h36 (c15.trans c18.symm)
                                      · rcases fin3 (col 21) with c21 | c21 | c21
                                        · rcases fin3 (col 22) with c22 | c22 | c22
                                          · exact h23 (c7.trans c22.symm)
                                          · exact h41 (c18.trans c22.symm)
                                          · rcases fin3 (col 20) with c20 | c20 | c20
                                            · exact h43 (c20.trans c21.symm)
                                            · exact h38 (c16.trans c20.symm)
                                            · exact h44 (c20.trans c22.symm)
                                        · exact h40 (c18.trans c21.symm)
                                        · exact h18 (c5.trans c21.symm)
                                      · exact h33 (c12.trans c18.symm)
                                    · exact h35 (c15.trans c16.symm)
                                    · exact h17 (c5.trans c15.symm)
                            · exact h14 (c4.trans c9.symm)
                            · exact h28 (c9.trans c17.symm)
                          · exact h12 (c4.trans c6.symm)
                          · exact h19 (c6.trans c8.symm)
                        · exact h15 (c4.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · exact h13 (c4.trans c7.symm)
                        · exact h15 (c4.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 3) with c3 | c3 | c3
                            · exact h10 (c3.trans c9.symm)
                            · rcases fin3 (col 5) with c5 | c5 | c5
                              · exact h0 (c0.trans c5.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h40 (c18.trans c21.symm)
                                  · rcases fin3 (col 22) with c22 | c22 | c22
                                    · exact h23 (c7.trans c22.symm)
                                    · exact h41 (c18.trans c22.symm)
                                    · rcases fin3 (col 20) with c20 | c20 | c20
                                      · exact h43 (c20.trans c21.symm)
                                      · exact h38 (c16.trans c20.symm)
                                      · exact h44 (c20.trans c22.symm)
                                  · exact h33 (c12.trans c18.symm)
                                · exact h18 (c5.trans c21.symm)
                                · exact h42 (c19.trans c21.symm)
                              · rcases fin3 (col 15) with c15 | c15 | c15
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h36 (c15.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h23 (c7.trans c22.symm)
                                      · exact h41 (c18.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h44 (c20.trans c22.symm)
                                    · exact h40 (c18.trans c21.symm)
                                    · exact h18 (c5.trans c21.symm)
                                  · exact h33 (c12.trans c18.symm)
                                · exact h35 (c15.trans c16.symm)
                                · exact h17 (c5.trans c15.symm)
                            · exact h5 (c1.trans c3.symm)
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h7 (c1.trans c17.symm)
                · rcases fin3 (col 22) with c22 | c22 | c22
                  · exact h30 (c10.trans c22.symm)
                  · exact h23 (c7.trans c22.symm)
                  · rcases fin3 (col 20) with c20 | c20 | c20
                    · rcases fin3 (col 21) with c21 | c21 | c21
                      · exact h43 (c20.trans c21.symm)
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · exact h0 (c0.trans c5.symm)
                        · exact h18 (c5.trans c21.symm)
                        · rcases fin3 (col 18) with c18 | c18 | c18
                          · rcases fin3 (col 15) with c15 | c15 | c15
                            · exact h36 (c15.trans c18.symm)
                            · exact h35 (c15.trans c16.symm)
                            · exact h17 (c5.trans c15.symm)
                          · exact h40 (c18.trans c21.symm)
                          · exact h41 (c18.trans c22.symm)
                      · exact h42 (c19.trans c21.symm)
                    · exact h38 (c16.trans c20.symm)
                    · exact h44 (c20.trans c22.symm)
                · exact h24 (c7.trans c23.symm)
          · rcases fin3 (col 5) with c5 | c5 | c5
            · exact h16 (c5.trans c13.symm)
            · exact h0 (c0.trans c5.symm)
            · rcases fin3 (col 15) with c15 | c15 | c15
              · rcases fin3 (col 6) with c6 | c6 | c6
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · exact h12 (c4.trans c6.symm)
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h6 (c1.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · exact h8 (c2.trans c6.symm)
                            · exact h4 (c1.trans c2.symm)
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · exact h10 (c3.trans c9.symm)
                              · exact h5 (c1.trans c3.symm)
                              · rcases fin3 (col 12) with c12 | c12 | c12
                                · exact h21 (c7.trans c12.symm)
                                · exact h32 (c12.trans c16.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h36 (c15.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h23 (c7.trans c22.symm)
                                      · exact h41 (c18.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h44 (c20.trans c22.symm)
                                    · exact h40 (c18.trans c21.symm)
                                    · exact h18 (c5.trans c21.symm)
                                  · exact h33 (c12.trans c18.symm)
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h7 (c1.trans c17.symm)
                    · exact h13 (c4.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h7 (c1.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h30 (c10.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h36 (c15.trans c18.symm)
                              · exact h41 (c18.trans c22.symm)
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · exact h8 (c2.trans c6.symm)
                                · exact h4 (c1.trans c2.symm)
                                · rcases fin3 (col 3) with c3 | c3 | c3
                                  · rcases fin3 (col 11) with c11 | c11 | c11
                                    · exact h11 (c3.trans c11.symm)
                                    · rcases fin3 (col 14) with c14 | c14 | c14
                                      · exact h20 (c6.trans c14.symm)
                                      · exact h31 (c11.trans c14.symm)
                                      · exact h27 (c9.trans c14.symm)
                                    · exact h9 (c2.trans c11.symm)
                                  · exact h5 (c1.trans c3.symm)
                                  · exact h10 (c3.trans c9.symm)
                            · exact h23 (c7.trans c22.symm)
                        · exact h6 (c1.trans c7.symm)
                      · exact h15 (c4.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h6 (c1.trans c7.symm)
                        · exact h7 (c1.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · exact h8 (c2.trans c6.symm)
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · exact h10 (c3.trans c9.symm)
                              · rcases fin3 (col 12) with c12 | c12 | c12
                                · exact h21 (c7.trans c12.symm)
                                · exact h32 (c12.trans c16.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h36 (c15.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h23 (c7.trans c22.symm)
                                      · exact h41 (c18.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h44 (c20.trans c22.symm)
                                    · exact h40 (c18.trans c21.symm)
                                    · exact h18 (c5.trans c21.symm)
                                  · exact h33 (c12.trans c18.symm)
                              · exact h5 (c1.trans c3.symm)
                            · exact h4 (c1.trans c2.symm)
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h15 (c4.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h7 (c1.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h30 (c10.trans c22.symm)
                            · exact h23 (c7.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h36 (c15.trans c18.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h43 (c20.trans c21.symm)
                                  · exact h38 (c16.trans c20.symm)
                                  · exact h44 (c20.trans c22.symm)
                                · exact h40 (c18.trans c21.symm)
                                · exact h18 (c5.trans c21.symm)
                              · exact h41 (c18.trans c22.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h22 (c7.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                    · exact h13 (c4.trans c7.symm)
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · exact h13 (c4.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h15 (c4.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h30 (c10.trans c22.symm)
                            · exact h23 (c7.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h36 (c15.trans c18.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h43 (c20.trans c21.symm)
                                  · exact h38 (c16.trans c20.symm)
                                  · exact h44 (c20.trans c22.symm)
                                · exact h40 (c18.trans c21.symm)
                                · exact h18 (c5.trans c21.symm)
                              · exact h41 (c18.trans c22.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                        · exact h7 (c1.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h30 (c10.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h36 (c15.trans c18.symm)
                              · exact h41 (c18.trans c22.symm)
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · exact h4 (c1.trans c2.symm)
                                · exact h8 (c2.trans c6.symm)
                                · rcases fin3 (col 3) with c3 | c3 | c3
                                  · exact h5 (c1.trans c3.symm)
                                  · rcases fin3 (col 11) with c11 | c11 | c11
                                    · rcases fin3 (col 14) with c14 | c14 | c14
                                      · exact h31 (c11.trans c14.symm)
                                      · exact h20 (c6.trans c14.symm)
                                      · exact h27 (c9.trans c14.symm)
                                    · exact h11 (c3.trans c11.symm)
                                    · exact h9 (c2.trans c11.symm)
                                  · exact h10 (c3.trans c9.symm)
                            · exact h23 (c7.trans c22.symm)
                        · exact h7 (c1.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                      · exact h22 (c7.trans c17.symm)
                  · exact h12 (c4.trans c6.symm)
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h6 (c1.trans c7.symm)
                        · exact h7 (c1.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · exact h10 (c3.trans c9.symm)
                              · rcases fin3 (col 11) with c11 | c11 | c11
                                · exact h9 (c2.trans c11.symm)
                                · exact h11 (c3.trans c11.symm)
                                · rcases fin3 (col 14) with c14 | c14 | c14
                                  · exact h27 (c9.trans c14.symm)
                                  · exact h20 (c6.trans c14.symm)
                                  · exact h31 (c11.trans c14.symm)
                              · exact h5 (c1.trans c3.symm)
                            · exact h8 (c2.trans c6.symm)
                            · exact h4 (c1.trans c2.symm)
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h15 (c4.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h7 (c1.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h30 (c10.trans c22.symm)
                            · exact h23 (c7.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h36 (c15.trans c18.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h43 (c20.trans c21.symm)
                                  · exact h38 (c16.trans c20.symm)
                                  · exact h44 (c20.trans c22.symm)
                                · exact h40 (c18.trans c21.symm)
                                · exact h18 (c5.trans c21.symm)
                              · exact h41 (c18.trans c22.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h22 (c7.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                    · exact h13 (c4.trans c7.symm)
                · exact h19 (c6.trans c8.symm)
              · exact h35 (c15.trans c16.symm)
              · exact h17 (c5.trans c15.symm)
          · exact h1 (c0.trans c8.symm)
        · exact h34 (c13.trans c16.symm)
        · exact h26 (c8.trans c13.symm)
    · exact h29 (c10.trans c16.symm)
    · rcases fin3 (col 8) with c8 | c8 | c8
      · rcases fin3 (col 13) with c13 | c13 | c13
        · exact h26 (c8.trans c13.symm)
        · exact h34 (c13.trans c16.symm)
        · rcases fin3 (col 0) with c0 | c0 | c0
          · exact h1 (c0.trans c8.symm)
          · rcases fin3 (col 5) with c5 | c5 | c5
            · rcases fin3 (col 15) with c15 | c15 | c15
              · exact h17 (c5.trans c15.symm)
              · exact h35 (c15.trans c16.symm)
              · rcases fin3 (col 6) with c6 | c6 | c6
                · exact h19 (c6.trans c8.symm)
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · exact h13 (c4.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h15 (c4.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h41 (c18.trans c22.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact h18 (c5.trans c21.symm)
                                · exact h40 (c18.trans c21.symm)
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h44 (c20.trans c22.symm)
                                  · exact h38 (c16.trans c20.symm)
                                  · exact h43 (c20.trans c21.symm)
                              · exact h36 (c15.trans c18.symm)
                            · exact h23 (c7.trans c22.symm)
                            · exact h30 (c10.trans c22.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                        · exact h7 (c1.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · exact h4 (c1.trans c2.symm)
                            · exact h8 (c2.trans c6.symm)
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · exact h5 (c1.trans c3.symm)
                              · rcases fin3 (col 11) with c11 | c11 | c11
                                · rcases fin3 (col 14) with c14 | c14 | c14
                                  · exact h31 (c11.trans c14.symm)
                                  · exact h20 (c6.trans c14.symm)
                                  · exact h27 (c9.trans c14.symm)
                                · exact h11 (c3.trans c11.symm)
                                · exact h9 (c2.trans c11.symm)
                              · exact h10 (c3.trans c9.symm)
                        · exact h7 (c1.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                      · exact h22 (c7.trans c17.symm)
                  · exact h12 (c4.trans c6.symm)
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h6 (c1.trans c7.symm)
                        · exact h7 (c1.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h23 (c7.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · rcases fin3 (col 3) with c3 | c3 | c3
                                  · exact h10 (c3.trans c9.symm)
                                  · rcases fin3 (col 11) with c11 | c11 | c11
                                    · exact h9 (c2.trans c11.symm)
                                    · exact h11 (c3.trans c11.symm)
                                    · rcases fin3 (col 14) with c14 | c14 | c14
                                      · exact h27 (c9.trans c14.symm)
                                      · exact h20 (c6.trans c14.symm)
                                      · exact h31 (c11.trans c14.symm)
                                  · exact h5 (c1.trans c3.symm)
                                · exact h8 (c2.trans c6.symm)
                                · exact h4 (c1.trans c2.symm)
                              · exact h41 (c18.trans c22.symm)
                              · exact h36 (c15.trans c18.symm)
                            · exact h30 (c10.trans c22.symm)
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h15 (c4.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h7 (c1.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h41 (c18.trans c22.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact h18 (c5.trans c21.symm)
                                · exact h40 (c18.trans c21.symm)
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h44 (c20.trans c22.symm)
                                  · exact h38 (c16.trans c20.symm)
                                  · exact h43 (c20.trans c21.symm)
                              · exact h36 (c15.trans c18.symm)
                            · exact h23 (c7.trans c22.symm)
                            · exact h30 (c10.trans c22.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h22 (c7.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                    · exact h13 (c4.trans c7.symm)
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · exact h13 (c4.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h15 (c4.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h41 (c18.trans c22.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact h18 (c5.trans c21.symm)
                                · exact h40 (c18.trans c21.symm)
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h44 (c20.trans c22.symm)
                                  · exact h38 (c16.trans c20.symm)
                                  · exact h43 (c20.trans c21.symm)
                              · exact h36 (c15.trans c18.symm)
                            · exact h23 (c7.trans c22.symm)
                            · exact h30 (c10.trans c22.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                        · exact h7 (c1.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · exact h4 (c1.trans c2.symm)
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · exact h5 (c1.trans c3.symm)
                              · rcases fin3 (col 12) with c12 | c12 | c12
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h33 (c12.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h18 (c5.trans c21.symm)
                                    · exact h40 (c18.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h43 (c20.trans c21.symm)
                                      · exact h41 (c18.trans c22.symm)
                                      · exact h23 (c7.trans c22.symm)
                                  · exact h36 (c15.trans c18.symm)
                                · exact h32 (c12.trans c16.symm)
                                · exact h21 (c7.trans c12.symm)
                              · exact h10 (c3.trans c9.symm)
                            · exact h8 (c2.trans c6.symm)
                        · exact h7 (c1.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                      · exact h22 (c7.trans c17.symm)
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h6 (c1.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h23 (c7.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · rcases fin3 (col 3) with c3 | c3 | c3
                                  · exact h10 (c3.trans c9.symm)
                                  · exact h5 (c1.trans c3.symm)
                                  · rcases fin3 (col 11) with c11 | c11 | c11
                                    · exact h9 (c2.trans c11.symm)
                                    · rcases fin3 (col 14) with c14 | c14 | c14
                                      · exact h27 (c9.trans c14.symm)
                                      · exact h31 (c11.trans c14.symm)
                                      · exact h20 (c6.trans c14.symm)
                                    · exact h11 (c3.trans c11.symm)
                                · exact h4 (c1.trans c2.symm)
                                · exact h8 (c2.trans c6.symm)
                              · exact h41 (c18.trans c22.symm)
                              · exact h36 (c15.trans c18.symm)
                            · exact h30 (c10.trans c22.symm)
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h7 (c1.trans c17.symm)
                    · exact h13 (c4.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h7 (c1.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · rcases fin3 (col 12) with c12 | c12 | c12
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h33 (c12.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h18 (c5.trans c21.symm)
                                    · exact h40 (c18.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h43 (c20.trans c21.symm)
                                      · exact h41 (c18.trans c22.symm)
                                      · exact h23 (c7.trans c22.symm)
                                  · exact h36 (c15.trans c18.symm)
                                · exact h32 (c12.trans c16.symm)
                                · exact h21 (c7.trans c12.symm)
                              · exact h5 (c1.trans c3.symm)
                              · exact h10 (c3.trans c9.symm)
                            · exact h4 (c1.trans c2.symm)
                            · exact h8 (c2.trans c6.symm)
                        · exact h6 (c1.trans c7.symm)
                      · exact h15 (c4.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                  · exact h12 (c4.trans c6.symm)
            · exact h0 (c0.trans c5.symm)
            · exact h16 (c5.trans c13.symm)
          · rcases fin3 (col 19) with c19 | c19 | c19
            · rcases fin3 (col 23) with c23 | c23 | c23
              · rcases fin3 (col 7) with c7 | c7 | c7
                · exact h24 (c7.trans c23.symm)
                · rcases fin3 (col 22) with c22 | c22 | c22
                  · rcases fin3 (col 20) with c20 | c20 | c20
                    · exact h44 (c20.trans c22.symm)
                    · exact h38 (c16.trans c20.symm)
                    · rcases fin3 (col 21) with c21 | c21 | c21
                      · exact h42 (c19.trans c21.symm)
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · rcases fin3 (col 18) with c18 | c18 | c18
                          · exact h41 (c18.trans c22.symm)
                          · exact h40 (c18.trans c21.symm)
                          · rcases fin3 (col 15) with c15 | c15 | c15
                            · exact h17 (c5.trans c15.symm)
                            · exact h35 (c15.trans c16.symm)
                            · exact h36 (c15.trans c18.symm)
                        · exact h18 (c5.trans c21.symm)
                        · exact h0 (c0.trans c5.symm)
                      · exact h43 (c20.trans c21.symm)
                  · exact h23 (c7.trans c22.symm)
                  · exact h30 (c10.trans c22.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · rcases fin3 (col 1) with c1 | c1 | c1
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h7 (c1.trans c17.symm)
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 3) with c3 | c3 | c3
                            · exact h5 (c1.trans c3.symm)
                            · rcases fin3 (col 5) with c5 | c5 | c5
                              · rcases fin3 (col 15) with c15 | c15 | c15
                                · exact h17 (c5.trans c15.symm)
                                · exact h35 (c15.trans c16.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h33 (c12.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h18 (c5.trans c21.symm)
                                    · exact h40 (c18.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h43 (c20.trans c21.symm)
                                      · exact h41 (c18.trans c22.symm)
                                      · exact h23 (c7.trans c22.symm)
                                  · exact h36 (c15.trans c18.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact h42 (c19.trans c21.symm)
                                · exact h18 (c5.trans c21.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h33 (c12.trans c18.symm)
                                  · rcases fin3 (col 22) with c22 | c22 | c22
                                    · rcases fin3 (col 20) with c20 | c20 | c20
                                      · exact h44 (c20.trans c22.symm)
                                      · exact h38 (c16.trans c20.symm)
                                      · exact h43 (c20.trans c21.symm)
                                    · exact h41 (c18.trans c22.symm)
                                    · exact h23 (c7.trans c22.symm)
                                  · exact h40 (c18.trans c21.symm)
                              · exact h0 (c0.trans c5.symm)
                            · exact h10 (c3.trans c9.symm)
                        · exact h15 (c4.trans c17.symm)
                        · exact h13 (c4.trans c7.symm)
                      · exact h22 (c7.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · exact h15 (c4.trans c17.symm)
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · exact h19 (c6.trans c8.symm)
                          · exact h12 (c4.trans c6.symm)
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · exact h28 (c9.trans c17.symm)
                            · exact h14 (c4.trans c9.symm)
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · rcases fin3 (col 5) with c5 | c5 | c5
                                  · rcases fin3 (col 15) with c15 | c15 | c15
                                    · exact h17 (c5.trans c15.symm)
                                    · exact h35 (c15.trans c16.symm)
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · exact h33 (c12.trans c18.symm)
                                      · rcases fin3 (col 21) with c21 | c21 | c21
                                        · exact h18 (c5.trans c21.symm)
                                        · exact h40 (c18.trans c21.symm)
                                        · rcases fin3 (col 22) with c22 | c22 | c22
                                          · rcases fin3 (col 20) with c20 | c20 | c20
                                            · exact h44 (c20.trans c22.symm)
                                            · exact h38 (c16.trans c20.symm)
                                            · exact h43 (c20.trans c21.symm)
                                          · exact h41 (c18.trans c22.symm)
                                          · exact h23 (c7.trans c22.symm)
                                      · exact h36 (c15.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h42 (c19.trans c21.symm)
                                    · exact h18 (c5.trans c21.symm)
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · exact h33 (c12.trans c18.symm)
                                      · rcases fin3 (col 22) with c22 | c22 | c22
                                        · rcases fin3 (col 20) with c20 | c20 | c20
                                          · exact h44 (c20.trans c22.symm)
                                          · exact h38 (c16.trans c20.symm)
                                          · exact h43 (c20.trans c21.symm)
                                        · exact h41 (c18.trans c22.symm)
                                        · exact h23 (c7.trans c22.symm)
                                      · exact h40 (c18.trans c21.symm)
                                  · exact h0 (c0.trans c5.symm)
                                · exact h5 (c1.trans c3.symm)
                                · exact h10 (c3.trans c9.symm)
                              · exact h4 (c1.trans c2.symm)
                              · exact h8 (c2.trans c6.symm)
                        · exact h13 (c4.trans c7.symm)
                      · exact h7 (c1.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                    · exact h6 (c1.trans c7.symm)
                  · exact h32 (c12.trans c16.symm)
                  · exact h21 (c7.trans c12.symm)
              · exact h39 (c16.trans c23.symm)
              · exact h3 (c0.trans c23.symm)
            · exact h37 (c16.trans c19.symm)
            · exact h2 (c0.trans c19.symm)
      · rcases fin3 (col 0) with c0 | c0 | c0
        · rcases fin3 (col 19) with c19 | c19 | c19
          · exact h2 (c0.trans c19.symm)
          · exact h37 (c16.trans c19.symm)
          · rcases fin3 (col 23) with c23 | c23 | c23
            · exact h3 (c0.trans c23.symm)
            · exact h39 (c16.trans c23.symm)
            · rcases fin3 (col 7) with c7 | c7 | c7
              · rcases fin3 (col 22) with c22 | c22 | c22
                · exact h23 (c7.trans c22.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact h21 (c7.trans c12.symm)
                  · exact h32 (c12.trans c16.symm)
                  · rcases fin3 (col 18) with c18 | c18 | c18
                    · rcases fin3 (col 21) with c21 | c21 | c21
                      · exact h40 (c18.trans c21.symm)
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · exact h0 (c0.trans c5.symm)
                        · exact h18 (c5.trans c21.symm)
                        · rcases fin3 (col 15) with c15 | c15 | c15
                          · exact h36 (c15.trans c18.symm)
                          · exact h35 (c15.trans c16.symm)
                          · exact h17 (c5.trans c15.symm)
                      · exact h42 (c19.trans c21.symm)
                    · exact h41 (c18.trans c22.symm)
                    · exact h33 (c12.trans c18.symm)
                · exact h30 (c10.trans c22.symm)
              · rcases fin3 (col 22) with c22 | c22 | c22
                · rcases fin3 (col 20) with c20 | c20 | c20
                  · exact h44 (c20.trans c22.symm)
                  · exact h38 (c16.trans c20.symm)
                  · rcases fin3 (col 1) with c1 | c1 | c1
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h7 (c1.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · exact h12 (c4.trans c6.symm)
                          · exact h19 (c6.trans c8.symm)
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · exact h14 (c4.trans c9.symm)
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · exact h4 (c1.trans c2.symm)
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · exact h5 (c1.trans c3.symm)
                                · exact h10 (c3.trans c9.symm)
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · rcases fin3 (col 14) with c14 | c14 | c14
                                    · exact h31 (c11.trans c14.symm)
                                    · exact h27 (c9.trans c14.symm)
                                    · exact h20 (c6.trans c14.symm)
                                  · exact h9 (c2.trans c11.symm)
                                  · exact h11 (c3.trans c11.symm)
                              · exact h8 (c2.trans c6.symm)
                            · exact h28 (c9.trans c17.symm)
                        · exact h13 (c4.trans c7.symm)
                        · exact h15 (c4.trans c17.symm)
                    · exact h6 (c1.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · exact h15 (c4.trans c17.symm)
                        · exact h13 (c4.trans c7.symm)
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · exact h28 (c9.trans c17.symm)
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · exact h8 (c2.trans c6.symm)
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact h11 (c3.trans c11.symm)
                                  · exact h9 (c2.trans c11.symm)
                                  · rcases fin3 (col 14) with c14 | c14 | c14
                                    · exact h20 (c6.trans c14.symm)
                                    · exact h27 (c9.trans c14.symm)
                                    · exact h31 (c11.trans c14.symm)
                                · exact h10 (c3.trans c9.symm)
                                · exact h5 (c1.trans c3.symm)
                              · exact h4 (c1.trans c2.symm)
                            · exact h14 (c4.trans c9.symm)
                          · exact h19 (c6.trans c8.symm)
                          · exact h12 (c4.trans c6.symm)
                      · exact h22 (c7.trans c17.symm)
                      · exact h7 (c1.trans c17.symm)
                · exact h23 (c7.trans c22.symm)
                · exact h30 (c10.trans c22.symm)
              · exact h24 (c7.trans c23.symm)
        · exact h1 (c0.trans c8.symm)
        · rcases fin3 (col 19) with c19 | c19 | c19
          · rcases fin3 (col 23) with c23 | c23 | c23
            · rcases fin3 (col 7) with c7 | c7 | c7
              · exact h24 (c7.trans c23.symm)
              · rcases fin3 (col 22) with c22 | c22 | c22
                · rcases fin3 (col 20) with c20 | c20 | c20
                  · exact h44 (c20.trans c22.symm)
                  · exact h38 (c16.trans c20.symm)
                  · rcases fin3 (col 21) with c21 | c21 | c21
                    · exact h42 (c19.trans c21.symm)
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · rcases fin3 (col 18) with c18 | c18 | c18
                        · exact h41 (c18.trans c22.symm)
                        · exact h40 (c18.trans c21.symm)
                        · rcases fin3 (col 15) with c15 | c15 | c15
                          · exact h17 (c5.trans c15.symm)
                          · exact h35 (c15.trans c16.symm)
                          · exact h36 (c15.trans c18.symm)
                      · exact h18 (c5.trans c21.symm)
                      · exact h0 (c0.trans c5.symm)
                    · exact h43 (c20.trans c21.symm)
                · exact h23 (c7.trans c22.symm)
                · exact h30 (c10.trans c22.symm)
              · rcases fin3 (col 12) with c12 | c12 | c12
                · rcases fin3 (col 1) with c1 | c1 | c1
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact h7 (c1.trans c17.symm)
                    · rcases fin3 (col 4) with c4 | c4 | c4
                      · rcases fin3 (col 6) with c6 | c6 | c6
                        · exact h12 (c4.trans c6.symm)
                        · exact h19 (c6.trans c8.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · exact h4 (c1.trans c2.symm)
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · exact h5 (c1.trans c3.symm)
                              · rcases fin3 (col 5) with c5 | c5 | c5
                                · rcases fin3 (col 13) with c13 | c13 | c13
                                  · exact h16 (c5.trans c13.symm)
                                  · exact h26 (c8.trans c13.symm)
                                  · rcases fin3 (col 15) with c15 | c15 | c15
                                    · exact h17 (c5.trans c15.symm)
                                    · exact h35 (c15.trans c16.symm)
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · exact h33 (c12.trans c18.symm)
                                      · rcases fin3 (col 21) with c21 | c21 | c21
                                        · exact h18 (c5.trans c21.symm)
                                        · exact h40 (c18.trans c21.symm)
                                        · rcases fin3 (col 22) with c22 | c22 | c22
                                          · rcases fin3 (col 20) with c20 | c20 | c20
                                            · exact h44 (c20.trans c22.symm)
                                            · exact h38 (c16.trans c20.symm)
                                            · exact h43 (c20.trans c21.symm)
                                          · exact h41 (c18.trans c22.symm)
                                          · exact h23 (c7.trans c22.symm)
                                      · exact h36 (c15.trans c18.symm)
                                · rcases fin3 (col 21) with c21 | c21 | c21
                                  · exact h42 (c19.trans c21.symm)
                                  · exact h18 (c5.trans c21.symm)
                                  · rcases fin3 (col 18) with c18 | c18 | c18
                                    · exact h33 (c12.trans c18.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h43 (c20.trans c21.symm)
                                      · exact h41 (c18.trans c22.symm)
                                      · exact h23 (c7.trans c22.symm)
                                    · exact h40 (c18.trans c21.symm)
                                · exact h0 (c0.trans c5.symm)
                              · exact h10 (c3.trans c9.symm)
                            · exact h8 (c2.trans c6.symm)
                      · exact h15 (c4.trans c17.symm)
                      · exact h13 (c4.trans c7.symm)
                    · exact h22 (c7.trans c17.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 4) with c4 | c4 | c4
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 9) with c9 | c9 | c9
                        · exact h28 (c9.trans c17.symm)
                        · exact h14 (c4.trans c9.symm)
                        · rcases fin3 (col 3) with c3 | c3 | c3
                          · rcases fin3 (col 5) with c5 | c5 | c5
                            · rcases fin3 (col 13) with c13 | c13 | c13
                              · exact h16 (c5.trans c13.symm)
                              · exact h26 (c8.trans c13.symm)
                              · rcases fin3 (col 15) with c15 | c15 | c15
                                · exact h17 (c5.trans c15.symm)
                                · exact h35 (c15.trans c16.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h33 (c12.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h18 (c5.trans c21.symm)
                                    · exact h40 (c18.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h38 (c16.trans c20.symm)
                                        · exact h43 (c20.trans c21.symm)
                                      · exact h41 (c18.trans c22.symm)
                                      · exact h23 (c7.trans c22.symm)
                                  · exact h36 (c15.trans c18.symm)
                            · rcases fin3 (col 21) with c21 | c21 | c21
                              · exact h42 (c19.trans c21.symm)
                              · exact h18 (c5.trans c21.symm)
                              · rcases fin3 (col 18) with c18 | c18 | c18
                                · exact h33 (c12.trans c18.symm)
                                · rcases fin3 (col 22) with c22 | c22 | c22
                                  · rcases fin3 (col 20) with c20 | c20 | c20
                                    · exact h44 (c20.trans c22.symm)
                                    · exact h38 (c16.trans c20.symm)
                                    · exact h43 (c20.trans c21.symm)
                                  · exact h41 (c18.trans c22.symm)
                                  · exact h23 (c7.trans c22.symm)
                                · exact h40 (c18.trans c21.symm)
                            · exact h0 (c0.trans c5.symm)
                          · exact h5 (c1.trans c3.symm)
                          · exact h10 (c3.trans c9.symm)
                      · exact h13 (c4.trans c7.symm)
                    · exact h7 (c1.trans c17.symm)
                    · exact h22 (c7.trans c17.symm)
                  · exact h6 (c1.trans c7.symm)
                · exact h32 (c12.trans c16.symm)
                · exact h21 (c7.trans c12.symm)
            · exact h39 (c16.trans c23.symm)
            · exact h3 (c0.trans c23.symm)
          · exact h37 (c16.trans c19.symm)
          · exact h2 (c0.trans c19.symm)
      · exact h25 (c8.trans c10.symm)
  · rcases fin3 (col 10) with c10 | c10 | c10
    · rcases fin3 (col 8) with c8 | c8 | c8
      · exact h25 (c8.trans c10.symm)
      · rcases fin3 (col 13) with c13 | c13 | c13
        · rcases fin3 (col 0) with c0 | c0 | c0
          · rcases fin3 (col 19) with c19 | c19 | c19
            · exact h2 (c0.trans c19.symm)
            · rcases fin3 (col 23) with c23 | c23 | c23
              · exact h3 (c0.trans c23.symm)
              · rcases fin3 (col 7) with c7 | c7 | c7
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact h21 (c7.trans c12.symm)
                  · rcases fin3 (col 1) with c1 | c1 | c1
                    · exact h6 (c1.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · exact h7 (c1.trans c17.symm)
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · exact h13 (c4.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 3) with c3 | c3 | c3
                            · exact h10 (c3.trans c9.symm)
                            · exact h5 (c1.trans c3.symm)
                            · rcases fin3 (col 5) with c5 | c5 | c5
                              · exact h0 (c0.trans c5.symm)
                              · rcases fin3 (col 15) with c15 | c15 | c15
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h36 (c15.trans c18.symm)
                                  · exact h33 (c12.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h23 (c7.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h38 (c16.trans c20.symm)
                                      · exact h41 (c18.trans c22.symm)
                                    · exact h18 (c5.trans c21.symm)
                                    · exact h40 (c18.trans c21.symm)
                                · exact h17 (c5.trans c15.symm)
                                · exact h35 (c15.trans c16.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h40 (c18.trans c21.symm)
                                  · exact h33 (c12.trans c18.symm)
                                  · rcases fin3 (col 22) with c22 | c22 | c22
                                    · exact h23 (c7.trans c22.symm)
                                    · rcases fin3 (col 20) with c20 | c20 | c20
                                      · exact h43 (c20.trans c21.symm)
                                      · exact h44 (c20.trans c22.symm)
                                      · exact h38 (c16.trans c20.symm)
                                    · exact h41 (c18.trans c22.symm)
                                · exact h42 (c19.trans c21.symm)
                                · exact h18 (c5.trans c21.symm)
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h15 (c4.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · exact h13 (c4.trans c7.symm)
                        · exact h15 (c4.trans c17.symm)
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · exact h8 (c2.trans c6.symm)
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · exact h10 (c3.trans c9.symm)
                                · rcases fin3 (col 5) with c5 | c5 | c5
                                  · exact h0 (c0.trans c5.symm)
                                  · rcases fin3 (col 15) with c15 | c15 | c15
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · exact h36 (c15.trans c18.symm)
                                      · exact h33 (c12.trans c18.symm)
                                      · rcases fin3 (col 21) with c21 | c21 | c21
                                        · rcases fin3 (col 22) with c22 | c22 | c22
                                          · exact h23 (c7.trans c22.symm)
                                          · rcases fin3 (col 20) with c20 | c20 | c20
                                            · exact h43 (c20.trans c21.symm)
                                            · exact h44 (c20.trans c22.symm)
                                            · exact h38 (c16.trans c20.symm)
                                          · exact h41 (c18.trans c22.symm)
                                        · exact h18 (c5.trans c21.symm)
                                        · exact h40 (c18.trans c21.symm)
                                    · exact h17 (c5.trans c15.symm)
                                    · exact h35 (c15.trans c16.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · exact h40 (c18.trans c21.symm)
                                      · exact h33 (c12.trans c18.symm)
                                      · rcases fin3 (col 22) with c22 | c22 | c22
                                        · exact h23 (c7.trans c22.symm)
                                        · rcases fin3 (col 20) with c20 | c20 | c20
                                          · exact h43 (c20.trans c21.symm)
                                          · exact h44 (c20.trans c22.symm)
                                          · exact h38 (c16.trans c20.symm)
                                        · exact h41 (c18.trans c22.symm)
                                    · exact h42 (c19.trans c21.symm)
                                    · exact h18 (c5.trans c21.symm)
                                · exact h5 (c1.trans c3.symm)
                              · exact h4 (c1.trans c2.symm)
                            · exact h28 (c9.trans c17.symm)
                            · exact h14 (c4.trans c9.symm)
                          · exact h19 (c6.trans c8.symm)
                          · exact h12 (c4.trans c6.symm)
                      · exact h7 (c1.trans c17.symm)
                  · exact h32 (c12.trans c16.symm)
                · exact h24 (c7.trans c23.symm)
                · rcases fin3 (col 22) with c22 | c22 | c22
                  · exact h30 (c10.trans c22.symm)
                  · rcases fin3 (col 20) with c20 | c20 | c20
                    · rcases fin3 (col 21) with c21 | c21 | c21
                      · exact h43 (c20.trans c21.symm)
                      · exact h42 (c19.trans c21.symm)
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · exact h0 (c0.trans c5.symm)
                        · rcases fin3 (col 18) with c18 | c18 | c18
                          · rcases fin3 (col 15) with c15 | c15 | c15
                            · exact h36 (c15.trans c18.symm)
                            · exact h17 (c5.trans c15.symm)
                            · exact h35 (c15.trans c16.symm)
                          · exact h41 (c18.trans c22.symm)
                          · exact h40 (c18.trans c21.symm)
                        · exact h18 (c5.trans c21.symm)
                    · exact h44 (c20.trans c22.symm)
                    · exact h38 (c16.trans c20.symm)
                  · exact h23 (c7.trans c22.symm)
              · exact h39 (c16.trans c23.symm)
            · exact h37 (c16.trans c19.symm)
          · exact h1 (c0.trans c8.symm)
          · rcases fin3 (col 5) with c5 | c5 | c5
            · exact h16 (c5.trans c13.symm)
            · rcases fin3 (col 15) with c15 | c15 | c15
              · rcases fin3 (col 6) with c6 | c6 | c6
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · exact h12 (c4.trans c6.symm)
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h6 (c1.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · exact h8 (c2.trans c6.symm)
                            · exact h4 (c1.trans c2.symm)
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · exact h10 (c3.trans c9.symm)
                              · exact h5 (c1.trans c3.symm)
                              · rcases fin3 (col 12) with c12 | c12 | c12
                                · exact h21 (c7.trans c12.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h36 (c15.trans c18.symm)
                                  · exact h33 (c12.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h23 (c7.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h38 (c16.trans c20.symm)
                                      · exact h41 (c18.trans c22.symm)
                                    · exact h18 (c5.trans c21.symm)
                                    · exact h40 (c18.trans c21.symm)
                                · exact h32 (c12.trans c16.symm)
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h7 (c1.trans c17.symm)
                    · exact h13 (c4.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h7 (c1.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h30 (c10.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h36 (c15.trans c18.symm)
                              · exact h41 (c18.trans c22.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h43 (c20.trans c21.symm)
                                  · exact h44 (c20.trans c22.symm)
                                  · exact h38 (c16.trans c20.symm)
                                · exact h18 (c5.trans c21.symm)
                                · exact h40 (c18.trans c21.symm)
                            · exact h23 (c7.trans c22.symm)
                        · exact h6 (c1.trans c7.symm)
                      · exact h15 (c4.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h6 (c1.trans c7.symm)
                        · exact h7 (c1.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · exact h8 (c2.trans c6.symm)
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · exact h10 (c3.trans c9.symm)
                              · rcases fin3 (col 12) with c12 | c12 | c12
                                · exact h21 (c7.trans c12.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h36 (c15.trans c18.symm)
                                  · exact h33 (c12.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h23 (c7.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h38 (c16.trans c20.symm)
                                      · exact h41 (c18.trans c22.symm)
                                    · exact h18 (c5.trans c21.symm)
                                    · exact h40 (c18.trans c21.symm)
                                · exact h32 (c12.trans c16.symm)
                              · exact h5 (c1.trans c3.symm)
                            · exact h4 (c1.trans c2.symm)
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h15 (c4.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h7 (c1.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h30 (c10.trans c22.symm)
                            · exact h23 (c7.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h36 (c15.trans c18.symm)
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · exact h8 (c2.trans c6.symm)
                                · rcases fin3 (col 3) with c3 | c3 | c3
                                  · rcases fin3 (col 11) with c11 | c11 | c11
                                    · exact h11 (c3.trans c11.symm)
                                    · exact h9 (c2.trans c11.symm)
                                    · rcases fin3 (col 14) with c14 | c14 | c14
                                      · exact h20 (c6.trans c14.symm)
                                      · exact h27 (c9.trans c14.symm)
                                      · exact h31 (c11.trans c14.symm)
                                  · exact h10 (c3.trans c9.symm)
                                  · exact h5 (c1.trans c3.symm)
                                · exact h4 (c1.trans c2.symm)
                              · exact h41 (c18.trans c22.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h22 (c7.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                    · exact h13 (c4.trans c7.symm)
                · exact h19 (c6.trans c8.symm)
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · exact h13 (c4.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h15 (c4.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h30 (c10.trans c22.symm)
                            · exact h23 (c7.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h36 (c15.trans c18.symm)
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · exact h4 (c1.trans c2.symm)
                                · rcases fin3 (col 3) with c3 | c3 | c3
                                  · exact h5 (c1.trans c3.symm)
                                  · exact h10 (c3.trans c9.symm)
                                  · rcases fin3 (col 11) with c11 | c11 | c11
                                    · rcases fin3 (col 14) with c14 | c14 | c14
                                      · exact h31 (c11.trans c14.symm)
                                      · exact h27 (c9.trans c14.symm)
                                      · exact h20 (c6.trans c14.symm)
                                    · exact h9 (c2.trans c11.symm)
                                    · exact h11 (c3.trans c11.symm)
                                · exact h8 (c2.trans c6.symm)
                              · exact h41 (c18.trans c22.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                        · exact h7 (c1.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h30 (c10.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h36 (c15.trans c18.symm)
                              · exact h41 (c18.trans c22.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h43 (c20.trans c21.symm)
                                  · exact h44 (c20.trans c22.symm)
                                  · exact h38 (c16.trans c20.symm)
                                · exact h18 (c5.trans c21.symm)
                                · exact h40 (c18.trans c21.symm)
                            · exact h23 (c7.trans c22.symm)
                        · exact h7 (c1.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                      · exact h22 (c7.trans c17.symm)
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h6 (c1.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · exact h10 (c3.trans c9.symm)
                              · exact h5 (c1.trans c3.symm)
                              · rcases fin3 (col 11) with c11 | c11 | c11
                                · exact h9 (c2.trans c11.symm)
                                · rcases fin3 (col 14) with c14 | c14 | c14
                                  · exact h27 (c9.trans c14.symm)
                                  · exact h31 (c11.trans c14.symm)
                                  · exact h20 (c6.trans c14.symm)
                                · exact h11 (c3.trans c11.symm)
                            · exact h4 (c1.trans c2.symm)
                            · exact h8 (c2.trans c6.symm)
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h7 (c1.trans c17.symm)
                    · exact h13 (c4.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h7 (c1.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h30 (c10.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h36 (c15.trans c18.symm)
                              · exact h41 (c18.trans c22.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h43 (c20.trans c21.symm)
                                  · exact h44 (c20.trans c22.symm)
                                  · exact h38 (c16.trans c20.symm)
                                · exact h18 (c5.trans c21.symm)
                                · exact h40 (c18.trans c21.symm)
                            · exact h23 (c7.trans c22.symm)
                        · exact h6 (c1.trans c7.symm)
                      · exact h15 (c4.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                  · exact h12 (c4.trans c6.symm)
              · exact h17 (c5.trans c15.symm)
              · exact h35 (c15.trans c16.symm)
            · exact h0 (c0.trans c5.symm)
        · exact h26 (c8.trans c13.symm)
        · exact h34 (c13.trans c16.symm)
      · rcases fin3 (col 0) with c0 | c0 | c0
        · rcases fin3 (col 19) with c19 | c19 | c19
          · exact h2 (c0.trans c19.symm)
          · rcases fin3 (col 23) with c23 | c23 | c23
            · exact h3 (c0.trans c23.symm)
            · rcases fin3 (col 7) with c7 | c7 | c7
              · rcases fin3 (col 12) with c12 | c12 | c12
                · exact h21 (c7.trans c12.symm)
                · rcases fin3 (col 1) with c1 | c1 | c1
                  · exact h6 (c1.trans c7.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact h22 (c7.trans c17.symm)
                    · exact h7 (c1.trans c17.symm)
                    · rcases fin3 (col 4) with c4 | c4 | c4
                      · exact h13 (c4.trans c7.symm)
                      · rcases fin3 (col 6) with c6 | c6 | c6
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · exact h8 (c2.trans c6.symm)
                            · exact h4 (c1.trans c2.symm)
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · exact h10 (c3.trans c9.symm)
                              · exact h5 (c1.trans c3.symm)
                              · rcases fin3 (col 5) with c5 | c5 | c5
                                · exact h0 (c0.trans c5.symm)
                                · rcases fin3 (col 13) with c13 | c13 | c13
                                  · rcases fin3 (col 15) with c15 | c15 | c15
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · exact h36 (c15.trans c18.symm)
                                      · exact h33 (c12.trans c18.symm)
                                      · rcases fin3 (col 21) with c21 | c21 | c21
                                        · rcases fin3 (col 22) with c22 | c22 | c22
                                          · exact h23 (c7.trans c22.symm)
                                          · rcases fin3 (col 20) with c20 | c20 | c20
                                            · exact h43 (c20.trans c21.symm)
                                            · exact h44 (c20.trans c22.symm)
                                            · exact h38 (c16.trans c20.symm)
                                          · exact h41 (c18.trans c22.symm)
                                        · exact h18 (c5.trans c21.symm)
                                        · exact h40 (c18.trans c21.symm)
                                    · exact h17 (c5.trans c15.symm)
                                    · exact h35 (c15.trans c16.symm)
                                  · exact h16 (c5.trans c13.symm)
                                  · exact h26 (c8.trans c13.symm)
                                · rcases fin3 (col 21) with c21 | c21 | c21
                                  · rcases fin3 (col 18) with c18 | c18 | c18
                                    · exact h40 (c18.trans c21.symm)
                                    · exact h33 (c12.trans c18.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h23 (c7.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h38 (c16.trans c20.symm)
                                      · exact h41 (c18.trans c22.symm)
                                  · exact h42 (c19.trans c21.symm)
                                  · exact h18 (c5.trans c21.symm)
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h12 (c4.trans c6.symm)
                        · exact h19 (c6.trans c8.symm)
                      · exact h15 (c4.trans c17.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact h22 (c7.trans c17.symm)
                    · rcases fin3 (col 4) with c4 | c4 | c4
                      · exact h13 (c4.trans c7.symm)
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 9) with c9 | c9 | c9
                        · rcases fin3 (col 3) with c3 | c3 | c3
                          · exact h10 (c3.trans c9.symm)
                          · rcases fin3 (col 5) with c5 | c5 | c5
                            · exact h0 (c0.trans c5.symm)
                            · rcases fin3 (col 13) with c13 | c13 | c13
                              · rcases fin3 (col 15) with c15 | c15 | c15
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h36 (c15.trans c18.symm)
                                  · exact h33 (c12.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · exact h23 (c7.trans c22.symm)
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h38 (c16.trans c20.symm)
                                      · exact h41 (c18.trans c22.symm)
                                    · exact h18 (c5.trans c21.symm)
                                    · exact h40 (c18.trans c21.symm)
                                · exact h17 (c5.trans c15.symm)
                                · exact h35 (c15.trans c16.symm)
                              · exact h16 (c5.trans c13.symm)
                              · exact h26 (c8.trans c13.symm)
                            · rcases fin3 (col 21) with c21 | c21 | c21
                              · rcases fin3 (col 18) with c18 | c18 | c18
                                · exact h40 (c18.trans c21.symm)
                                · exact h33 (c12.trans c18.symm)
                                · rcases fin3 (col 22) with c22 | c22 | c22
                                  · exact h23 (c7.trans c22.symm)
                                  · rcases fin3 (col 20) with c20 | c20 | c20
                                    · exact h43 (c20.trans c21.symm)
                                    · exact h44 (c20.trans c22.symm)
                                    · exact h38 (c16.trans c20.symm)
                                  · exact h41 (c18.trans c22.symm)
                              · exact h42 (c19.trans c21.symm)
                              · exact h18 (c5.trans c21.symm)
                          · exact h5 (c1.trans c3.symm)
                        · exact h28 (c9.trans c17.symm)
                        · exact h14 (c4.trans c9.symm)
                    · exact h7 (c1.trans c17.symm)
                · exact h32 (c12.trans c16.symm)
              · exact h24 (c7.trans c23.symm)
              · rcases fin3 (col 22) with c22 | c22 | c22
                · exact h30 (c10.trans c22.symm)
                · rcases fin3 (col 20) with c20 | c20 | c20
                  · rcases fin3 (col 21) with c21 | c21 | c21
                    · exact h43 (c20.trans c21.symm)
                    · exact h42 (c19.trans c21.symm)
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · exact h0 (c0.trans c5.symm)
                      · rcases fin3 (col 18) with c18 | c18 | c18
                        · rcases fin3 (col 15) with c15 | c15 | c15
                          · exact h36 (c15.trans c18.symm)
                          · exact h17 (c5.trans c15.symm)
                          · exact h35 (c15.trans c16.symm)
                        · exact h41 (c18.trans c22.symm)
                        · exact h40 (c18.trans c21.symm)
                      · exact h18 (c5.trans c21.symm)
                  · exact h44 (c20.trans c22.symm)
                  · exact h38 (c16.trans c20.symm)
                · exact h23 (c7.trans c22.symm)
            · exact h39 (c16.trans c23.symm)
          · exact h37 (c16.trans c19.symm)
        · rcases fin3 (col 19) with c19 | c19 | c19
          · rcases fin3 (col 23) with c23 | c23 | c23
            · rcases fin3 (col 7) with c7 | c7 | c7
              · exact h24 (c7.trans c23.symm)
              · rcases fin3 (col 22) with c22 | c22 | c22
                · exact h30 (c10.trans c22.symm)
                · exact h23 (c7.trans c22.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · rcases fin3 (col 18) with c18 | c18 | c18
                    · exact h33 (c12.trans c18.symm)
                    · rcases fin3 (col 21) with c21 | c21 | c21
                      · exact h42 (c19.trans c21.symm)
                      · exact h40 (c18.trans c21.symm)
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · rcases fin3 (col 15) with c15 | c15 | c15
                          · exact h17 (c5.trans c15.symm)
                          · exact h36 (c15.trans c18.symm)
                          · exact h35 (c15.trans c16.symm)
                        · exact h0 (c0.trans c5.symm)
                        · exact h18 (c5.trans c21.symm)
                    · exact h41 (c18.trans c22.symm)
                  · exact h21 (c7.trans c12.symm)
                  · exact h32 (c12.trans c16.symm)
              · rcases fin3 (col 22) with c22 | c22 | c22
                · exact h30 (c10.trans c22.symm)
                · rcases fin3 (col 20) with c20 | c20 | c20
                  · rcases fin3 (col 1) with c1 | c1 | c1
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h7 (c1.trans c17.symm)
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · exact h12 (c4.trans c6.symm)
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · exact h14 (c4.trans c9.symm)
                            · exact h28 (c9.trans c17.symm)
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · exact h4 (c1.trans c2.symm)
                              · exact h8 (c2.trans c6.symm)
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · exact h5 (c1.trans c3.symm)
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · rcases fin3 (col 14) with c14 | c14 | c14
                                    · exact h31 (c11.trans c14.symm)
                                    · exact h20 (c6.trans c14.symm)
                                    · exact h27 (c9.trans c14.symm)
                                  · exact h11 (c3.trans c11.symm)
                                  · exact h9 (c2.trans c11.symm)
                                · exact h10 (c3.trans c9.symm)
                          · exact h19 (c6.trans c8.symm)
                        · exact h15 (c4.trans c17.symm)
                        · exact h13 (c4.trans c7.symm)
                      · exact h22 (c7.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · exact h15 (c4.trans c17.symm)
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · exact h28 (c9.trans c17.symm)
                            · exact h14 (c4.trans c9.symm)
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · exact h8 (c2.trans c6.symm)
                              · exact h4 (c1.trans c2.symm)
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact h11 (c3.trans c11.symm)
                                  · rcases fin3 (col 14) with c14 | c14 | c14
                                    · exact h20 (c6.trans c14.symm)
                                    · exact h31 (c11.trans c14.symm)
                                    · exact h27 (c9.trans c14.symm)
                                  · exact h9 (c2.trans c11.symm)
                                · exact h5 (c1.trans c3.symm)
                                · exact h10 (c3.trans c9.symm)
                          · exact h12 (c4.trans c6.symm)
                          · exact h19 (c6.trans c8.symm)
                        · exact h13 (c4.trans c7.symm)
                      · exact h7 (c1.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                    · exact h6 (c1.trans c7.symm)
                  · exact h44 (c20.trans c22.symm)
                  · exact h38 (c16.trans c20.symm)
                · exact h23 (c7.trans c22.symm)
            · exact h3 (c0.trans c23.symm)
            · exact h39 (c16.trans c23.symm)
          · exact h2 (c0.trans c19.symm)
          · exact h37 (c16.trans c19.symm)
        · exact h1 (c0.trans c8.symm)
    · rcases fin3 (col 8) with c8 | c8 | c8
      · rcases fin3 (col 13) with c13 | c13 | c13
        · exact h26 (c8.trans c13.symm)
        · rcases fin3 (col 0) with c0 | c0 | c0
          · exact h1 (c0.trans c8.symm)
          · rcases fin3 (col 19) with c19 | c19 | c19
            · rcases fin3 (col 23) with c23 | c23 | c23
              · rcases fin3 (col 7) with c7 | c7 | c7
                · exact h24 (c7.trans c23.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · rcases fin3 (col 1) with c1 | c1 | c1
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h7 (c1.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 3) with c3 | c3 | c3
                            · exact h5 (c1.trans c3.symm)
                            · exact h10 (c3.trans c9.symm)
                            · rcases fin3 (col 5) with c5 | c5 | c5
                              · rcases fin3 (col 15) with c15 | c15 | c15
                                · exact h17 (c5.trans c15.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h33 (c12.trans c18.symm)
                                  · exact h36 (c15.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h18 (c5.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h38 (c16.trans c20.symm)
                                      · exact h23 (c7.trans c22.symm)
                                      · exact h41 (c18.trans c22.symm)
                                    · exact h40 (c18.trans c21.symm)
                                · exact h35 (c15.trans c16.symm)
                              · exact h0 (c0.trans c5.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact h42 (c19.trans c21.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h33 (c12.trans c18.symm)
                                  · exact h40 (c18.trans c21.symm)
                                  · rcases fin3 (col 22) with c22 | c22 | c22
                                    · rcases fin3 (col 20) with c20 | c20 | c20
                                      · exact h44 (c20.trans c22.symm)
                                      · exact h43 (c20.trans c21.symm)
                                      · exact h38 (c16.trans c20.symm)
                                    · exact h23 (c7.trans c22.symm)
                                    · exact h41 (c18.trans c22.symm)
                                · exact h18 (c5.trans c21.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h13 (c4.trans c7.symm)
                        · exact h15 (c4.trans c17.symm)
                    · exact h6 (c1.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · exact h15 (c4.trans c17.symm)
                        · exact h13 (c4.trans c7.symm)
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · exact h19 (c6.trans c8.symm)
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · exact h28 (c9.trans c17.symm)
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · rcases fin3 (col 5) with c5 | c5 | c5
                                  · rcases fin3 (col 15) with c15 | c15 | c15
                                    · exact h17 (c5.trans c15.symm)
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · exact h33 (c12.trans c18.symm)
                                      · exact h36 (c15.trans c18.symm)
                                      · rcases fin3 (col 21) with c21 | c21 | c21
                                        · exact h18 (c5.trans c21.symm)
                                        · rcases fin3 (col 22) with c22 | c22 | c22
                                          · rcases fin3 (col 20) with c20 | c20 | c20
                                            · exact h44 (c20.trans c22.symm)
                                            · exact h43 (c20.trans c21.symm)
                                            · exact h38 (c16.trans c20.symm)
                                          · exact h23 (c7.trans c22.symm)
                                          · exact h41 (c18.trans c22.symm)
                                        · exact h40 (c18.trans c21.symm)
                                    · exact h35 (c15.trans c16.symm)
                                  · exact h0 (c0.trans c5.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h42 (c19.trans c21.symm)
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · exact h33 (c12.trans c18.symm)
                                      · exact h40 (c18.trans c21.symm)
                                      · rcases fin3 (col 22) with c22 | c22 | c22
                                        · rcases fin3 (col 20) with c20 | c20 | c20
                                          · exact h44 (c20.trans c22.symm)
                                          · exact h43 (c20.trans c21.symm)
                                          · exact h38 (c16.trans c20.symm)
                                        · exact h23 (c7.trans c22.symm)
                                        · exact h41 (c18.trans c22.symm)
                                    · exact h18 (c5.trans c21.symm)
                                · exact h10 (c3.trans c9.symm)
                                · exact h5 (c1.trans c3.symm)
                              · exact h8 (c2.trans c6.symm)
                              · exact h4 (c1.trans c2.symm)
                            · exact h14 (c4.trans c9.symm)
                          · exact h12 (c4.trans c6.symm)
                      · exact h22 (c7.trans c17.symm)
                      · exact h7 (c1.trans c17.symm)
                  · exact h21 (c7.trans c12.symm)
                  · exact h32 (c12.trans c16.symm)
                · rcases fin3 (col 22) with c22 | c22 | c22
                  · rcases fin3 (col 20) with c20 | c20 | c20
                    · exact h44 (c20.trans c22.symm)
                    · rcases fin3 (col 21) with c21 | c21 | c21
                      · exact h42 (c19.trans c21.symm)
                      · exact h43 (c20.trans c21.symm)
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · rcases fin3 (col 18) with c18 | c18 | c18
                          · exact h41 (c18.trans c22.symm)
                          · rcases fin3 (col 15) with c15 | c15 | c15
                            · exact h17 (c5.trans c15.symm)
                            · exact h36 (c15.trans c18.symm)
                            · exact h35 (c15.trans c16.symm)
                          · exact h40 (c18.trans c21.symm)
                        · exact h0 (c0.trans c5.symm)
                        · exact h18 (c5.trans c21.symm)
                    · exact h38 (c16.trans c20.symm)
                  · exact h30 (c10.trans c22.symm)
                  · exact h23 (c7.trans c22.symm)
              · exact h3 (c0.trans c23.symm)
              · exact h39 (c16.trans c23.symm)
            · exact h2 (c0.trans c19.symm)
            · exact h37 (c16.trans c19.symm)
          · rcases fin3 (col 5) with c5 | c5 | c5
            · rcases fin3 (col 15) with c15 | c15 | c15
              · exact h17 (c5.trans c15.symm)
              · rcases fin3 (col 6) with c6 | c6 | c6
                · exact h19 (c6.trans c8.symm)
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · exact h13 (c4.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h15 (c4.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · exact h4 (c1.trans c2.symm)
                            · exact h8 (c2.trans c6.symm)
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · exact h5 (c1.trans c3.symm)
                              · exact h10 (c3.trans c9.symm)
                              · rcases fin3 (col 12) with c12 | c12 | c12
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h33 (c12.trans c18.symm)
                                  · exact h36 (c15.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h18 (c5.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h38 (c16.trans c20.symm)
                                      · exact h23 (c7.trans c22.symm)
                                      · exact h41 (c18.trans c22.symm)
                                    · exact h40 (c18.trans c21.symm)
                                · exact h21 (c7.trans c12.symm)
                                · exact h32 (c12.trans c16.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                        · exact h7 (c1.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h41 (c18.trans c22.symm)
                              · exact h36 (c15.trans c18.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact h18 (c5.trans c21.symm)
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h44 (c20.trans c22.symm)
                                  · exact h43 (c20.trans c21.symm)
                                  · exact h38 (c16.trans c20.symm)
                                · exact h40 (c18.trans c21.symm)
                            · exact h30 (c10.trans c22.symm)
                            · exact h23 (c7.trans c22.symm)
                        · exact h7 (c1.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                      · exact h22 (c7.trans c17.symm)
                  · exact h12 (c4.trans c6.symm)
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h6 (c1.trans c7.symm)
                        · exact h7 (c1.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h23 (c7.trans c22.symm)
                            · exact h30 (c10.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · rcases fin3 (col 3) with c3 | c3 | c3
                                  · exact h10 (c3.trans c9.symm)
                                  · rcases fin3 (col 11) with c11 | c11 | c11
                                    · exact h9 (c2.trans c11.symm)
                                    · exact h11 (c3.trans c11.symm)
                                    · rcases fin3 (col 14) with c14 | c14 | c14
                                      · exact h27 (c9.trans c14.symm)
                                      · exact h20 (c6.trans c14.symm)
                                      · exact h31 (c11.trans c14.symm)
                                  · exact h5 (c1.trans c3.symm)
                                · exact h8 (c2.trans c6.symm)
                                · exact h4 (c1.trans c2.symm)
                              · exact h36 (c15.trans c18.symm)
                              · exact h41 (c18.trans c22.symm)
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h15 (c4.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h7 (c1.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · rcases fin3 (col 12) with c12 | c12 | c12
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h33 (c12.trans c18.symm)
                                  · exact h36 (c15.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h18 (c5.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h38 (c16.trans c20.symm)
                                      · exact h23 (c7.trans c22.symm)
                                      · exact h41 (c18.trans c22.symm)
                                    · exact h40 (c18.trans c21.symm)
                                · exact h21 (c7.trans c12.symm)
                                · exact h32 (c12.trans c16.symm)
                              · exact h10 (c3.trans c9.symm)
                              · exact h5 (c1.trans c3.symm)
                            · exact h8 (c2.trans c6.symm)
                            · exact h4 (c1.trans c2.symm)
                          · exact h14 (c4.trans c9.symm)
                      · exact h22 (c7.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                    · exact h13 (c4.trans c7.symm)
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · exact h13 (c4.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h15 (c4.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · exact h4 (c1.trans c2.symm)
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · exact h5 (c1.trans c3.symm)
                              · exact h10 (c3.trans c9.symm)
                              · rcases fin3 (col 11) with c11 | c11 | c11
                                · rcases fin3 (col 14) with c14 | c14 | c14
                                  · exact h31 (c11.trans c14.symm)
                                  · exact h27 (c9.trans c14.symm)
                                  · exact h20 (c6.trans c14.symm)
                                · exact h9 (c2.trans c11.symm)
                                · exact h11 (c3.trans c11.symm)
                            · exact h8 (c2.trans c6.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                        · exact h7 (c1.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h41 (c18.trans c22.symm)
                              · exact h36 (c15.trans c18.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact h18 (c5.trans c21.symm)
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h44 (c20.trans c22.symm)
                                  · exact h43 (c20.trans c21.symm)
                                  · exact h38 (c16.trans c20.symm)
                                · exact h40 (c18.trans c21.symm)
                            · exact h30 (c10.trans c22.symm)
                            · exact h23 (c7.trans c22.symm)
                        · exact h7 (c1.trans c17.symm)
                        · exact h6 (c1.trans c7.symm)
                      · exact h22 (c7.trans c17.symm)
                  · rcases fin3 (col 7) with c7 | c7 | c7
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h22 (c7.trans c17.symm)
                      · exact h15 (c4.trans c17.symm)
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h6 (c1.trans c7.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · exact h23 (c7.trans c22.symm)
                            · exact h30 (c10.trans c22.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · rcases fin3 (col 3) with c3 | c3 | c3
                                  · exact h10 (c3.trans c9.symm)
                                  · exact h5 (c1.trans c3.symm)
                                  · rcases fin3 (col 11) with c11 | c11 | c11
                                    · exact h9 (c2.trans c11.symm)
                                    · rcases fin3 (col 14) with c14 | c14 | c14
                                      · exact h27 (c9.trans c14.symm)
                                      · exact h31 (c11.trans c14.symm)
                                      · exact h20 (c6.trans c14.symm)
                                    · exact h11 (c3.trans c11.symm)
                                · exact h4 (c1.trans c2.symm)
                                · exact h8 (c2.trans c6.symm)
                              · exact h36 (c15.trans c18.symm)
                              · exact h41 (c18.trans c22.symm)
                          · exact h14 (c4.trans c9.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h7 (c1.trans c17.symm)
                    · exact h13 (c4.trans c7.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 1) with c1 | c1 | c1
                        · exact h7 (c1.trans c17.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h28 (c9.trans c17.symm)
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 22) with c22 | c22 | c22
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact h41 (c18.trans c22.symm)
                              · exact h36 (c15.trans c18.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact h18 (c5.trans c21.symm)
                                · rcases fin3 (col 20) with c20 | c20 | c20
                                  · exact h44 (c20.trans c22.symm)
                                  · exact h43 (c20.trans c21.symm)
                                  · exact h38 (c16.trans c20.symm)
                                · exact h40 (c18.trans c21.symm)
                            · exact h30 (c10.trans c22.symm)
                            · exact h23 (c7.trans c22.symm)
                        · exact h6 (c1.trans c7.symm)
                      · exact h15 (c4.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                  · exact h12 (c4.trans c6.symm)
              · exact h35 (c15.trans c16.symm)
            · exact h16 (c5.trans c13.symm)
            · exact h0 (c0.trans c5.symm)
        · exact h34 (c13.trans c16.symm)
      · exact h25 (c8.trans c10.symm)
      · rcases fin3 (col 0) with c0 | c0 | c0
        · rcases fin3 (col 19) with c19 | c19 | c19
          · exact h2 (c0.trans c19.symm)
          · rcases fin3 (col 23) with c23 | c23 | c23
            · exact h3 (c0.trans c23.symm)
            · rcases fin3 (col 7) with c7 | c7 | c7
              · rcases fin3 (col 22) with c22 | c22 | c22
                · exact h23 (c7.trans c22.symm)
                · exact h30 (c10.trans c22.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact h21 (c7.trans c12.symm)
                  · rcases fin3 (col 18) with c18 | c18 | c18
                    · rcases fin3 (col 21) with c21 | c21 | c21
                      · exact h40 (c18.trans c21.symm)
                      · exact h42 (c19.trans c21.symm)
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · exact h0 (c0.trans c5.symm)
                        · rcases fin3 (col 15) with c15 | c15 | c15
                          · exact h36 (c15.trans c18.symm)
                          · exact h17 (c5.trans c15.symm)
                          · exact h35 (c15.trans c16.symm)
                        · exact h18 (c5.trans c21.symm)
                    · exact h33 (c12.trans c18.symm)
                    · exact h41 (c18.trans c22.symm)
                  · exact h32 (c12.trans c16.symm)
              · exact h24 (c7.trans c23.symm)
              · rcases fin3 (col 22) with c22 | c22 | c22
                · rcases fin3 (col 20) with c20 | c20 | c20
                  · exact h44 (c20.trans c22.symm)
                  · rcases fin3 (col 1) with c1 | c1 | c1
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact h7 (c1.trans c17.symm)
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · exact h12 (c4.trans c6.symm)
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · exact h14 (c4.trans c9.symm)
                            · exact h28 (c9.trans c17.symm)
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · exact h4 (c1.trans c2.symm)
                              · exact h8 (c2.trans c6.symm)
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · exact h5 (c1.trans c3.symm)
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · rcases fin3 (col 14) with c14 | c14 | c14
                                    · exact h31 (c11.trans c14.symm)
                                    · exact h20 (c6.trans c14.symm)
                                    · exact h27 (c9.trans c14.symm)
                                  · exact h11 (c3.trans c11.symm)
                                  · exact h9 (c2.trans c11.symm)
                                · exact h10 (c3.trans c9.symm)
                          · exact h19 (c6.trans c8.symm)
                        · exact h15 (c4.trans c17.symm)
                        · exact h13 (c4.trans c7.symm)
                      · exact h22 (c7.trans c17.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 4) with c4 | c4 | c4
                        · exact h15 (c4.trans c17.symm)
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · rcases fin3 (col 9) with c9 | c9 | c9
                            · exact h28 (c9.trans c17.symm)
                            · exact h14 (c4.trans c9.symm)
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · exact h8 (c2.trans c6.symm)
                              · exact h4 (c1.trans c2.symm)
                              · rcases fin3 (col 3) with c3 | c3 | c3
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact h11 (c3.trans c11.symm)
                                  · rcases fin3 (col 14) with c14 | c14 | c14
                                    · exact h20 (c6.trans c14.symm)
                                    · exact h31 (c11.trans c14.symm)
                                    · exact h27 (c9.trans c14.symm)
                                  · exact h9 (c2.trans c11.symm)
                                · exact h5 (c1.trans c3.symm)
                                · exact h10 (c3.trans c9.symm)
                          · exact h12 (c4.trans c6.symm)
                          · exact h19 (c6.trans c8.symm)
                        · exact h13 (c4.trans c7.symm)
                      · exact h7 (c1.trans c17.symm)
                      · exact h22 (c7.trans c17.symm)
                    · exact h6 (c1.trans c7.symm)
                  · exact h38 (c16.trans c20.symm)
                · exact h30 (c10.trans c22.symm)
                · exact h23 (c7.trans c22.symm)
            · exact h39 (c16.trans c23.symm)
          · exact h37 (c16.trans c19.symm)
        · rcases fin3 (col 19) with c19 | c19 | c19
          · rcases fin3 (col 23) with c23 | c23 | c23
            · rcases fin3 (col 7) with c7 | c7 | c7
              · exact h24 (c7.trans c23.symm)
              · rcases fin3 (col 12) with c12 | c12 | c12
                · rcases fin3 (col 1) with c1 | c1 | c1
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact h7 (c1.trans c17.symm)
                    · exact h22 (c7.trans c17.symm)
                    · rcases fin3 (col 4) with c4 | c4 | c4
                      · rcases fin3 (col 6) with c6 | c6 | c6
                        · exact h12 (c4.trans c6.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact h14 (c4.trans c9.symm)
                          · rcases fin3 (col 2) with c2 | c2 | c2
                            · exact h4 (c1.trans c2.symm)
                            · exact h8 (c2.trans c6.symm)
                            · rcases fin3 (col 3) with c3 | c3 | c3
                              · exact h5 (c1.trans c3.symm)
                              · exact h10 (c3.trans c9.symm)
                              · rcases fin3 (col 5) with c5 | c5 | c5
                                · rcases fin3 (col 13) with c13 | c13 | c13
                                  · exact h16 (c5.trans c13.symm)
                                  · rcases fin3 (col 15) with c15 | c15 | c15
                                    · exact h17 (c5.trans c15.symm)
                                    · rcases fin3 (col 18) with c18 | c18 | c18
                                      · exact h33 (c12.trans c18.symm)
                                      · exact h36 (c15.trans c18.symm)
                                      · rcases fin3 (col 21) with c21 | c21 | c21
                                        · exact h18 (c5.trans c21.symm)
                                        · rcases fin3 (col 22) with c22 | c22 | c22
                                          · rcases fin3 (col 20) with c20 | c20 | c20
                                            · exact h44 (c20.trans c22.symm)
                                            · exact h43 (c20.trans c21.symm)
                                            · exact h38 (c16.trans c20.symm)
                                          · exact h23 (c7.trans c22.symm)
                                          · exact h41 (c18.trans c22.symm)
                                        · exact h40 (c18.trans c21.symm)
                                    · exact h35 (c15.trans c16.symm)
                                  · exact h26 (c8.trans c13.symm)
                                · exact h0 (c0.trans c5.symm)
                                · rcases fin3 (col 21) with c21 | c21 | c21
                                  · exact h42 (c19.trans c21.symm)
                                  · rcases fin3 (col 18) with c18 | c18 | c18
                                    · exact h33 (c12.trans c18.symm)
                                    · exact h40 (c18.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h38 (c16.trans c20.symm)
                                      · exact h23 (c7.trans c22.symm)
                                      · exact h41 (c18.trans c22.symm)
                                  · exact h18 (c5.trans c21.symm)
                          · exact h28 (c9.trans c17.symm)
                        · exact h19 (c6.trans c8.symm)
                      · exact h13 (c4.trans c7.symm)
                      · exact h15 (c4.trans c17.symm)
                  · exact h6 (c1.trans c7.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 4) with c4 | c4 | c4
                      · exact h15 (c4.trans c17.symm)
                      · exact h13 (c4.trans c7.symm)
                      · rcases fin3 (col 9) with c9 | c9 | c9
                        · exact h28 (c9.trans c17.symm)
                        · rcases fin3 (col 3) with c3 | c3 | c3
                          · rcases fin3 (col 5) with c5 | c5 | c5
                            · rcases fin3 (col 13) with c13 | c13 | c13
                              · exact h16 (c5.trans c13.symm)
                              · rcases fin3 (col 15) with c15 | c15 | c15
                                · exact h17 (c5.trans c15.symm)
                                · rcases fin3 (col 18) with c18 | c18 | c18
                                  · exact h33 (c12.trans c18.symm)
                                  · exact h36 (c15.trans c18.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact h18 (c5.trans c21.symm)
                                    · rcases fin3 (col 22) with c22 | c22 | c22
                                      · rcases fin3 (col 20) with c20 | c20 | c20
                                        · exact h44 (c20.trans c22.symm)
                                        · exact h43 (c20.trans c21.symm)
                                        · exact h38 (c16.trans c20.symm)
                                      · exact h23 (c7.trans c22.symm)
                                      · exact h41 (c18.trans c22.symm)
                                    · exact h40 (c18.trans c21.symm)
                                · exact h35 (c15.trans c16.symm)
                              · exact h26 (c8.trans c13.symm)
                            · exact h0 (c0.trans c5.symm)
                            · rcases fin3 (col 21) with c21 | c21 | c21
                              · exact h42 (c19.trans c21.symm)
                              · rcases fin3 (col 18) with c18 | c18 | c18
                                · exact h33 (c12.trans c18.symm)
                                · exact h40 (c18.trans c21.symm)
                                · rcases fin3 (col 22) with c22 | c22 | c22
                                  · rcases fin3 (col 20) with c20 | c20 | c20
                                    · exact h44 (c20.trans c22.symm)
                                    · exact h43 (c20.trans c21.symm)
                                    · exact h38 (c16.trans c20.symm)
                                  · exact h23 (c7.trans c22.symm)
                                  · exact h41 (c18.trans c22.symm)
                              · exact h18 (c5.trans c21.symm)
                          · exact h10 (c3.trans c9.symm)
                          · exact h5 (c1.trans c3.symm)
                        · exact h14 (c4.trans c9.symm)
                    · exact h22 (c7.trans c17.symm)
                    · exact h7 (c1.trans c17.symm)
                · exact h21 (c7.trans c12.symm)
                · exact h32 (c12.trans c16.symm)
              · rcases fin3 (col 22) with c22 | c22 | c22
                · rcases fin3 (col 20) with c20 | c20 | c20
                  · exact h44 (c20.trans c22.symm)
                  · rcases fin3 (col 21) with c21 | c21 | c21
                    · exact h42 (c19.trans c21.symm)
                    · exact h43 (c20.trans c21.symm)
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · rcases fin3 (col 18) with c18 | c18 | c18
                        · exact h41 (c18.trans c22.symm)
                        · rcases fin3 (col 15) with c15 | c15 | c15
                          · exact h17 (c5.trans c15.symm)
                          · exact h36 (c15.trans c18.symm)
                          · exact h35 (c15.trans c16.symm)
                        · exact h40 (c18.trans c21.symm)
                      · exact h0 (c0.trans c5.symm)
                      · exact h18 (c5.trans c21.symm)
                  · exact h38 (c16.trans c20.symm)
                · exact h30 (c10.trans c22.symm)
                · exact h23 (c7.trans c22.symm)
            · exact h3 (c0.trans c23.symm)
            · exact h39 (c16.trans c23.symm)
          · exact h2 (c0.trans c19.symm)
          · exact h37 (c16.trans c19.symm)
        · exact h1 (c0.trans c8.symm)
    · exact h29 (c10.trans c16.symm)
