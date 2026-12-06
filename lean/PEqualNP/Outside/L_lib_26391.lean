import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26391 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 6), (1, 7), (1, 8), (2, 9), (2, 10), (2, 11), (3, 12), (3, 13), (4, 14), (4, 15), (5, 16), (5, 17), (6, 16), (6, 18), (7, 19), (7, 20), (7, 21), (8, 19), (8, 22), (8, 23), (8, 24), (9, 21), (9, 25), (10, 11), (10, 20), (10, 22), (11, 22), (11, 25), (12, 15), (12, 20), (12, 23), (13, 15), (13, 18), (13, 25), (14, 17), (14, 26), (15, 22), (15, 24), (16, 24), (16, 27), (17, 21), (17, 23), (17, 26), (18, 19), (18, 21), (18, 27), (20, 21), (20, 26), (22, 26), (23, 25), (23, 27)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have e_0_1 : col 0 ≠ col 1 := hcol (0, 1) (by simp)
  have e_0_2 : col 0 ≠ col 2 := hcol (0, 2) (by simp)
  have e_0_3 : col 0 ≠ col 3 := hcol (0, 3) (by simp)
  have e_0_4 : col 0 ≠ col 4 := hcol (0, 4) (by simp)
  have e_0_5 : col 0 ≠ col 5 := hcol (0, 5) (by simp)
  have e_1_3 : col 1 ≠ col 3 := hcol (1, 3) (by simp)
  have e_1_6 : col 1 ≠ col 6 := hcol (1, 6) (by simp)
  have e_1_7 : col 1 ≠ col 7 := hcol (1, 7) (by simp)
  have e_1_8 : col 1 ≠ col 8 := hcol (1, 8) (by simp)
  have e_2_9 : col 2 ≠ col 9 := hcol (2, 9) (by simp)
  have e_2_10 : col 2 ≠ col 10 := hcol (2, 10) (by simp)
  have e_2_11 : col 2 ≠ col 11 := hcol (2, 11) (by simp)
  have e_3_12 : col 3 ≠ col 12 := hcol (3, 12) (by simp)
  have e_3_13 : col 3 ≠ col 13 := hcol (3, 13) (by simp)
  have e_4_14 : col 4 ≠ col 14 := hcol (4, 14) (by simp)
  have e_4_15 : col 4 ≠ col 15 := hcol (4, 15) (by simp)
  have e_5_16 : col 5 ≠ col 16 := hcol (5, 16) (by simp)
  have e_5_17 : col 5 ≠ col 17 := hcol (5, 17) (by simp)
  have e_6_16 : col 6 ≠ col 16 := hcol (6, 16) (by simp)
  have e_6_18 : col 6 ≠ col 18 := hcol (6, 18) (by simp)
  have e_7_19 : col 7 ≠ col 19 := hcol (7, 19) (by simp)
  have e_7_20 : col 7 ≠ col 20 := hcol (7, 20) (by simp)
  have e_7_21 : col 7 ≠ col 21 := hcol (7, 21) (by simp)
  have e_8_19 : col 8 ≠ col 19 := hcol (8, 19) (by simp)
  have e_8_22 : col 8 ≠ col 22 := hcol (8, 22) (by simp)
  have e_8_23 : col 8 ≠ col 23 := hcol (8, 23) (by simp)
  have e_8_24 : col 8 ≠ col 24 := hcol (8, 24) (by simp)
  have e_9_21 : col 9 ≠ col 21 := hcol (9, 21) (by simp)
  have e_9_25 : col 9 ≠ col 25 := hcol (9, 25) (by simp)
  have e_10_11 : col 10 ≠ col 11 := hcol (10, 11) (by simp)
  have e_10_20 : col 10 ≠ col 20 := hcol (10, 20) (by simp)
  have e_10_22 : col 10 ≠ col 22 := hcol (10, 22) (by simp)
  have e_11_22 : col 11 ≠ col 22 := hcol (11, 22) (by simp)
  have e_11_25 : col 11 ≠ col 25 := hcol (11, 25) (by simp)
  have e_12_15 : col 12 ≠ col 15 := hcol (12, 15) (by simp)
  have e_12_20 : col 12 ≠ col 20 := hcol (12, 20) (by simp)
  have e_12_23 : col 12 ≠ col 23 := hcol (12, 23) (by simp)
  have e_13_15 : col 13 ≠ col 15 := hcol (13, 15) (by simp)
  have e_13_18 : col 13 ≠ col 18 := hcol (13, 18) (by simp)
  have e_13_25 : col 13 ≠ col 25 := hcol (13, 25) (by simp)
  have e_14_17 : col 14 ≠ col 17 := hcol (14, 17) (by simp)
  have e_14_26 : col 14 ≠ col 26 := hcol (14, 26) (by simp)
  have e_15_22 : col 15 ≠ col 22 := hcol (15, 22) (by simp)
  have e_15_24 : col 15 ≠ col 24 := hcol (15, 24) (by simp)
  have e_16_24 : col 16 ≠ col 24 := hcol (16, 24) (by simp)
  have e_16_27 : col 16 ≠ col 27 := hcol (16, 27) (by simp)
  have e_17_21 : col 17 ≠ col 21 := hcol (17, 21) (by simp)
  have e_17_23 : col 17 ≠ col 23 := hcol (17, 23) (by simp)
  have e_17_26 : col 17 ≠ col 26 := hcol (17, 26) (by simp)
  have e_18_19 : col 18 ≠ col 19 := hcol (18, 19) (by simp)
  have e_18_21 : col 18 ≠ col 21 := hcol (18, 21) (by simp)
  have e_18_27 : col 18 ≠ col 27 := hcol (18, 27) (by simp)
  have e_20_21 : col 20 ≠ col 21 := hcol (20, 21) (by simp)
  have e_20_26 : col 20 ≠ col 26 := hcol (20, 26) (by simp)
  have e_22_26 : col 22 ≠ col 26 := hcol (22, 26) (by simp)
  have e_23_25 : col 23 ≠ col 25 := hcol (23, 25) (by simp)
  have e_23_27 : col 23 ≠ col 27 := hcol (23, 27) (by simp)
  rcases fin3 (col 0) with c0 | c0 | c0
  · rcases fin3 (col 1) with c1 | c1 | c1
    · exact e_0_1 (c0.trans c1.symm)
    · rcases fin3 (col 3) with c3 | c3 | c3
      · exact e_0_3 (c0.trans c3.symm)
      · exact e_1_3 (c1.trans c3.symm)
      · rcases fin3 (col 8) with c8 | c8 | c8
        · rcases fin3 (col 22) with c22 | c22 | c22
          · exact e_8_22 (c8.trans c22.symm)
          · rcases fin3 (col 15) with c15 | c15 | c15
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_12_15 (c12.trans c15.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_8_23 (c8.trans c23.symm)
                · exact e_12_23 (c12.trans c23.symm)
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · exact e_13_15 (c13.trans c15.symm)
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · exact e_11_25 (c11.trans c25.symm)
                      · exact e_11_22 (c11.trans c22.symm)
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · exact e_0_2 (c0.trans c2.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact e_9_25 (c9.trans c25.symm)
                          · exact e_2_9 (c2.trans c9.symm)
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · exact e_10_20 (c10.trans c20.symm)
                              · exact e_12_20 (c12.trans c20.symm)
                              · rcases fin3 (col 7) with c7 | c7 | c7
                                · rcases fin3 (col 21) with c21 | c21 | c21
                                  · exact e_7_21 (c7.trans c21.symm)
                                  · rcases fin3 (col 17) with c17 | c17 | c17
                                    · rcases fin3 (col 26) with c26 | c26 | c26
                                      · exact e_17_26 (c17.trans c26.symm)
                                      · exact e_22_26 (c22.trans c26.symm)
                                      · exact e_20_26 (c20.trans c26.symm)
                                    · exact e_17_21 (c17.trans c21.symm)
                                    · exact e_17_23 (c17.trans c23.symm)
                                  · exact e_9_21 (c9.trans c21.symm)
                                · exact e_1_7 (c1.trans c7.symm)
                                · exact e_7_20 (c7.trans c20.symm)
                            · exact e_2_10 (c2.trans c10.symm)
                            · exact e_10_11 (c10.trans c11.symm)
                        · exact e_2_11 (c2.trans c11.symm)
                    · exact e_13_25 (c13.trans c25.symm)
                    · exact e_23_25 (c23.trans c25.symm)
                  · exact e_3_13 (c3.trans c13.symm)
              · exact e_3_12 (c3.trans c12.symm)
            · exact e_15_22 (c15.trans c22.symm)
            · rcases fin3 (col 4) with c4 | c4 | c4
              · exact e_0_4 (c0.trans c4.symm)
              · rcases fin3 (col 24) with c24 | c24 | c24
                · exact e_8_24 (c8.trans c24.symm)
                · rcases fin3 (col 23) with c23 | c23 | c23
                  · exact e_8_23 (c8.trans c23.symm)
                  · rcases fin3 (col 12) with c12 | c12 | c12
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · exact e_17_26 (c17.trans c26.symm)
                        · exact e_22_26 (c22.trans c26.symm)
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · exact e_14_17 (c14.trans c17.symm)
                          · exact e_4_14 (c4.trans c14.symm)
                          · exact e_14_26 (c14.trans c26.symm)
                      · exact e_17_23 (c17.trans c23.symm)
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · exact e_14_26 (c14.trans c26.symm)
                          · exact e_4_14 (c4.trans c14.symm)
                          · exact e_14_17 (c14.trans c17.symm)
                        · exact e_22_26 (c22.trans c26.symm)
                        · exact e_17_26 (c17.trans c26.symm)
                    · exact e_12_23 (c12.trans c23.symm)
                    · exact e_3_12 (c3.trans c12.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_17_26 (c17.trans c26.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_14_17 (c14.trans c17.symm)
                        · exact e_4_14 (c4.trans c14.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · exact e_0_5 (c0.trans c5.symm)
                      · exact e_5_17 (c5.trans c17.symm)
                      · rcases fin3 (col 16) with c16 | c16 | c16
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · exact e_6_16 (c6.trans c16.symm)
                          · exact e_1_6 (c1.trans c6.symm)
                          · rcases fin3 (col 27) with c27 | c27 | c27
                            · exact e_16_27 (c16.trans c27.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact e_18_21 (c18.trans c21.symm)
                                · exact e_17_21 (c17.trans c21.symm)
                                · rcases fin3 (col 7) with c7 | c7 | c7
                                  · rcases fin3 (col 20) with c20 | c20 | c20
                                    · exact e_7_20 (c7.trans c20.symm)
                                    · rcases fin3 (col 13) with c13 | c13 | c13
                                      · exact e_13_18 (c13.trans c18.symm)
                                      · rcases fin3 (col 25) with c25 | c25 | c25
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · exact e_11_25 (c11.trans c25.symm)
                                          · exact e_11_22 (c11.trans c22.symm)
                                          · rcases fin3 (col 2) with c2 | c2 | c2
                                            · exact e_0_2 (c0.trans c2.symm)
                                            · rcases fin3 (col 9) with c9 | c9 | c9
                                              · exact e_9_25 (c9.trans c25.symm)
                                              · exact e_2_9 (c2.trans c9.symm)
                                              · exact e_9_21 (c9.trans c21.symm)
                                            · exact e_2_11 (c2.trans c11.symm)
                                        · exact e_13_25 (c13.trans c25.symm)
                                        · exact e_23_25 (c23.trans c25.symm)
                                      · exact e_3_13 (c3.trans c13.symm)
                                    · exact e_20_21 (c20.trans c21.symm)
                                  · exact e_1_7 (c1.trans c7.symm)
                                  · exact e_7_21 (c7.trans c21.symm)
                              · exact e_18_27 (c18.trans c27.symm)
                              · exact e_6_18 (c6.trans c18.symm)
                            · exact e_23_27 (c23.trans c27.symm)
                        · exact e_16_24 (c16.trans c24.symm)
                        · exact e_5_16 (c5.trans c16.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                · exact e_15_24 (c15.trans c24.symm)
              · exact e_4_15 (c4.trans c15.symm)
          · rcases fin3 (col 15) with c15 | c15 | c15
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_12_15 (c12.trans c15.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_8_23 (c8.trans c23.symm)
                · exact e_12_23 (c12.trans c23.symm)
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · exact e_13_15 (c13.trans c15.symm)
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · exact e_11_25 (c11.trans c25.symm)
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · exact e_0_2 (c0.trans c2.symm)
                        · exact e_2_11 (c2.trans c11.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact e_9_25 (c9.trans c25.symm)
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · exact e_10_20 (c10.trans c20.symm)
                              · exact e_12_20 (c12.trans c20.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · rcases fin3 (col 7) with c7 | c7 | c7
                                  · exact e_7_21 (c7.trans c21.symm)
                                  · exact e_1_7 (c1.trans c7.symm)
                                  · exact e_7_20 (c7.trans c20.symm)
                                · exact e_9_21 (c9.trans c21.symm)
                                · exact e_20_21 (c20.trans c21.symm)
                            · exact e_10_11 (c10.trans c11.symm)
                            · exact e_2_10 (c2.trans c10.symm)
                          · exact e_2_9 (c2.trans c9.symm)
                      · exact e_11_22 (c11.trans c22.symm)
                    · exact e_13_25 (c13.trans c25.symm)
                    · exact e_23_25 (c23.trans c25.symm)
                  · exact e_3_13 (c3.trans c13.symm)
              · exact e_3_12 (c3.trans c12.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · rcases fin3 (col 13) with c13 | c13 | c13
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · exact e_0_4 (c0.trans c4.symm)
                  · exact e_4_15 (c4.trans c15.symm)
                  · rcases fin3 (col 24) with c24 | c24 | c24
                    · exact e_8_24 (c8.trans c24.symm)
                    · exact e_15_24 (c15.trans c24.symm)
                    · rcases fin3 (col 18) with c18 | c18 | c18
                      · exact e_13_18 (c13.trans c18.symm)
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · exact e_8_19 (c8.trans c19.symm)
                        · exact e_18_19 (c18.trans c19.symm)
                        · rcases fin3 (col 7) with c7 | c7 | c7
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · exact e_7_21 (c7.trans c21.symm)
                            · exact e_18_21 (c18.trans c21.symm)
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · exact e_7_20 (c7.trans c20.symm)
                              · rcases fin3 (col 10) with c10 | c10 | c10
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact e_10_11 (c10.trans c11.symm)
                                  · rcases fin3 (col 25) with c25 | c25 | c25
                                    · exact e_13_25 (c13.trans c25.symm)
                                    · exact e_11_25 (c11.trans c25.symm)
                                    · rcases fin3 (col 23) with c23 | c23 | c23
                                      · exact e_8_23 (c8.trans c23.symm)
                                      · rcases fin3 (col 17) with c17 | c17 | c17
                                        · rcases fin3 (col 26) with c26 | c26 | c26
                                          · exact e_17_26 (c17.trans c26.symm)
                                          · exact e_20_26 (c20.trans c26.symm)
                                          · exact e_22_26 (c22.trans c26.symm)
                                        · exact e_17_23 (c17.trans c23.symm)
                                        · exact e_17_21 (c17.trans c21.symm)
                                      · exact e_23_25 (c23.trans c25.symm)
                                  · exact e_11_22 (c11.trans c22.symm)
                                · exact e_10_20 (c10.trans c20.symm)
                                · exact e_10_22 (c10.trans c22.symm)
                              · exact e_20_21 (c20.trans c21.symm)
                          · exact e_1_7 (c1.trans c7.symm)
                          · exact e_7_19 (c7.trans c19.symm)
                      · rcases fin3 (col 6) with c6 | c6 | c6
                        · rcases fin3 (col 16) with c16 | c16 | c16
                          · exact e_6_16 (c6.trans c16.symm)
                          · rcases fin3 (col 5) with c5 | c5 | c5
                            · exact e_0_5 (c0.trans c5.symm)
                            · exact e_5_16 (c5.trans c16.symm)
                            · rcases fin3 (col 19) with c19 | c19 | c19
                              · exact e_8_19 (c8.trans c19.symm)
                              · rcases fin3 (col 27) with c27 | c27 | c27
                                · rcases fin3 (col 17) with c17 | c17 | c17
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact e_17_21 (c17.trans c21.symm)
                                    · rcases fin3 (col 20) with c20 | c20 | c20
                                      · exact e_12_20 (c12.trans c20.symm)
                                      · exact e_20_21 (c20.trans c21.symm)
                                      · rcases fin3 (col 14) with c14 | c14 | c14
                                        · exact e_14_17 (c14.trans c17.symm)
                                        · rcases fin3 (col 26) with c26 | c26 | c26
                                          · exact e_17_26 (c17.trans c26.symm)
                                          · exact e_14_26 (c14.trans c26.symm)
                                          · exact e_20_26 (c20.trans c26.symm)
                                        · exact e_4_14 (c4.trans c14.symm)
                                    · exact e_18_21 (c18.trans c21.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · rcases fin3 (col 26) with c26 | c26 | c26
                                      · rcases fin3 (col 14) with c14 | c14 | c14
                                        · exact e_14_26 (c14.trans c26.symm)
                                        · exact e_14_17 (c14.trans c17.symm)
                                        · exact e_4_14 (c4.trans c14.symm)
                                      · exact e_17_26 (c17.trans c26.symm)
                                      · exact e_22_26 (c22.trans c26.symm)
                                    · exact e_17_21 (c17.trans c21.symm)
                                    · exact e_18_21 (c18.trans c21.symm)
                                  · exact e_5_17 (c5.trans c17.symm)
                                · exact e_16_27 (c16.trans c27.symm)
                                · exact e_18_27 (c18.trans c27.symm)
                              · exact e_18_19 (c18.trans c19.symm)
                          · exact e_16_24 (c16.trans c24.symm)
                        · exact e_1_6 (c1.trans c6.symm)
                        · exact e_6_18 (c6.trans c18.symm)
                · exact e_13_15 (c13.trans c15.symm)
                · exact e_3_13 (c3.trans c13.symm)
              · exact e_12_15 (c12.trans c15.symm)
              · exact e_3_12 (c3.trans c12.symm)
            · exact e_15_22 (c15.trans c22.symm)
        · exact e_1_8 (c1.trans c8.symm)
        · rcases fin3 (col 22) with c22 | c22 | c22
          · rcases fin3 (col 15) with c15 | c15 | c15
            · exact e_15_22 (c15.trans c22.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_12_23 (c12.trans c23.symm)
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · exact e_13_25 (c13.trans c25.symm)
                    · exact e_23_25 (c23.trans c25.symm)
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · exact e_11_22 (c11.trans c22.symm)
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · exact e_0_2 (c0.trans c2.symm)
                        · exact e_2_11 (c2.trans c11.symm)
                        · rcases fin3 (col 10) with c10 | c10 | c10
                          · exact e_10_22 (c10.trans c22.symm)
                          · exact e_10_11 (c10.trans c11.symm)
                          · exact e_2_10 (c2.trans c10.symm)
                      · exact e_11_25 (c11.trans c25.symm)
                  · exact e_13_15 (c13.trans c15.symm)
                  · exact e_3_13 (c3.trans c13.symm)
                · exact e_8_23 (c8.trans c23.symm)
              · exact e_12_15 (c12.trans c15.symm)
              · exact e_3_12 (c3.trans c12.symm)
            · rcases fin3 (col 4) with c4 | c4 | c4
              · exact e_0_4 (c0.trans c4.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact e_12_23 (c12.trans c23.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_22_26 (c22.trans c26.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · exact e_20_21 (c20.trans c21.symm)
                          · exact e_17_21 (c17.trans c21.symm)
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_7_20 (c7.trans c20.symm)
                            · exact e_1_7 (c1.trans c7.symm)
                            · exact e_7_21 (c7.trans c21.symm)
                        · exact e_12_20 (c12.trans c20.symm)
                        · exact e_20_26 (c20.trans c26.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_22_26 (c22.trans c26.symm)
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · exact e_0_5 (c0.trans c5.symm)
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · exact e_7_21 (c7.trans c21.symm)
                              · exact e_1_7 (c1.trans c7.symm)
                              · rcases fin3 (col 20) with c20 | c20 | c20
                                · exact e_20_21 (c20.trans c21.symm)
                                · exact e_12_20 (c12.trans c20.symm)
                                · exact e_7_20 (c7.trans c20.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · rcases fin3 (col 6) with c6 | c6 | c6
                                · exact e_6_18 (c6.trans c18.symm)
                                · exact e_1_6 (c1.trans c6.symm)
                                · rcases fin3 (col 16) with c16 | c16 | c16
                                  · rcases fin3 (col 13) with c13 | c13 | c13
                                    · exact e_13_18 (c13.trans c18.symm)
                                    · rcases fin3 (col 25) with c25 | c25 | c25
                                      · exact e_23_25 (c23.trans c25.symm)
                                      · exact e_13_25 (c13.trans c25.symm)
                                      · rcases fin3 (col 11) with c11 | c11 | c11
                                        · exact e_11_22 (c11.trans c22.symm)
                                        · rcases fin3 (col 2) with c2 | c2 | c2
                                          · exact e_0_2 (c0.trans c2.symm)
                                          · exact e_2_11 (c2.trans c11.symm)
                                          · rcases fin3 (col 10) with c10 | c10 | c10
                                            · exact e_10_22 (c10.trans c22.symm)
                                            · exact e_10_11 (c10.trans c11.symm)
                                            · exact e_2_10 (c2.trans c10.symm)
                                        · exact e_11_25 (c11.trans c25.symm)
                                    · exact e_3_13 (c3.trans c13.symm)
                                  · exact e_5_16 (c5.trans c16.symm)
                                  · exact e_6_16 (c6.trans c16.symm)
                              · exact e_18_21 (c18.trans c21.symm)
                              · rcases fin3 (col 6) with c6 | c6 | c6
                                · rcases fin3 (col 16) with c16 | c16 | c16
                                  · exact e_6_16 (c6.trans c16.symm)
                                  · exact e_5_16 (c5.trans c16.symm)
                                  · rcases fin3 (col 27) with c27 | c27 | c27
                                    · exact e_23_27 (c23.trans c27.symm)
                                    · rcases fin3 (col 2) with c2 | c2 | c2
                                      · exact e_0_2 (c0.trans c2.symm)
                                      · rcases fin3 (col 10) with c10 | c10 | c10
                                        · exact e_10_22 (c10.trans c22.symm)
                                        · exact e_2_10 (c2.trans c10.symm)
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · exact e_11_22 (c11.trans c22.symm)
                                          · exact e_2_11 (c2.trans c11.symm)
                                          · exact e_10_11 (c10.trans c11.symm)
                                      · rcases fin3 (col 10) with c10 | c10 | c10
                                        · exact e_10_22 (c10.trans c22.symm)
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · exact e_11_22 (c11.trans c22.symm)
                                          · exact e_10_11 (c10.trans c11.symm)
                                          · exact e_2_11 (c2.trans c11.symm)
                                        · exact e_2_10 (c2.trans c10.symm)
                                    · exact e_16_27 (c16.trans c27.symm)
                                · exact e_1_6 (c1.trans c6.symm)
                                · exact e_6_18 (c6.trans c18.symm)
                            · exact e_17_21 (c17.trans c21.symm)
                          · exact e_4_14 (c4.trans c14.symm)
                          · exact e_14_17 (c14.trans c17.symm)
                        · exact e_5_17 (c5.trans c17.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                  · exact e_3_12 (c3.trans c12.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 14) with c14 | c14 | c14
                      · exact e_14_17 (c14.trans c17.symm)
                      · exact e_4_14 (c4.trans c14.symm)
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · exact e_17_26 (c17.trans c26.symm)
                        · rcases fin3 (col 20) with c20 | c20 | c20
                          · exact e_12_20 (c12.trans c20.symm)
                          · exact e_20_26 (c20.trans c26.symm)
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · exact e_17_21 (c17.trans c21.symm)
                            · rcases fin3 (col 10) with c10 | c10 | c10
                              · exact e_10_22 (c10.trans c22.symm)
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · exact e_0_2 (c0.trans c2.symm)
                                · exact e_2_10 (c2.trans c10.symm)
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact e_11_22 (c11.trans c22.symm)
                                  · exact e_10_11 (c10.trans c11.symm)
                                  · exact e_2_11 (c2.trans c11.symm)
                              · exact e_10_20 (c10.trans c20.symm)
                            · exact e_20_21 (c20.trans c21.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_22_26 (c22.trans c26.symm)
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · exact e_12_20 (c12.trans c20.symm)
                        · exact e_20_26 (c20.trans c26.symm)
                        · rcases fin3 (col 7) with c7 | c7 | c7
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · exact e_10_22 (c10.trans c22.symm)
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · exact e_0_2 (c0.trans c2.symm)
                              · exact e_2_10 (c2.trans c10.symm)
                              · rcases fin3 (col 11) with c11 | c11 | c11
                                · exact e_11_22 (c11.trans c22.symm)
                                · exact e_10_11 (c10.trans c11.symm)
                                · exact e_2_11 (c2.trans c11.symm)
                            · exact e_10_20 (c10.trans c20.symm)
                          · exact e_1_7 (c1.trans c7.symm)
                          · exact e_7_20 (c7.trans c20.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                  · exact e_12_23 (c12.trans c23.symm)
                  · exact e_3_12 (c3.trans c12.symm)
                · exact e_8_23 (c8.trans c23.symm)
              · exact e_4_15 (c4.trans c15.symm)
          · rcases fin3 (col 15) with c15 | c15 | c15
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_12_15 (c12.trans c15.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · exact e_13_15 (c13.trans c15.symm)
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · exact e_23_25 (c23.trans c25.symm)
                    · exact e_13_25 (c13.trans c25.symm)
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · rcases fin3 (col 10) with c10 | c10 | c10
                        · exact e_10_11 (c10.trans c11.symm)
                        · exact e_10_22 (c10.trans c22.symm)
                        · rcases fin3 (col 20) with c20 | c20 | c20
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_7_20 (c7.trans c20.symm)
                            · exact e_1_7 (c1.trans c7.symm)
                            · rcases fin3 (col 21) with c21 | c21 | c21
                              · exact e_20_21 (c20.trans c21.symm)
                              · rcases fin3 (col 17) with c17 | c17 | c17
                                · exact e_17_23 (c17.trans c23.symm)
                                · exact e_17_21 (c17.trans c21.symm)
                                · rcases fin3 (col 26) with c26 | c26 | c26
                                  · exact e_20_26 (c20.trans c26.symm)
                                  · exact e_22_26 (c22.trans c26.symm)
                                  · exact e_17_26 (c17.trans c26.symm)
                              · exact e_7_21 (c7.trans c21.symm)
                          · exact e_12_20 (c12.trans c20.symm)
                          · exact e_10_20 (c10.trans c20.symm)
                      · exact e_11_22 (c11.trans c22.symm)
                      · exact e_11_25 (c11.trans c25.symm)
                  · exact e_3_13 (c3.trans c13.symm)
                · exact e_12_23 (c12.trans c23.symm)
                · exact e_8_23 (c8.trans c23.symm)
              · exact e_3_12 (c3.trans c12.symm)
            · exact e_15_22 (c15.trans c22.symm)
            · rcases fin3 (col 4) with c4 | c4 | c4
              · exact e_0_4 (c0.trans c4.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact e_12_23 (c12.trans c23.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · exact e_0_5 (c0.trans c5.symm)
                      · exact e_5_17 (c5.trans c17.symm)
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · exact e_20_21 (c20.trans c21.symm)
                          · exact e_17_21 (c17.trans c21.symm)
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_7_20 (c7.trans c20.symm)
                            · exact e_1_7 (c1.trans c7.symm)
                            · exact e_7_21 (c7.trans c21.symm)
                        · exact e_12_20 (c12.trans c20.symm)
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_7_21 (c7.trans c21.symm)
                            · exact e_1_7 (c1.trans c7.symm)
                            · exact e_7_20 (c7.trans c20.symm)
                          · exact e_17_21 (c17.trans c21.symm)
                          · exact e_20_21 (c20.trans c21.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_4_14 (c4.trans c14.symm)
                        · exact e_14_17 (c14.trans c17.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                  · exact e_3_12 (c3.trans c12.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_17_26 (c17.trans c26.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_14_17 (c14.trans c17.symm)
                        · exact e_4_14 (c4.trans c14.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_4_14 (c4.trans c14.symm)
                        · exact e_14_17 (c14.trans c17.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                  · exact e_12_23 (c12.trans c23.symm)
                  · exact e_3_12 (c3.trans c12.symm)
                · exact e_8_23 (c8.trans c23.symm)
              · exact e_4_15 (c4.trans c15.symm)
          · exact e_8_22 (c8.trans c22.symm)
    · rcases fin3 (col 3) with c3 | c3 | c3
      · exact e_0_3 (c0.trans c3.symm)
      · rcases fin3 (col 8) with c8 | c8 | c8
        · rcases fin3 (col 22) with c22 | c22 | c22
          · exact e_8_22 (c8.trans c22.symm)
          · rcases fin3 (col 15) with c15 | c15 | c15
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_12_15 (c12.trans c15.symm)
              · exact e_3_12 (c3.trans c12.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_8_23 (c8.trans c23.symm)
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · exact e_13_15 (c13.trans c15.symm)
                  · exact e_3_13 (c3.trans c13.symm)
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · exact e_11_25 (c11.trans c25.symm)
                      · exact e_11_22 (c11.trans c22.symm)
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · exact e_0_2 (c0.trans c2.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact e_9_25 (c9.trans c25.symm)
                          · exact e_2_9 (c2.trans c9.symm)
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · exact e_10_20 (c10.trans c20.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · rcases fin3 (col 7) with c7 | c7 | c7
                                  · exact e_7_21 (c7.trans c21.symm)
                                  · exact e_7_20 (c7.trans c20.symm)
                                  · exact e_1_7 (c1.trans c7.symm)
                                · exact e_20_21 (c20.trans c21.symm)
                                · exact e_9_21 (c9.trans c21.symm)
                              · exact e_12_20 (c12.trans c20.symm)
                            · exact e_2_10 (c2.trans c10.symm)
                            · exact e_10_11 (c10.trans c11.symm)
                        · exact e_2_11 (c2.trans c11.symm)
                    · exact e_23_25 (c23.trans c25.symm)
                    · exact e_13_25 (c13.trans c25.symm)
                · exact e_12_23 (c12.trans c23.symm)
            · exact e_15_22 (c15.trans c22.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · rcases fin3 (col 13) with c13 | c13 | c13
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · exact e_0_4 (c0.trans c4.symm)
                  · rcases fin3 (col 24) with c24 | c24 | c24
                    · exact e_8_24 (c8.trans c24.symm)
                    · rcases fin3 (col 18) with c18 | c18 | c18
                      · exact e_13_18 (c13.trans c18.symm)
                      · rcases fin3 (col 6) with c6 | c6 | c6
                        · rcases fin3 (col 16) with c16 | c16 | c16
                          · exact e_6_16 (c6.trans c16.symm)
                          · exact e_16_24 (c16.trans c24.symm)
                          · rcases fin3 (col 5) with c5 | c5 | c5
                            · exact e_0_5 (c0.trans c5.symm)
                            · rcases fin3 (col 19) with c19 | c19 | c19
                              · exact e_8_19 (c8.trans c19.symm)
                              · exact e_18_19 (c18.trans c19.symm)
                              · rcases fin3 (col 27) with c27 | c27 | c27
                                · rcases fin3 (col 17) with c17 | c17 | c17
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact e_17_21 (c17.trans c21.symm)
                                    · exact e_18_21 (c18.trans c21.symm)
                                    · rcases fin3 (col 20) with c20 | c20 | c20
                                      · exact e_12_20 (c12.trans c20.symm)
                                      · rcases fin3 (col 14) with c14 | c14 | c14
                                        · exact e_14_17 (c14.trans c17.symm)
                                        · exact e_4_14 (c4.trans c14.symm)
                                        · rcases fin3 (col 26) with c26 | c26 | c26
                                          · exact e_17_26 (c17.trans c26.symm)
                                          · exact e_20_26 (c20.trans c26.symm)
                                          · exact e_14_26 (c14.trans c26.symm)
                                      · exact e_20_21 (c20.trans c21.symm)
                                  · exact e_5_17 (c5.trans c17.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · rcases fin3 (col 26) with c26 | c26 | c26
                                      · rcases fin3 (col 14) with c14 | c14 | c14
                                        · exact e_14_26 (c14.trans c26.symm)
                                        · exact e_4_14 (c4.trans c14.symm)
                                        · exact e_14_17 (c14.trans c17.symm)
                                      · exact e_22_26 (c22.trans c26.symm)
                                      · exact e_17_26 (c17.trans c26.symm)
                                    · exact e_18_21 (c18.trans c21.symm)
                                    · exact e_17_21 (c17.trans c21.symm)
                                · exact e_18_27 (c18.trans c27.symm)
                                · exact e_16_27 (c16.trans c27.symm)
                            · exact e_5_16 (c5.trans c16.symm)
                        · exact e_6_18 (c6.trans c18.symm)
                        · exact e_1_6 (c1.trans c6.symm)
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · exact e_8_19 (c8.trans c19.symm)
                        · rcases fin3 (col 7) with c7 | c7 | c7
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · exact e_7_21 (c7.trans c21.symm)
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · exact e_7_20 (c7.trans c20.symm)
                              · exact e_20_21 (c20.trans c21.symm)
                              · rcases fin3 (col 10) with c10 | c10 | c10
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact e_10_11 (c10.trans c11.symm)
                                  · exact e_11_22 (c11.trans c22.symm)
                                  · rcases fin3 (col 25) with c25 | c25 | c25
                                    · exact e_13_25 (c13.trans c25.symm)
                                    · rcases fin3 (col 23) with c23 | c23 | c23
                                      · exact e_8_23 (c8.trans c23.symm)
                                      · exact e_23_25 (c23.trans c25.symm)
                                      · rcases fin3 (col 17) with c17 | c17 | c17
                                        · rcases fin3 (col 26) with c26 | c26 | c26
                                          · exact e_17_26 (c17.trans c26.symm)
                                          · exact e_22_26 (c22.trans c26.symm)
                                          · exact e_20_26 (c20.trans c26.symm)
                                        · exact e_17_21 (c17.trans c21.symm)
                                        · exact e_17_23 (c17.trans c23.symm)
                                    · exact e_11_25 (c11.trans c25.symm)
                                · exact e_10_22 (c10.trans c22.symm)
                                · exact e_10_20 (c10.trans c20.symm)
                            · exact e_18_21 (c18.trans c21.symm)
                          · exact e_7_19 (c7.trans c19.symm)
                          · exact e_1_7 (c1.trans c7.symm)
                        · exact e_18_19 (c18.trans c19.symm)
                    · exact e_15_24 (c15.trans c24.symm)
                  · exact e_4_15 (c4.trans c15.symm)
                · exact e_3_13 (c3.trans c13.symm)
                · exact e_13_15 (c13.trans c15.symm)
              · exact e_3_12 (c3.trans c12.symm)
              · exact e_12_15 (c12.trans c15.symm)
          · rcases fin3 (col 15) with c15 | c15 | c15
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_12_15 (c12.trans c15.symm)
              · exact e_3_12 (c3.trans c12.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_8_23 (c8.trans c23.symm)
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · exact e_13_15 (c13.trans c15.symm)
                  · exact e_3_13 (c3.trans c13.symm)
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · exact e_11_25 (c11.trans c25.symm)
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · exact e_0_2 (c0.trans c2.symm)
                        · exact e_2_11 (c2.trans c11.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact e_9_25 (c9.trans c25.symm)
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · exact e_10_20 (c10.trans c20.symm)
                              · rcases fin3 (col 7) with c7 | c7 | c7
                                · rcases fin3 (col 21) with c21 | c21 | c21
                                  · exact e_7_21 (c7.trans c21.symm)
                                  · exact e_9_21 (c9.trans c21.symm)
                                  · rcases fin3 (col 17) with c17 | c17 | c17
                                    · rcases fin3 (col 26) with c26 | c26 | c26
                                      · exact e_17_26 (c17.trans c26.symm)
                                      · exact e_20_26 (c20.trans c26.symm)
                                      · exact e_22_26 (c22.trans c26.symm)
                                    · exact e_17_23 (c17.trans c23.symm)
                                    · exact e_17_21 (c17.trans c21.symm)
                                · exact e_7_20 (c7.trans c20.symm)
                                · exact e_1_7 (c1.trans c7.symm)
                              · exact e_12_20 (c12.trans c20.symm)
                            · exact e_10_11 (c10.trans c11.symm)
                            · exact e_2_10 (c2.trans c10.symm)
                          · exact e_2_9 (c2.trans c9.symm)
                      · exact e_11_22 (c11.trans c22.symm)
                    · exact e_23_25 (c23.trans c25.symm)
                    · exact e_13_25 (c13.trans c25.symm)
                · exact e_12_23 (c12.trans c23.symm)
            · rcases fin3 (col 4) with c4 | c4 | c4
              · exact e_0_4 (c0.trans c4.symm)
              · exact e_4_15 (c4.trans c15.symm)
              · rcases fin3 (col 24) with c24 | c24 | c24
                · exact e_8_24 (c8.trans c24.symm)
                · exact e_15_24 (c15.trans c24.symm)
                · rcases fin3 (col 23) with c23 | c23 | c23
                  · exact e_8_23 (c8.trans c23.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_17_26 (c17.trans c26.symm)
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_14_17 (c14.trans c17.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_4_14 (c4.trans c14.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · exact e_0_5 (c0.trans c5.symm)
                      · rcases fin3 (col 16) with c16 | c16 | c16
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · exact e_6_16 (c6.trans c16.symm)
                          · rcases fin3 (col 27) with c27 | c27 | c27
                            · exact e_16_27 (c16.trans c27.symm)
                            · exact e_23_27 (c23.trans c27.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact e_18_21 (c18.trans c21.symm)
                                · rcases fin3 (col 7) with c7 | c7 | c7
                                  · rcases fin3 (col 20) with c20 | c20 | c20
                                    · exact e_7_20 (c7.trans c20.symm)
                                    · exact e_20_21 (c20.trans c21.symm)
                                    · rcases fin3 (col 13) with c13 | c13 | c13
                                      · exact e_13_18 (c13.trans c18.symm)
                                      · exact e_3_13 (c3.trans c13.symm)
                                      · rcases fin3 (col 25) with c25 | c25 | c25
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · exact e_11_25 (c11.trans c25.symm)
                                          · rcases fin3 (col 2) with c2 | c2 | c2
                                            · exact e_0_2 (c0.trans c2.symm)
                                            · exact e_2_11 (c2.trans c11.symm)
                                            · rcases fin3 (col 9) with c9 | c9 | c9
                                              · exact e_9_25 (c9.trans c25.symm)
                                              · exact e_9_21 (c9.trans c21.symm)
                                              · exact e_2_9 (c2.trans c9.symm)
                                          · exact e_11_22 (c11.trans c22.symm)
                                        · exact e_23_25 (c23.trans c25.symm)
                                        · exact e_13_25 (c13.trans c25.symm)
                                  · exact e_7_21 (c7.trans c21.symm)
                                  · exact e_1_7 (c1.trans c7.symm)
                                · exact e_17_21 (c17.trans c21.symm)
                              · exact e_6_18 (c6.trans c18.symm)
                              · exact e_18_27 (c18.trans c27.symm)
                          · exact e_1_6 (c1.trans c6.symm)
                        · exact e_5_16 (c5.trans c16.symm)
                        · exact e_16_24 (c16.trans c24.symm)
                      · exact e_5_17 (c5.trans c17.symm)
                  · rcases fin3 (col 12) with c12 | c12 | c12
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · exact e_17_26 (c17.trans c26.symm)
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · exact e_14_17 (c14.trans c17.symm)
                          · exact e_14_26 (c14.trans c26.symm)
                          · exact e_4_14 (c4.trans c14.symm)
                        · exact e_22_26 (c22.trans c26.symm)
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · exact e_14_26 (c14.trans c26.symm)
                          · exact e_14_17 (c14.trans c17.symm)
                          · exact e_4_14 (c4.trans c14.symm)
                        · exact e_17_26 (c17.trans c26.symm)
                        · exact e_22_26 (c22.trans c26.symm)
                      · exact e_17_23 (c17.trans c23.symm)
                    · exact e_3_12 (c3.trans c12.symm)
                    · exact e_12_23 (c12.trans c23.symm)
            · exact e_15_22 (c15.trans c22.symm)
        · rcases fin3 (col 22) with c22 | c22 | c22
          · rcases fin3 (col 15) with c15 | c15 | c15
            · exact e_15_22 (c15.trans c22.symm)
            · rcases fin3 (col 4) with c4 | c4 | c4
              · exact e_0_4 (c0.trans c4.symm)
              · exact e_4_15 (c4.trans c15.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact e_12_23 (c12.trans c23.symm)
                  · exact e_3_12 (c3.trans c12.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_22_26 (c22.trans c26.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · exact e_0_5 (c0.trans c5.symm)
                        · exact e_5_17 (c5.trans c17.symm)
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · exact e_7_21 (c7.trans c21.symm)
                              · rcases fin3 (col 20) with c20 | c20 | c20
                                · exact e_20_21 (c20.trans c21.symm)
                                · exact e_7_20 (c7.trans c20.symm)
                                · exact e_12_20 (c12.trans c20.symm)
                              · exact e_1_7 (c1.trans c7.symm)
                            · exact e_17_21 (c17.trans c21.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · rcases fin3 (col 6) with c6 | c6 | c6
                                · exact e_6_18 (c6.trans c18.symm)
                                · rcases fin3 (col 16) with c16 | c16 | c16
                                  · rcases fin3 (col 13) with c13 | c13 | c13
                                    · exact e_13_18 (c13.trans c18.symm)
                                    · exact e_3_13 (c3.trans c13.symm)
                                    · rcases fin3 (col 25) with c25 | c25 | c25
                                      · exact e_23_25 (c23.trans c25.symm)
                                      · rcases fin3 (col 11) with c11 | c11 | c11
                                        · exact e_11_22 (c11.trans c22.symm)
                                        · exact e_11_25 (c11.trans c25.symm)
                                        · rcases fin3 (col 2) with c2 | c2 | c2
                                          · exact e_0_2 (c0.trans c2.symm)
                                          · rcases fin3 (col 10) with c10 | c10 | c10
                                            · exact e_10_22 (c10.trans c22.symm)
                                            · exact e_2_10 (c2.trans c10.symm)
                                            · exact e_10_11 (c10.trans c11.symm)
                                          · exact e_2_11 (c2.trans c11.symm)
                                      · exact e_13_25 (c13.trans c25.symm)
                                  · exact e_6_16 (c6.trans c16.symm)
                                  · exact e_5_16 (c5.trans c16.symm)
                                · exact e_1_6 (c1.trans c6.symm)
                              · rcases fin3 (col 6) with c6 | c6 | c6
                                · rcases fin3 (col 16) with c16 | c16 | c16
                                  · exact e_6_16 (c6.trans c16.symm)
                                  · rcases fin3 (col 27) with c27 | c27 | c27
                                    · exact e_23_27 (c23.trans c27.symm)
                                    · exact e_16_27 (c16.trans c27.symm)
                                    · rcases fin3 (col 2) with c2 | c2 | c2
                                      · exact e_0_2 (c0.trans c2.symm)
                                      · rcases fin3 (col 10) with c10 | c10 | c10
                                        · exact e_10_22 (c10.trans c22.symm)
                                        · exact e_2_10 (c2.trans c10.symm)
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · exact e_11_22 (c11.trans c22.symm)
                                          · exact e_2_11 (c2.trans c11.symm)
                                          · exact e_10_11 (c10.trans c11.symm)
                                      · rcases fin3 (col 10) with c10 | c10 | c10
                                        · exact e_10_22 (c10.trans c22.symm)
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · exact e_11_22 (c11.trans c22.symm)
                                          · exact e_10_11 (c10.trans c11.symm)
                                          · exact e_2_11 (c2.trans c11.symm)
                                        · exact e_2_10 (c2.trans c10.symm)
                                  · exact e_5_16 (c5.trans c16.symm)
                                · exact e_6_18 (c6.trans c18.symm)
                                · exact e_1_6 (c1.trans c6.symm)
                              · exact e_18_21 (c18.trans c21.symm)
                          · exact e_14_17 (c14.trans c17.symm)
                          · exact e_4_14 (c4.trans c14.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_22_26 (c22.trans c26.symm)
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · exact e_20_21 (c20.trans c21.symm)
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_7_20 (c7.trans c20.symm)
                            · exact e_7_21 (c7.trans c21.symm)
                            · exact e_1_7 (c1.trans c7.symm)
                          · exact e_17_21 (c17.trans c21.symm)
                        · exact e_20_26 (c20.trans c26.symm)
                        · exact e_12_20 (c12.trans c20.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                · exact e_8_23 (c8.trans c23.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 14) with c14 | c14 | c14
                      · exact e_14_17 (c14.trans c17.symm)
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · exact e_17_26 (c17.trans c26.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                        · rcases fin3 (col 20) with c20 | c20 | c20
                          · exact e_12_20 (c12.trans c20.symm)
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · exact e_17_21 (c17.trans c21.symm)
                            · exact e_20_21 (c20.trans c21.symm)
                            · rcases fin3 (col 10) with c10 | c10 | c10
                              · exact e_10_22 (c10.trans c22.symm)
                              · exact e_10_20 (c10.trans c20.symm)
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · exact e_0_2 (c0.trans c2.symm)
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact e_11_22 (c11.trans c22.symm)
                                  · exact e_2_11 (c2.trans c11.symm)
                                  · exact e_10_11 (c10.trans c11.symm)
                                · exact e_2_10 (c2.trans c10.symm)
                          · exact e_20_26 (c20.trans c26.symm)
                      · exact e_4_14 (c4.trans c14.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_22_26 (c22.trans c26.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · exact e_12_20 (c12.trans c20.symm)
                        · rcases fin3 (col 7) with c7 | c7 | c7
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · exact e_10_22 (c10.trans c22.symm)
                            · exact e_10_20 (c10.trans c20.symm)
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · exact e_0_2 (c0.trans c2.symm)
                              · rcases fin3 (col 11) with c11 | c11 | c11
                                · exact e_11_22 (c11.trans c22.symm)
                                · exact e_2_11 (c2.trans c11.symm)
                                · exact e_10_11 (c10.trans c11.symm)
                              · exact e_2_10 (c2.trans c10.symm)
                          · exact e_7_20 (c7.trans c20.symm)
                          · exact e_1_7 (c1.trans c7.symm)
                        · exact e_20_26 (c20.trans c26.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                  · exact e_3_12 (c3.trans c12.symm)
                  · exact e_12_23 (c12.trans c23.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_12_23 (c12.trans c23.symm)
                · exact e_8_23 (c8.trans c23.symm)
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · exact e_13_25 (c13.trans c25.symm)
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · exact e_11_22 (c11.trans c22.symm)
                      · exact e_11_25 (c11.trans c25.symm)
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · exact e_0_2 (c0.trans c2.symm)
                        · rcases fin3 (col 10) with c10 | c10 | c10
                          · exact e_10_22 (c10.trans c22.symm)
                          · exact e_2_10 (c2.trans c10.symm)
                          · exact e_10_11 (c10.trans c11.symm)
                        · exact e_2_11 (c2.trans c11.symm)
                    · exact e_23_25 (c23.trans c25.symm)
                  · exact e_3_13 (c3.trans c13.symm)
                  · exact e_13_15 (c13.trans c15.symm)
              · exact e_3_12 (c3.trans c12.symm)
              · exact e_12_15 (c12.trans c15.symm)
          · exact e_8_22 (c8.trans c22.symm)
          · rcases fin3 (col 15) with c15 | c15 | c15
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_12_15 (c12.trans c15.symm)
              · exact e_3_12 (c3.trans c12.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · exact e_13_15 (c13.trans c15.symm)
                  · exact e_3_13 (c3.trans c13.symm)
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · exact e_23_25 (c23.trans c25.symm)
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · rcases fin3 (col 10) with c10 | c10 | c10
                        · exact e_10_11 (c10.trans c11.symm)
                        · rcases fin3 (col 20) with c20 | c20 | c20
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_7_20 (c7.trans c20.symm)
                            · rcases fin3 (col 21) with c21 | c21 | c21
                              · exact e_20_21 (c20.trans c21.symm)
                              · exact e_7_21 (c7.trans c21.symm)
                              · rcases fin3 (col 17) with c17 | c17 | c17
                                · exact e_17_23 (c17.trans c23.symm)
                                · rcases fin3 (col 26) with c26 | c26 | c26
                                  · exact e_20_26 (c20.trans c26.symm)
                                  · exact e_17_26 (c17.trans c26.symm)
                                  · exact e_22_26 (c22.trans c26.symm)
                                · exact e_17_21 (c17.trans c21.symm)
                            · exact e_1_7 (c1.trans c7.symm)
                          · exact e_10_20 (c10.trans c20.symm)
                          · exact e_12_20 (c12.trans c20.symm)
                        · exact e_10_22 (c10.trans c22.symm)
                      · exact e_11_25 (c11.trans c25.symm)
                      · exact e_11_22 (c11.trans c22.symm)
                    · exact e_13_25 (c13.trans c25.symm)
                · exact e_8_23 (c8.trans c23.symm)
                · exact e_12_23 (c12.trans c23.symm)
            · rcases fin3 (col 4) with c4 | c4 | c4
              · exact e_0_4 (c0.trans c4.symm)
              · exact e_4_15 (c4.trans c15.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact e_12_23 (c12.trans c23.symm)
                  · exact e_3_12 (c3.trans c12.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_14_17 (c14.trans c17.symm)
                        · exact e_4_14 (c4.trans c14.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · exact e_0_5 (c0.trans c5.symm)
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · exact e_20_21 (c20.trans c21.symm)
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_7_20 (c7.trans c20.symm)
                            · exact e_7_21 (c7.trans c21.symm)
                            · exact e_1_7 (c1.trans c7.symm)
                          · exact e_17_21 (c17.trans c21.symm)
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_7_21 (c7.trans c21.symm)
                            · exact e_7_20 (c7.trans c20.symm)
                            · exact e_1_7 (c1.trans c7.symm)
                          · exact e_20_21 (c20.trans c21.symm)
                          · exact e_17_21 (c17.trans c21.symm)
                        · exact e_12_20 (c12.trans c20.symm)
                      · exact e_5_17 (c5.trans c17.symm)
                · exact e_8_23 (c8.trans c23.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_17_26 (c17.trans c26.symm)
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_14_17 (c14.trans c17.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_4_14 (c4.trans c14.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_14_17 (c14.trans c17.symm)
                        · exact e_4_14 (c4.trans c14.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                  · exact e_3_12 (c3.trans c12.symm)
                  · exact e_12_23 (c12.trans c23.symm)
            · exact e_15_22 (c15.trans c22.symm)
        · exact e_1_8 (c1.trans c8.symm)
      · exact e_1_3 (c1.trans c3.symm)
  · rcases fin3 (col 1) with c1 | c1 | c1
    · rcases fin3 (col 3) with c3 | c3 | c3
      · exact e_1_3 (c1.trans c3.symm)
      · exact e_0_3 (c0.trans c3.symm)
      · rcases fin3 (col 8) with c8 | c8 | c8
        · exact e_1_8 (c1.trans c8.symm)
        · rcases fin3 (col 22) with c22 | c22 | c22
          · rcases fin3 (col 15) with c15 | c15 | c15
            · exact e_15_22 (c15.trans c22.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_12_23 (c12.trans c23.symm)
                · exact e_8_23 (c8.trans c23.symm)
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · exact e_13_25 (c13.trans c25.symm)
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · exact e_11_22 (c11.trans c22.symm)
                      · exact e_11_25 (c11.trans c25.symm)
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact e_2_9 (c2.trans c9.symm)
                          · exact e_9_25 (c9.trans c25.symm)
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · exact e_2_10 (c2.trans c10.symm)
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · exact e_12_20 (c12.trans c20.symm)
                              · exact e_10_20 (c10.trans c20.symm)
                              · rcases fin3 (col 7) with c7 | c7 | c7
                                · exact e_1_7 (c1.trans c7.symm)
                                · rcases fin3 (col 21) with c21 | c21 | c21
                                  · rcases fin3 (col 17) with c17 | c17 | c17
                                    · exact e_17_21 (c17.trans c21.symm)
                                    · rcases fin3 (col 26) with c26 | c26 | c26
                                      · exact e_22_26 (c22.trans c26.symm)
                                      · exact e_17_26 (c17.trans c26.symm)
                                      · exact e_20_26 (c20.trans c26.symm)
                                    · exact e_17_23 (c17.trans c23.symm)
                                  · exact e_7_21 (c7.trans c21.symm)
                                  · exact e_9_21 (c9.trans c21.symm)
                                · exact e_7_20 (c7.trans c20.symm)
                            · exact e_10_11 (c10.trans c11.symm)
                        · exact e_0_2 (c0.trans c2.symm)
                        · exact e_2_11 (c2.trans c11.symm)
                    · exact e_23_25 (c23.trans c25.symm)
                  · exact e_13_15 (c13.trans c15.symm)
                  · exact e_3_13 (c3.trans c13.symm)
              · exact e_12_15 (c12.trans c15.symm)
              · exact e_3_12 (c3.trans c12.symm)
            · rcases fin3 (col 4) with c4 | c4 | c4
              · rcases fin3 (col 24) with c24 | c24 | c24
                · rcases fin3 (col 23) with c23 | c23 | c23
                  · rcases fin3 (col 12) with c12 | c12 | c12
                    · exact e_12_23 (c12.trans c23.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact e_17_23 (c17.trans c23.symm)
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · exact e_22_26 (c22.trans c26.symm)
                        · exact e_17_26 (c17.trans c26.symm)
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · exact e_4_14 (c4.trans c14.symm)
                          · exact e_14_17 (c14.trans c17.symm)
                          · exact e_14_26 (c14.trans c26.symm)
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · exact e_22_26 (c22.trans c26.symm)
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · exact e_4_14 (c4.trans c14.symm)
                          · exact e_14_26 (c14.trans c26.symm)
                          · exact e_14_17 (c14.trans c17.symm)
                        · exact e_17_26 (c17.trans c26.symm)
                    · exact e_3_12 (c3.trans c12.symm)
                  · exact e_8_23 (c8.trans c23.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · exact e_5_17 (c5.trans c17.symm)
                      · exact e_0_5 (c0.trans c5.symm)
                      · rcases fin3 (col 16) with c16 | c16 | c16
                        · exact e_16_24 (c16.trans c24.symm)
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · exact e_1_6 (c1.trans c6.symm)
                          · exact e_6_16 (c6.trans c16.symm)
                          · rcases fin3 (col 27) with c27 | c27 | c27
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact e_18_27 (c18.trans c27.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact e_17_21 (c17.trans c21.symm)
                                · exact e_18_21 (c18.trans c21.symm)
                                · rcases fin3 (col 7) with c7 | c7 | c7
                                  · exact e_1_7 (c1.trans c7.symm)
                                  · rcases fin3 (col 20) with c20 | c20 | c20
                                    · rcases fin3 (col 13) with c13 | c13 | c13
                                      · rcases fin3 (col 25) with c25 | c25 | c25
                                        · exact e_13_25 (c13.trans c25.symm)
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · exact e_11_22 (c11.trans c22.symm)
                                          · exact e_11_25 (c11.trans c25.symm)
                                          · rcases fin3 (col 2) with c2 | c2 | c2
                                            · rcases fin3 (col 9) with c9 | c9 | c9
                                              · exact e_2_9 (c2.trans c9.symm)
                                              · exact e_9_25 (c9.trans c25.symm)
                                              · exact e_9_21 (c9.trans c21.symm)
                                            · exact e_0_2 (c0.trans c2.symm)
                                            · exact e_2_11 (c2.trans c11.symm)
                                        · exact e_23_25 (c23.trans c25.symm)
                                      · exact e_13_18 (c13.trans c18.symm)
                                      · exact e_3_13 (c3.trans c13.symm)
                                    · exact e_7_20 (c7.trans c20.symm)
                                    · exact e_20_21 (c20.trans c21.symm)
                                  · exact e_7_21 (c7.trans c21.symm)
                              · exact e_6_18 (c6.trans c18.symm)
                            · exact e_16_27 (c16.trans c27.symm)
                            · exact e_23_27 (c23.trans c27.symm)
                        · exact e_5_16 (c5.trans c16.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_22_26 (c22.trans c26.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_4_14 (c4.trans c14.symm)
                        · exact e_14_17 (c14.trans c17.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                · exact e_8_24 (c8.trans c24.symm)
                · exact e_15_24 (c15.trans c24.symm)
              · exact e_0_4 (c0.trans c4.symm)
              · exact e_4_15 (c4.trans c15.symm)
          · exact e_8_22 (c8.trans c22.symm)
          · rcases fin3 (col 15) with c15 | c15 | c15
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_12_15 (c12.trans c15.symm)
              · rcases fin3 (col 13) with c13 | c13 | c13
                · exact e_13_15 (c13.trans c15.symm)
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · exact e_4_15 (c4.trans c15.symm)
                  · exact e_0_4 (c0.trans c4.symm)
                  · rcases fin3 (col 24) with c24 | c24 | c24
                    · exact e_15_24 (c15.trans c24.symm)
                    · exact e_8_24 (c8.trans c24.symm)
                    · rcases fin3 (col 18) with c18 | c18 | c18
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · exact e_18_19 (c18.trans c19.symm)
                        · exact e_8_19 (c8.trans c19.symm)
                        · rcases fin3 (col 7) with c7 | c7 | c7
                          · exact e_1_7 (c1.trans c7.symm)
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · exact e_18_21 (c18.trans c21.symm)
                            · exact e_7_21 (c7.trans c21.symm)
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · rcases fin3 (col 10) with c10 | c10 | c10
                                · exact e_10_20 (c10.trans c20.symm)
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · rcases fin3 (col 25) with c25 | c25 | c25
                                    · exact e_11_25 (c11.trans c25.symm)
                                    · exact e_13_25 (c13.trans c25.symm)
                                    · rcases fin3 (col 23) with c23 | c23 | c23
                                      · rcases fin3 (col 17) with c17 | c17 | c17
                                        · exact e_17_23 (c17.trans c23.symm)
                                        · rcases fin3 (col 26) with c26 | c26 | c26
                                          · exact e_20_26 (c20.trans c26.symm)
                                          · exact e_17_26 (c17.trans c26.symm)
                                          · exact e_22_26 (c22.trans c26.symm)
                                        · exact e_17_21 (c17.trans c21.symm)
                                      · exact e_8_23 (c8.trans c23.symm)
                                      · exact e_23_25 (c23.trans c25.symm)
                                  · exact e_10_11 (c10.trans c11.symm)
                                  · exact e_11_22 (c11.trans c22.symm)
                                · exact e_10_22 (c10.trans c22.symm)
                              · exact e_7_20 (c7.trans c20.symm)
                              · exact e_20_21 (c20.trans c21.symm)
                          · exact e_7_19 (c7.trans c19.symm)
                      · exact e_13_18 (c13.trans c18.symm)
                      · rcases fin3 (col 6) with c6 | c6 | c6
                        · exact e_1_6 (c1.trans c6.symm)
                        · rcases fin3 (col 16) with c16 | c16 | c16
                          · rcases fin3 (col 5) with c5 | c5 | c5
                            · exact e_5_16 (c5.trans c16.symm)
                            · exact e_0_5 (c0.trans c5.symm)
                            · rcases fin3 (col 19) with c19 | c19 | c19
                              · rcases fin3 (col 27) with c27 | c27 | c27
                                · exact e_16_27 (c16.trans c27.symm)
                                · rcases fin3 (col 17) with c17 | c17 | c17
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact e_17_21 (c17.trans c21.symm)
                                    · rcases fin3 (col 26) with c26 | c26 | c26
                                      · exact e_17_26 (c17.trans c26.symm)
                                      · rcases fin3 (col 14) with c14 | c14 | c14
                                        · exact e_14_17 (c14.trans c17.symm)
                                        · exact e_14_26 (c14.trans c26.symm)
                                        · exact e_4_14 (c4.trans c14.symm)
                                      · exact e_22_26 (c22.trans c26.symm)
                                    · exact e_18_21 (c18.trans c21.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · rcases fin3 (col 20) with c20 | c20 | c20
                                      · exact e_20_21 (c20.trans c21.symm)
                                      · exact e_12_20 (c12.trans c20.symm)
                                      · rcases fin3 (col 14) with c14 | c14 | c14
                                        · rcases fin3 (col 26) with c26 | c26 | c26
                                          · exact e_14_26 (c14.trans c26.symm)
                                          · exact e_17_26 (c17.trans c26.symm)
                                          · exact e_20_26 (c20.trans c26.symm)
                                        · exact e_14_17 (c14.trans c17.symm)
                                        · exact e_4_14 (c4.trans c14.symm)
                                    · exact e_17_21 (c17.trans c21.symm)
                                    · exact e_18_21 (c18.trans c21.symm)
                                  · exact e_5_17 (c5.trans c17.symm)
                                · exact e_18_27 (c18.trans c27.symm)
                              · exact e_8_19 (c8.trans c19.symm)
                              · exact e_18_19 (c18.trans c19.symm)
                          · exact e_6_16 (c6.trans c16.symm)
                          · exact e_16_24 (c16.trans c24.symm)
                        · exact e_6_18 (c6.trans c18.symm)
                · exact e_3_13 (c3.trans c13.symm)
              · exact e_3_12 (c3.trans c12.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_12_23 (c12.trans c23.symm)
                · exact e_8_23 (c8.trans c23.symm)
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · exact e_13_25 (c13.trans c25.symm)
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · exact e_2_11 (c2.trans c11.symm)
                        · exact e_0_2 (c0.trans c2.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · exact e_10_11 (c10.trans c11.symm)
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · exact e_12_20 (c12.trans c20.symm)
                              · exact e_10_20 (c10.trans c20.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact e_9_21 (c9.trans c21.symm)
                                · rcases fin3 (col 7) with c7 | c7 | c7
                                  · exact e_1_7 (c1.trans c7.symm)
                                  · exact e_7_21 (c7.trans c21.symm)
                                  · exact e_7_20 (c7.trans c20.symm)
                                · exact e_20_21 (c20.trans c21.symm)
                            · exact e_2_10 (c2.trans c10.symm)
                          · exact e_9_25 (c9.trans c25.symm)
                          · exact e_2_9 (c2.trans c9.symm)
                      · exact e_11_25 (c11.trans c25.symm)
                      · exact e_11_22 (c11.trans c22.symm)
                    · exact e_23_25 (c23.trans c25.symm)
                  · exact e_13_15 (c13.trans c15.symm)
                  · exact e_3_13 (c3.trans c13.symm)
              · exact e_12_15 (c12.trans c15.symm)
              · exact e_3_12 (c3.trans c12.symm)
            · exact e_15_22 (c15.trans c22.symm)
        · rcases fin3 (col 22) with c22 | c22 | c22
          · rcases fin3 (col 15) with c15 | c15 | c15
            · exact e_15_22 (c15.trans c22.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_12_23 (c12.trans c23.symm)
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · exact e_13_25 (c13.trans c25.symm)
                    · exact e_23_25 (c23.trans c25.symm)
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · exact e_11_22 (c11.trans c22.symm)
                      · rcases fin3 (col 10) with c10 | c10 | c10
                        · exact e_10_22 (c10.trans c22.symm)
                        · exact e_10_11 (c10.trans c11.symm)
                        · rcases fin3 (col 20) with c20 | c20 | c20
                          · exact e_12_20 (c12.trans c20.symm)
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_1_7 (c1.trans c7.symm)
                            · exact e_7_20 (c7.trans c20.symm)
                            · rcases fin3 (col 21) with c21 | c21 | c21
                              · rcases fin3 (col 17) with c17 | c17 | c17
                                · exact e_17_21 (c17.trans c21.symm)
                                · exact e_17_23 (c17.trans c23.symm)
                                · rcases fin3 (col 26) with c26 | c26 | c26
                                  · exact e_22_26 (c22.trans c26.symm)
                                  · exact e_20_26 (c20.trans c26.symm)
                                  · exact e_17_26 (c17.trans c26.symm)
                              · exact e_20_21 (c20.trans c21.symm)
                              · exact e_7_21 (c7.trans c21.symm)
                          · exact e_10_20 (c10.trans c20.symm)
                      · exact e_11_25 (c11.trans c25.symm)
                  · exact e_13_15 (c13.trans c15.symm)
                  · exact e_3_13 (c3.trans c13.symm)
                · exact e_8_23 (c8.trans c23.symm)
              · exact e_12_15 (c12.trans c15.symm)
              · exact e_3_12 (c3.trans c12.symm)
            · rcases fin3 (col 4) with c4 | c4 | c4
              · rcases fin3 (col 23) with c23 | c23 | c23
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact e_12_23 (c12.trans c23.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_22_26 (c22.trans c26.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_4_14 (c4.trans c14.symm)
                        · exact e_14_17 (c14.trans c17.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_22_26 (c22.trans c26.symm)
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_4_14 (c4.trans c14.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_14_17 (c14.trans c17.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                  · exact e_3_12 (c3.trans c12.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · exact e_5_17 (c5.trans c17.symm)
                      · exact e_0_5 (c0.trans c5.symm)
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · exact e_12_20 (c12.trans c20.symm)
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · exact e_17_21 (c17.trans c21.symm)
                          · exact e_20_21 (c20.trans c21.symm)
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_1_7 (c1.trans c7.symm)
                            · exact e_7_20 (c7.trans c20.symm)
                            · exact e_7_21 (c7.trans c21.symm)
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · exact e_17_21 (c17.trans c21.symm)
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_1_7 (c1.trans c7.symm)
                            · exact e_7_21 (c7.trans c21.symm)
                            · exact e_7_20 (c7.trans c20.symm)
                          · exact e_20_21 (c20.trans c21.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_22_26 (c22.trans c26.symm)
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_4_14 (c4.trans c14.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_14_17 (c14.trans c17.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                  · exact e_12_23 (c12.trans c23.symm)
                  · exact e_3_12 (c3.trans c12.symm)
                · exact e_8_23 (c8.trans c23.symm)
              · exact e_0_4 (c0.trans c4.symm)
              · exact e_4_15 (c4.trans c15.symm)
          · rcases fin3 (col 15) with c15 | c15 | c15
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_12_15 (c12.trans c15.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · exact e_13_15 (c13.trans c15.symm)
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · exact e_23_25 (c23.trans c25.symm)
                    · exact e_13_25 (c13.trans c25.symm)
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · exact e_2_11 (c2.trans c11.symm)
                        · exact e_0_2 (c0.trans c2.symm)
                        · rcases fin3 (col 10) with c10 | c10 | c10
                          · exact e_10_11 (c10.trans c11.symm)
                          · exact e_10_22 (c10.trans c22.symm)
                          · exact e_2_10 (c2.trans c10.symm)
                      · exact e_11_22 (c11.trans c22.symm)
                      · exact e_11_25 (c11.trans c25.symm)
                  · exact e_3_13 (c3.trans c13.symm)
                · exact e_12_23 (c12.trans c23.symm)
                · exact e_8_23 (c8.trans c23.symm)
              · exact e_3_12 (c3.trans c12.symm)
            · exact e_15_22 (c15.trans c22.symm)
            · rcases fin3 (col 4) with c4 | c4 | c4
              · rcases fin3 (col 23) with c23 | c23 | c23
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact e_12_23 (c12.trans c23.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 14) with c14 | c14 | c14
                      · exact e_4_14 (c4.trans c14.symm)
                      · exact e_14_17 (c14.trans c17.symm)
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · rcases fin3 (col 20) with c20 | c20 | c20
                          · exact e_20_26 (c20.trans c26.symm)
                          · exact e_12_20 (c12.trans c20.symm)
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · rcases fin3 (col 10) with c10 | c10 | c10
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · exact e_2_10 (c2.trans c10.symm)
                                · exact e_0_2 (c0.trans c2.symm)
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact e_10_11 (c10.trans c11.symm)
                                  · exact e_11_22 (c11.trans c22.symm)
                                  · exact e_2_11 (c2.trans c11.symm)
                              · exact e_10_22 (c10.trans c22.symm)
                              · exact e_10_20 (c10.trans c20.symm)
                            · exact e_17_21 (c17.trans c21.symm)
                            · exact e_20_21 (c20.trans c21.symm)
                        · exact e_17_26 (c17.trans c26.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · exact e_20_26 (c20.trans c26.symm)
                        · exact e_12_20 (c12.trans c20.symm)
                        · rcases fin3 (col 7) with c7 | c7 | c7
                          · exact e_1_7 (c1.trans c7.symm)
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · exact e_2_10 (c2.trans c10.symm)
                              · exact e_0_2 (c0.trans c2.symm)
                              · rcases fin3 (col 11) with c11 | c11 | c11
                                · exact e_10_11 (c10.trans c11.symm)
                                · exact e_11_22 (c11.trans c22.symm)
                                · exact e_2_11 (c2.trans c11.symm)
                            · exact e_10_22 (c10.trans c22.symm)
                            · exact e_10_20 (c10.trans c20.symm)
                          · exact e_7_20 (c7.trans c20.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                  · exact e_3_12 (c3.trans c12.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_17_26 (c17.trans c26.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · exact e_12_20 (c12.trans c20.symm)
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · exact e_17_21 (c17.trans c21.symm)
                          · exact e_20_21 (c20.trans c21.symm)
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_1_7 (c1.trans c7.symm)
                            · exact e_7_20 (c7.trans c20.symm)
                            · exact e_7_21 (c7.trans c21.symm)
                        · exact e_20_26 (c20.trans c26.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · exact e_4_14 (c4.trans c14.symm)
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact e_18_21 (c18.trans c21.symm)
                              · rcases fin3 (col 6) with c6 | c6 | c6
                                · exact e_1_6 (c1.trans c6.symm)
                                · exact e_6_18 (c6.trans c18.symm)
                                · rcases fin3 (col 16) with c16 | c16 | c16
                                  · exact e_5_16 (c5.trans c16.symm)
                                  · rcases fin3 (col 13) with c13 | c13 | c13
                                    · rcases fin3 (col 25) with c25 | c25 | c25
                                      · exact e_13_25 (c13.trans c25.symm)
                                      · exact e_23_25 (c23.trans c25.symm)
                                      · rcases fin3 (col 11) with c11 | c11 | c11
                                        · rcases fin3 (col 2) with c2 | c2 | c2
                                          · exact e_2_11 (c2.trans c11.symm)
                                          · exact e_0_2 (c0.trans c2.symm)
                                          · rcases fin3 (col 10) with c10 | c10 | c10
                                            · exact e_10_11 (c10.trans c11.symm)
                                            · exact e_10_22 (c10.trans c22.symm)
                                            · exact e_2_10 (c2.trans c10.symm)
                                        · exact e_11_22 (c11.trans c22.symm)
                                        · exact e_11_25 (c11.trans c25.symm)
                                    · exact e_13_18 (c13.trans c18.symm)
                                    · exact e_3_13 (c3.trans c13.symm)
                                  · exact e_6_16 (c6.trans c16.symm)
                              · rcases fin3 (col 6) with c6 | c6 | c6
                                · exact e_1_6 (c1.trans c6.symm)
                                · rcases fin3 (col 16) with c16 | c16 | c16
                                  · exact e_5_16 (c5.trans c16.symm)
                                  · exact e_6_16 (c6.trans c16.symm)
                                  · rcases fin3 (col 27) with c27 | c27 | c27
                                    · rcases fin3 (col 2) with c2 | c2 | c2
                                      · rcases fin3 (col 10) with c10 | c10 | c10
                                        · exact e_2_10 (c2.trans c10.symm)
                                        · exact e_10_22 (c10.trans c22.symm)
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · exact e_2_11 (c2.trans c11.symm)
                                          · exact e_11_22 (c11.trans c22.symm)
                                          · exact e_10_11 (c10.trans c11.symm)
                                      · exact e_0_2 (c0.trans c2.symm)
                                      · rcases fin3 (col 10) with c10 | c10 | c10
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · exact e_10_11 (c10.trans c11.symm)
                                          · exact e_11_22 (c11.trans c22.symm)
                                          · exact e_2_11 (c2.trans c11.symm)
                                        · exact e_10_22 (c10.trans c22.symm)
                                        · exact e_2_10 (c2.trans c10.symm)
                                    · exact e_23_27 (c23.trans c27.symm)
                                    · exact e_16_27 (c16.trans c27.symm)
                                · exact e_6_18 (c6.trans c18.symm)
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · exact e_1_7 (c1.trans c7.symm)
                              · exact e_7_21 (c7.trans c21.symm)
                              · rcases fin3 (col 20) with c20 | c20 | c20
                                · exact e_12_20 (c12.trans c20.symm)
                                · exact e_20_21 (c20.trans c21.symm)
                                · exact e_7_20 (c7.trans c20.symm)
                            · exact e_17_21 (c17.trans c21.symm)
                          · exact e_14_17 (c14.trans c17.symm)
                        · exact e_0_5 (c0.trans c5.symm)
                        · exact e_5_17 (c5.trans c17.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                  · exact e_12_23 (c12.trans c23.symm)
                  · exact e_3_12 (c3.trans c12.symm)
                · exact e_8_23 (c8.trans c23.symm)
              · exact e_0_4 (c0.trans c4.symm)
              · exact e_4_15 (c4.trans c15.symm)
          · exact e_8_22 (c8.trans c22.symm)
    · exact e_0_1 (c0.trans c1.symm)
    · rcases fin3 (col 3) with c3 | c3 | c3
      · rcases fin3 (col 8) with c8 | c8 | c8
        · rcases fin3 (col 22) with c22 | c22 | c22
          · exact e_8_22 (c8.trans c22.symm)
          · rcases fin3 (col 15) with c15 | c15 | c15
            · rcases fin3 (col 4) with c4 | c4 | c4
              · exact e_4_15 (c4.trans c15.symm)
              · exact e_0_4 (c0.trans c4.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_8_23 (c8.trans c23.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact e_3_12 (c3.trans c12.symm)
                  · exact e_12_23 (c12.trans c23.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_17_26 (c17.trans c26.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · exact e_5_17 (c5.trans c17.symm)
                        · exact e_0_5 (c0.trans c5.symm)
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · exact e_14_17 (c14.trans c17.symm)
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · exact e_17_21 (c17.trans c21.symm)
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · rcases fin3 (col 20) with c20 | c20 | c20
                                · exact e_7_20 (c7.trans c20.symm)
                                · exact e_20_21 (c20.trans c21.symm)
                                · exact e_12_20 (c12.trans c20.symm)
                              · exact e_7_21 (c7.trans c21.symm)
                              · exact e_1_7 (c1.trans c7.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · rcases fin3 (col 6) with c6 | c6 | c6
                                · exact e_6_18 (c6.trans c18.symm)
                                · rcases fin3 (col 16) with c16 | c16 | c16
                                  · rcases fin3 (col 27) with c27 | c27 | c27
                                    · exact e_16_27 (c16.trans c27.symm)
                                    · exact e_23_27 (c23.trans c27.symm)
                                    · rcases fin3 (col 2) with c2 | c2 | c2
                                      · rcases fin3 (col 10) with c10 | c10 | c10
                                        · exact e_2_10 (c2.trans c10.symm)
                                        · exact e_10_22 (c10.trans c22.symm)
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · exact e_2_11 (c2.trans c11.symm)
                                          · exact e_11_22 (c11.trans c22.symm)
                                          · exact e_10_11 (c10.trans c11.symm)
                                      · exact e_0_2 (c0.trans c2.symm)
                                      · rcases fin3 (col 10) with c10 | c10 | c10
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · exact e_10_11 (c10.trans c11.symm)
                                          · exact e_11_22 (c11.trans c22.symm)
                                          · exact e_2_11 (c2.trans c11.symm)
                                        · exact e_10_22 (c10.trans c22.symm)
                                        · exact e_2_10 (c2.trans c10.symm)
                                  · exact e_6_16 (c6.trans c16.symm)
                                  · exact e_5_16 (c5.trans c16.symm)
                                · exact e_1_6 (c1.trans c6.symm)
                              · rcases fin3 (col 6) with c6 | c6 | c6
                                · rcases fin3 (col 16) with c16 | c16 | c16
                                  · exact e_6_16 (c6.trans c16.symm)
                                  · rcases fin3 (col 13) with c13 | c13 | c13
                                    · exact e_3_13 (c3.trans c13.symm)
                                    · exact e_13_18 (c13.trans c18.symm)
                                    · rcases fin3 (col 25) with c25 | c25 | c25
                                      · rcases fin3 (col 11) with c11 | c11 | c11
                                        · exact e_11_25 (c11.trans c25.symm)
                                        · exact e_11_22 (c11.trans c22.symm)
                                        · rcases fin3 (col 2) with c2 | c2 | c2
                                          · rcases fin3 (col 10) with c10 | c10 | c10
                                            · exact e_2_10 (c2.trans c10.symm)
                                            · exact e_10_22 (c10.trans c22.symm)
                                            · exact e_10_11 (c10.trans c11.symm)
                                          · exact e_0_2 (c0.trans c2.symm)
                                          · exact e_2_11 (c2.trans c11.symm)
                                      · exact e_23_25 (c23.trans c25.symm)
                                      · exact e_13_25 (c13.trans c25.symm)
                                  · exact e_5_16 (c5.trans c16.symm)
                                · exact e_6_18 (c6.trans c18.symm)
                                · exact e_1_6 (c1.trans c6.symm)
                              · exact e_18_21 (c18.trans c21.symm)
                          · exact e_4_14 (c4.trans c14.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · exact e_20_26 (c20.trans c26.symm)
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_7_21 (c7.trans c21.symm)
                            · exact e_7_20 (c7.trans c20.symm)
                            · exact e_1_7 (c1.trans c7.symm)
                          · exact e_20_21 (c20.trans c21.symm)
                          · exact e_17_21 (c17.trans c21.symm)
                        · exact e_12_20 (c12.trans c20.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact e_3_12 (c3.trans c12.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_17_26 (c17.trans c26.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · rcases fin3 (col 7) with c7 | c7 | c7
                          · exact e_7_20 (c7.trans c20.symm)
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · exact e_10_20 (c10.trans c20.symm)
                            · exact e_10_22 (c10.trans c22.symm)
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · rcases fin3 (col 11) with c11 | c11 | c11
                                · exact e_2_11 (c2.trans c11.symm)
                                · exact e_11_22 (c11.trans c22.symm)
                                · exact e_10_11 (c10.trans c11.symm)
                              · exact e_0_2 (c0.trans c2.symm)
                              · exact e_2_10 (c2.trans c10.symm)
                          · exact e_1_7 (c1.trans c7.symm)
                        · exact e_12_20 (c12.trans c20.symm)
                        · exact e_20_26 (c20.trans c26.symm)
                    · rcases fin3 (col 14) with c14 | c14 | c14
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_17_26 (c17.trans c26.symm)
                        · rcases fin3 (col 20) with c20 | c20 | c20
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · exact e_20_21 (c20.trans c21.symm)
                            · exact e_17_21 (c17.trans c21.symm)
                            · rcases fin3 (col 10) with c10 | c10 | c10
                              · exact e_10_20 (c10.trans c20.symm)
                              · exact e_10_22 (c10.trans c22.symm)
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact e_2_11 (c2.trans c11.symm)
                                  · exact e_11_22 (c11.trans c22.symm)
                                  · exact e_10_11 (c10.trans c11.symm)
                                · exact e_0_2 (c0.trans c2.symm)
                                · exact e_2_10 (c2.trans c10.symm)
                          · exact e_12_20 (c12.trans c20.symm)
                          · exact e_20_26 (c20.trans c26.symm)
                      · exact e_14_17 (c14.trans c17.symm)
                      · exact e_4_14 (c4.trans c14.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                  · exact e_12_23 (c12.trans c23.symm)
            · exact e_15_22 (c15.trans c22.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_3_12 (c3.trans c12.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_8_23 (c8.trans c23.symm)
                · exact e_12_23 (c12.trans c23.symm)
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · exact e_3_13 (c3.trans c13.symm)
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · exact e_11_25 (c11.trans c25.symm)
                      · exact e_11_22 (c11.trans c22.symm)
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · rcases fin3 (col 10) with c10 | c10 | c10
                          · exact e_2_10 (c2.trans c10.symm)
                          · exact e_10_22 (c10.trans c22.symm)
                          · exact e_10_11 (c10.trans c11.symm)
                        · exact e_0_2 (c0.trans c2.symm)
                        · exact e_2_11 (c2.trans c11.symm)
                    · exact e_13_25 (c13.trans c25.symm)
                    · exact e_23_25 (c23.trans c25.symm)
                  · exact e_13_15 (c13.trans c15.symm)
              · exact e_12_15 (c12.trans c15.symm)
          · rcases fin3 (col 15) with c15 | c15 | c15
            · rcases fin3 (col 4) with c4 | c4 | c4
              · exact e_4_15 (c4.trans c15.symm)
              · exact e_0_4 (c0.trans c4.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_8_23 (c8.trans c23.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact e_3_12 (c3.trans c12.symm)
                  · exact e_12_23 (c12.trans c23.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_17_26 (c17.trans c26.symm)
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_14_17 (c14.trans c17.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_4_14 (c4.trans c14.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · exact e_20_21 (c20.trans c21.symm)
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_7_20 (c7.trans c20.symm)
                            · exact e_7_21 (c7.trans c21.symm)
                            · exact e_1_7 (c1.trans c7.symm)
                          · exact e_17_21 (c17.trans c21.symm)
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_7_21 (c7.trans c21.symm)
                            · exact e_7_20 (c7.trans c20.symm)
                            · exact e_1_7 (c1.trans c7.symm)
                          · exact e_20_21 (c20.trans c21.symm)
                          · exact e_17_21 (c17.trans c21.symm)
                        · exact e_12_20 (c12.trans c20.symm)
                      · exact e_0_5 (c0.trans c5.symm)
                      · exact e_5_17 (c5.trans c17.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact e_3_12 (c3.trans c12.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_17_26 (c17.trans c26.symm)
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_14_17 (c14.trans c17.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_4_14 (c4.trans c14.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_14_17 (c14.trans c17.symm)
                        · exact e_4_14 (c4.trans c14.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                  · exact e_12_23 (c12.trans c23.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_3_12 (c3.trans c12.symm)
              · exact e_12_15 (c12.trans c15.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_8_23 (c8.trans c23.symm)
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · exact e_3_13 (c3.trans c13.symm)
                  · exact e_13_15 (c13.trans c15.symm)
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · exact e_11_25 (c11.trans c25.symm)
                      · rcases fin3 (col 10) with c10 | c10 | c10
                        · rcases fin3 (col 20) with c20 | c20 | c20
                          · exact e_10_20 (c10.trans c20.symm)
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · rcases fin3 (col 21) with c21 | c21 | c21
                              · exact e_7_21 (c7.trans c21.symm)
                              · exact e_20_21 (c20.trans c21.symm)
                              · rcases fin3 (col 17) with c17 | c17 | c17
                                · rcases fin3 (col 26) with c26 | c26 | c26
                                  · exact e_17_26 (c17.trans c26.symm)
                                  · exact e_20_26 (c20.trans c26.symm)
                                  · exact e_22_26 (c22.trans c26.symm)
                                · exact e_17_23 (c17.trans c23.symm)
                                · exact e_17_21 (c17.trans c21.symm)
                            · exact e_7_20 (c7.trans c20.symm)
                            · exact e_1_7 (c1.trans c7.symm)
                          · exact e_12_20 (c12.trans c20.symm)
                        · exact e_10_11 (c10.trans c11.symm)
                        · exact e_10_22 (c10.trans c22.symm)
                      · exact e_11_22 (c11.trans c22.symm)
                    · exact e_23_25 (c23.trans c25.symm)
                    · exact e_13_25 (c13.trans c25.symm)
                · exact e_12_23 (c12.trans c23.symm)
            · exact e_15_22 (c15.trans c22.symm)
        · rcases fin3 (col 22) with c22 | c22 | c22
          · rcases fin3 (col 15) with c15 | c15 | c15
            · exact e_15_22 (c15.trans c22.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_3_12 (c3.trans c12.symm)
              · exact e_12_15 (c12.trans c15.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · exact e_3_13 (c3.trans c13.symm)
                  · exact e_13_15 (c13.trans c15.symm)
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · exact e_23_25 (c23.trans c25.symm)
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · exact e_11_22 (c11.trans c22.symm)
                      · exact e_11_25 (c11.trans c25.symm)
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact e_2_9 (c2.trans c9.symm)
                          · exact e_9_25 (c9.trans c25.symm)
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · exact e_2_10 (c2.trans c10.symm)
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact e_20_21 (c20.trans c21.symm)
                                · rcases fin3 (col 7) with c7 | c7 | c7
                                  · exact e_7_20 (c7.trans c20.symm)
                                  · exact e_7_21 (c7.trans c21.symm)
                                  · exact e_1_7 (c1.trans c7.symm)
                                · exact e_9_21 (c9.trans c21.symm)
                              · exact e_10_20 (c10.trans c20.symm)
                              · exact e_12_20 (c12.trans c20.symm)
                            · exact e_10_11 (c10.trans c11.symm)
                        · exact e_0_2 (c0.trans c2.symm)
                        · exact e_2_11 (c2.trans c11.symm)
                    · exact e_13_25 (c13.trans c25.symm)
                · exact e_8_23 (c8.trans c23.symm)
                · exact e_12_23 (c12.trans c23.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_3_12 (c3.trans c12.symm)
              · rcases fin3 (col 13) with c13 | c13 | c13
                · exact e_3_13 (c3.trans c13.symm)
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · rcases fin3 (col 24) with c24 | c24 | c24
                    · rcases fin3 (col 18) with c18 | c18 | c18
                      · rcases fin3 (col 6) with c6 | c6 | c6
                        · exact e_6_18 (c6.trans c18.symm)
                        · rcases fin3 (col 16) with c16 | c16 | c16
                          · exact e_16_24 (c16.trans c24.symm)
                          · exact e_6_16 (c6.trans c16.symm)
                          · rcases fin3 (col 5) with c5 | c5 | c5
                            · rcases fin3 (col 19) with c19 | c19 | c19
                              · exact e_18_19 (c18.trans c19.symm)
                              · exact e_8_19 (c8.trans c19.symm)
                              · rcases fin3 (col 27) with c27 | c27 | c27
                                · exact e_18_27 (c18.trans c27.symm)
                                · rcases fin3 (col 17) with c17 | c17 | c17
                                  · exact e_5_17 (c5.trans c17.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact e_18_21 (c18.trans c21.symm)
                                    · exact e_17_21 (c17.trans c21.symm)
                                    · rcases fin3 (col 20) with c20 | c20 | c20
                                      · rcases fin3 (col 14) with c14 | c14 | c14
                                        · exact e_4_14 (c4.trans c14.symm)
                                        · exact e_14_17 (c14.trans c17.symm)
                                        · rcases fin3 (col 26) with c26 | c26 | c26
                                          · exact e_20_26 (c20.trans c26.symm)
                                          · exact e_17_26 (c17.trans c26.symm)
                                          · exact e_14_26 (c14.trans c26.symm)
                                      · exact e_12_20 (c12.trans c20.symm)
                                      · exact e_20_21 (c20.trans c21.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact e_18_21 (c18.trans c21.symm)
                                    · rcases fin3 (col 26) with c26 | c26 | c26
                                      · exact e_22_26 (c22.trans c26.symm)
                                      · rcases fin3 (col 14) with c14 | c14 | c14
                                        · exact e_4_14 (c4.trans c14.symm)
                                        · exact e_14_26 (c14.trans c26.symm)
                                        · exact e_14_17 (c14.trans c17.symm)
                                      · exact e_17_26 (c17.trans c26.symm)
                                    · exact e_17_21 (c17.trans c21.symm)
                                · exact e_16_27 (c16.trans c27.symm)
                            · exact e_0_5 (c0.trans c5.symm)
                            · exact e_5_16 (c5.trans c16.symm)
                        · exact e_1_6 (c1.trans c6.symm)
                      · exact e_13_18 (c13.trans c18.symm)
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · rcases fin3 (col 7) with c7 | c7 | c7
                          · exact e_7_19 (c7.trans c19.symm)
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · exact e_20_21 (c20.trans c21.symm)
                              · exact e_7_20 (c7.trans c20.symm)
                              · rcases fin3 (col 10) with c10 | c10 | c10
                                · exact e_10_22 (c10.trans c22.symm)
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact e_11_22 (c11.trans c22.symm)
                                  · exact e_10_11 (c10.trans c11.symm)
                                  · rcases fin3 (col 25) with c25 | c25 | c25
                                    · rcases fin3 (col 23) with c23 | c23 | c23
                                      · exact e_23_25 (c23.trans c25.symm)
                                      · exact e_8_23 (c8.trans c23.symm)
                                      · rcases fin3 (col 17) with c17 | c17 | c17
                                        · exact e_17_21 (c17.trans c21.symm)
                                        · rcases fin3 (col 26) with c26 | c26 | c26
                                          · exact e_22_26 (c22.trans c26.symm)
                                          · exact e_17_26 (c17.trans c26.symm)
                                          · exact e_20_26 (c20.trans c26.symm)
                                        · exact e_17_23 (c17.trans c23.symm)
                                    · exact e_13_25 (c13.trans c25.symm)
                                    · exact e_11_25 (c11.trans c25.symm)
                                · exact e_10_20 (c10.trans c20.symm)
                            · exact e_7_21 (c7.trans c21.symm)
                            · exact e_18_21 (c18.trans c21.symm)
                          · exact e_1_7 (c1.trans c7.symm)
                        · exact e_8_19 (c8.trans c19.symm)
                        · exact e_18_19 (c18.trans c19.symm)
                    · exact e_8_24 (c8.trans c24.symm)
                    · exact e_15_24 (c15.trans c24.symm)
                  · exact e_0_4 (c0.trans c4.symm)
                  · exact e_4_15 (c4.trans c15.symm)
                · exact e_13_15 (c13.trans c15.symm)
              · exact e_12_15 (c12.trans c15.symm)
          · exact e_8_22 (c8.trans c22.symm)
          · rcases fin3 (col 15) with c15 | c15 | c15
            · rcases fin3 (col 4) with c4 | c4 | c4
              · exact e_4_15 (c4.trans c15.symm)
              · exact e_0_4 (c0.trans c4.symm)
              · rcases fin3 (col 24) with c24 | c24 | c24
                · exact e_15_24 (c15.trans c24.symm)
                · exact e_8_24 (c8.trans c24.symm)
                · rcases fin3 (col 23) with c23 | c23 | c23
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_14_17 (c14.trans c17.symm)
                        · exact e_4_14 (c4.trans c14.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · rcases fin3 (col 16) with c16 | c16 | c16
                        · exact e_5_16 (c5.trans c16.symm)
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · rcases fin3 (col 27) with c27 | c27 | c27
                            · exact e_23_27 (c23.trans c27.symm)
                            · exact e_16_27 (c16.trans c27.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact e_6_18 (c6.trans c18.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · rcases fin3 (col 7) with c7 | c7 | c7
                                  · exact e_7_21 (c7.trans c21.symm)
                                  · rcases fin3 (col 20) with c20 | c20 | c20
                                    · exact e_20_21 (c20.trans c21.symm)
                                    · exact e_7_20 (c7.trans c20.symm)
                                    · rcases fin3 (col 13) with c13 | c13 | c13
                                      · exact e_3_13 (c3.trans c13.symm)
                                      · exact e_13_18 (c13.trans c18.symm)
                                      · rcases fin3 (col 25) with c25 | c25 | c25
                                        · exact e_23_25 (c23.trans c25.symm)
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · rcases fin3 (col 2) with c2 | c2 | c2
                                            · exact e_2_11 (c2.trans c11.symm)
                                            · exact e_0_2 (c0.trans c2.symm)
                                            · rcases fin3 (col 9) with c9 | c9 | c9
                                              · exact e_9_21 (c9.trans c21.symm)
                                              · exact e_9_25 (c9.trans c25.symm)
                                              · exact e_2_9 (c2.trans c9.symm)
                                          · exact e_11_25 (c11.trans c25.symm)
                                          · exact e_11_22 (c11.trans c22.symm)
                                        · exact e_13_25 (c13.trans c25.symm)
                                  · exact e_1_7 (c1.trans c7.symm)
                                · exact e_18_21 (c18.trans c21.symm)
                                · exact e_17_21 (c17.trans c21.symm)
                              · exact e_18_27 (c18.trans c27.symm)
                          · exact e_6_16 (c6.trans c16.symm)
                          · exact e_1_6 (c1.trans c6.symm)
                        · exact e_16_24 (c16.trans c24.symm)
                      · exact e_0_5 (c0.trans c5.symm)
                      · exact e_5_17 (c5.trans c17.symm)
                  · exact e_8_23 (c8.trans c23.symm)
                  · rcases fin3 (col 12) with c12 | c12 | c12
                    · exact e_3_12 (c3.trans c12.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · exact e_17_26 (c17.trans c26.symm)
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · exact e_14_17 (c14.trans c17.symm)
                          · exact e_14_26 (c14.trans c26.symm)
                          · exact e_4_14 (c4.trans c14.symm)
                        · exact e_22_26 (c22.trans c26.symm)
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · exact e_14_26 (c14.trans c26.symm)
                          · exact e_14_17 (c14.trans c17.symm)
                          · exact e_4_14 (c4.trans c14.symm)
                        · exact e_17_26 (c17.trans c26.symm)
                        · exact e_22_26 (c22.trans c26.symm)
                      · exact e_17_23 (c17.trans c23.symm)
                    · exact e_12_23 (c12.trans c23.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_3_12 (c3.trans c12.symm)
              · exact e_12_15 (c12.trans c15.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · exact e_3_13 (c3.trans c13.symm)
                  · exact e_13_15 (c13.trans c15.symm)
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · exact e_23_25 (c23.trans c25.symm)
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · exact e_2_11 (c2.trans c11.symm)
                        · exact e_0_2 (c0.trans c2.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · exact e_10_11 (c10.trans c11.symm)
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · rcases fin3 (col 7) with c7 | c7 | c7
                                · exact e_7_20 (c7.trans c20.symm)
                                · rcases fin3 (col 21) with c21 | c21 | c21
                                  · exact e_9_21 (c9.trans c21.symm)
                                  · exact e_7_21 (c7.trans c21.symm)
                                  · rcases fin3 (col 17) with c17 | c17 | c17
                                    · exact e_17_23 (c17.trans c23.symm)
                                    · rcases fin3 (col 26) with c26 | c26 | c26
                                      · exact e_20_26 (c20.trans c26.symm)
                                      · exact e_17_26 (c17.trans c26.symm)
                                      · exact e_22_26 (c22.trans c26.symm)
                                    · exact e_17_21 (c17.trans c21.symm)
                                · exact e_1_7 (c1.trans c7.symm)
                              · exact e_10_20 (c10.trans c20.symm)
                              · exact e_12_20 (c12.trans c20.symm)
                            · exact e_2_10 (c2.trans c10.symm)
                          · exact e_9_25 (c9.trans c25.symm)
                          · exact e_2_9 (c2.trans c9.symm)
                      · exact e_11_25 (c11.trans c25.symm)
                      · exact e_11_22 (c11.trans c22.symm)
                    · exact e_13_25 (c13.trans c25.symm)
                · exact e_8_23 (c8.trans c23.symm)
                · exact e_12_23 (c12.trans c23.symm)
            · exact e_15_22 (c15.trans c22.symm)
        · exact e_1_8 (c1.trans c8.symm)
      · exact e_0_3 (c0.trans c3.symm)
      · exact e_1_3 (c1.trans c3.symm)
  · rcases fin3 (col 1) with c1 | c1 | c1
    · rcases fin3 (col 3) with c3 | c3 | c3
      · exact e_1_3 (c1.trans c3.symm)
      · rcases fin3 (col 8) with c8 | c8 | c8
        · exact e_1_8 (c1.trans c8.symm)
        · rcases fin3 (col 22) with c22 | c22 | c22
          · rcases fin3 (col 15) with c15 | c15 | c15
            · exact e_15_22 (c15.trans c22.symm)
            · rcases fin3 (col 4) with c4 | c4 | c4
              · rcases fin3 (col 23) with c23 | c23 | c23
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact e_12_23 (c12.trans c23.symm)
                  · exact e_3_12 (c3.trans c12.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_22_26 (c22.trans c26.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_4_14 (c4.trans c14.symm)
                        · exact e_14_17 (c14.trans c17.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_22_26 (c22.trans c26.symm)
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_4_14 (c4.trans c14.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_14_17 (c14.trans c17.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                · exact e_8_23 (c8.trans c23.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · exact e_5_17 (c5.trans c17.symm)
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · exact e_12_20 (c12.trans c20.symm)
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · exact e_17_21 (c17.trans c21.symm)
                          · exact e_20_21 (c20.trans c21.symm)
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_1_7 (c1.trans c7.symm)
                            · exact e_7_20 (c7.trans c20.symm)
                            · exact e_7_21 (c7.trans c21.symm)
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · exact e_17_21 (c17.trans c21.symm)
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_1_7 (c1.trans c7.symm)
                            · exact e_7_21 (c7.trans c21.symm)
                            · exact e_7_20 (c7.trans c20.symm)
                          · exact e_20_21 (c20.trans c21.symm)
                      · exact e_0_5 (c0.trans c5.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_22_26 (c22.trans c26.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_4_14 (c4.trans c14.symm)
                        · exact e_14_17 (c14.trans c17.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                  · exact e_3_12 (c3.trans c12.symm)
                  · exact e_12_23 (c12.trans c23.symm)
              · exact e_4_15 (c4.trans c15.symm)
              · exact e_0_4 (c0.trans c4.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_12_23 (c12.trans c23.symm)
                · exact e_8_23 (c8.trans c23.symm)
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · exact e_13_25 (c13.trans c25.symm)
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · exact e_11_22 (c11.trans c22.symm)
                      · exact e_11_25 (c11.trans c25.symm)
                      · rcases fin3 (col 10) with c10 | c10 | c10
                        · exact e_10_22 (c10.trans c22.symm)
                        · rcases fin3 (col 20) with c20 | c20 | c20
                          · exact e_12_20 (c12.trans c20.symm)
                          · exact e_10_20 (c10.trans c20.symm)
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_1_7 (c1.trans c7.symm)
                            · rcases fin3 (col 21) with c21 | c21 | c21
                              · rcases fin3 (col 17) with c17 | c17 | c17
                                · exact e_17_21 (c17.trans c21.symm)
                                · rcases fin3 (col 26) with c26 | c26 | c26
                                  · exact e_22_26 (c22.trans c26.symm)
                                  · exact e_17_26 (c17.trans c26.symm)
                                  · exact e_20_26 (c20.trans c26.symm)
                                · exact e_17_23 (c17.trans c23.symm)
                              · exact e_7_21 (c7.trans c21.symm)
                              · exact e_20_21 (c20.trans c21.symm)
                            · exact e_7_20 (c7.trans c20.symm)
                        · exact e_10_11 (c10.trans c11.symm)
                    · exact e_23_25 (c23.trans c25.symm)
                  · exact e_3_13 (c3.trans c13.symm)
                  · exact e_13_15 (c13.trans c15.symm)
              · exact e_3_12 (c3.trans c12.symm)
              · exact e_12_15 (c12.trans c15.symm)
          · exact e_8_22 (c8.trans c22.symm)
          · rcases fin3 (col 15) with c15 | c15 | c15
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_12_15 (c12.trans c15.symm)
              · exact e_3_12 (c3.trans c12.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · exact e_13_15 (c13.trans c15.symm)
                  · exact e_3_13 (c3.trans c13.symm)
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · exact e_23_25 (c23.trans c25.symm)
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · exact e_2_11 (c2.trans c11.symm)
                        · rcases fin3 (col 10) with c10 | c10 | c10
                          · exact e_10_11 (c10.trans c11.symm)
                          · exact e_2_10 (c2.trans c10.symm)
                          · exact e_10_22 (c10.trans c22.symm)
                        · exact e_0_2 (c0.trans c2.symm)
                      · exact e_11_25 (c11.trans c25.symm)
                      · exact e_11_22 (c11.trans c22.symm)
                    · exact e_13_25 (c13.trans c25.symm)
                · exact e_8_23 (c8.trans c23.symm)
                · exact e_12_23 (c12.trans c23.symm)
            · rcases fin3 (col 4) with c4 | c4 | c4
              · rcases fin3 (col 23) with c23 | c23 | c23
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact e_12_23 (c12.trans c23.symm)
                  · exact e_3_12 (c3.trans c12.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · exact e_20_26 (c20.trans c26.symm)
                        · rcases fin3 (col 7) with c7 | c7 | c7
                          · exact e_1_7 (c1.trans c7.symm)
                          · exact e_7_20 (c7.trans c20.symm)
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · exact e_2_10 (c2.trans c10.symm)
                              · rcases fin3 (col 11) with c11 | c11 | c11
                                · exact e_10_11 (c10.trans c11.symm)
                                · exact e_2_11 (c2.trans c11.symm)
                                · exact e_11_22 (c11.trans c22.symm)
                              · exact e_0_2 (c0.trans c2.symm)
                            · exact e_10_20 (c10.trans c20.symm)
                            · exact e_10_22 (c10.trans c22.symm)
                        · exact e_12_20 (c12.trans c20.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                    · rcases fin3 (col 14) with c14 | c14 | c14
                      · exact e_4_14 (c4.trans c14.symm)
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · rcases fin3 (col 20) with c20 | c20 | c20
                          · exact e_20_26 (c20.trans c26.symm)
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · rcases fin3 (col 10) with c10 | c10 | c10
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · exact e_2_10 (c2.trans c10.symm)
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact e_10_11 (c10.trans c11.symm)
                                  · exact e_2_11 (c2.trans c11.symm)
                                  · exact e_11_22 (c11.trans c22.symm)
                                · exact e_0_2 (c0.trans c2.symm)
                              · exact e_10_20 (c10.trans c20.symm)
                              · exact e_10_22 (c10.trans c22.symm)
                            · exact e_20_21 (c20.trans c21.symm)
                            · exact e_17_21 (c17.trans c21.symm)
                          · exact e_12_20 (c12.trans c20.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_17_26 (c17.trans c26.symm)
                      · exact e_14_17 (c14.trans c17.symm)
                · exact e_8_23 (c8.trans c23.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_17_26 (c17.trans c26.symm)
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · exact e_12_20 (c12.trans c20.symm)
                        · exact e_20_26 (c20.trans c26.symm)
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · exact e_17_21 (c17.trans c21.symm)
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_1_7 (c1.trans c7.symm)
                            · exact e_7_21 (c7.trans c21.symm)
                            · exact e_7_20 (c7.trans c20.symm)
                          · exact e_20_21 (c20.trans c21.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · exact e_4_14 (c4.trans c14.symm)
                          · exact e_14_17 (c14.trans c17.symm)
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact e_18_21 (c18.trans c21.symm)
                              · rcases fin3 (col 6) with c6 | c6 | c6
                                · exact e_1_6 (c1.trans c6.symm)
                                · exact e_6_18 (c6.trans c18.symm)
                                · rcases fin3 (col 16) with c16 | c16 | c16
                                  · exact e_5_16 (c5.trans c16.symm)
                                  · rcases fin3 (col 27) with c27 | c27 | c27
                                    · rcases fin3 (col 2) with c2 | c2 | c2
                                      · rcases fin3 (col 10) with c10 | c10 | c10
                                        · exact e_2_10 (c2.trans c10.symm)
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · exact e_2_11 (c2.trans c11.symm)
                                          · exact e_10_11 (c10.trans c11.symm)
                                          · exact e_11_22 (c11.trans c22.symm)
                                        · exact e_10_22 (c10.trans c22.symm)
                                      · rcases fin3 (col 10) with c10 | c10 | c10
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · exact e_10_11 (c10.trans c11.symm)
                                          · exact e_2_11 (c2.trans c11.symm)
                                          · exact e_11_22 (c11.trans c22.symm)
                                        · exact e_2_10 (c2.trans c10.symm)
                                        · exact e_10_22 (c10.trans c22.symm)
                                      · exact e_0_2 (c0.trans c2.symm)
                                    · exact e_16_27 (c16.trans c27.symm)
                                    · exact e_23_27 (c23.trans c27.symm)
                                  · exact e_6_16 (c6.trans c16.symm)
                              · rcases fin3 (col 6) with c6 | c6 | c6
                                · exact e_1_6 (c1.trans c6.symm)
                                · rcases fin3 (col 16) with c16 | c16 | c16
                                  · exact e_5_16 (c5.trans c16.symm)
                                  · exact e_6_16 (c6.trans c16.symm)
                                  · rcases fin3 (col 13) with c13 | c13 | c13
                                    · rcases fin3 (col 25) with c25 | c25 | c25
                                      · exact e_13_25 (c13.trans c25.symm)
                                      · rcases fin3 (col 11) with c11 | c11 | c11
                                        · rcases fin3 (col 2) with c2 | c2 | c2
                                          · exact e_2_11 (c2.trans c11.symm)
                                          · rcases fin3 (col 10) with c10 | c10 | c10
                                            · exact e_10_11 (c10.trans c11.symm)
                                            · exact e_2_10 (c2.trans c10.symm)
                                            · exact e_10_22 (c10.trans c22.symm)
                                          · exact e_0_2 (c0.trans c2.symm)
                                        · exact e_11_25 (c11.trans c25.symm)
                                        · exact e_11_22 (c11.trans c22.symm)
                                      · exact e_23_25 (c23.trans c25.symm)
                                    · exact e_3_13 (c3.trans c13.symm)
                                    · exact e_13_18 (c13.trans c18.symm)
                                · exact e_6_18 (c6.trans c18.symm)
                            · exact e_17_21 (c17.trans c21.symm)
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · exact e_1_7 (c1.trans c7.symm)
                              · rcases fin3 (col 20) with c20 | c20 | c20
                                · exact e_12_20 (c12.trans c20.symm)
                                · exact e_7_20 (c7.trans c20.symm)
                                · exact e_20_21 (c20.trans c21.symm)
                              · exact e_7_21 (c7.trans c21.symm)
                        · exact e_5_17 (c5.trans c17.symm)
                        · exact e_0_5 (c0.trans c5.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                  · exact e_3_12 (c3.trans c12.symm)
                  · exact e_12_23 (c12.trans c23.symm)
              · exact e_4_15 (c4.trans c15.symm)
              · exact e_0_4 (c0.trans c4.symm)
            · exact e_15_22 (c15.trans c22.symm)
        · rcases fin3 (col 22) with c22 | c22 | c22
          · rcases fin3 (col 15) with c15 | c15 | c15
            · exact e_15_22 (c15.trans c22.symm)
            · rcases fin3 (col 4) with c4 | c4 | c4
              · rcases fin3 (col 24) with c24 | c24 | c24
                · rcases fin3 (col 23) with c23 | c23 | c23
                  · rcases fin3 (col 12) with c12 | c12 | c12
                    · exact e_12_23 (c12.trans c23.symm)
                    · exact e_3_12 (c3.trans c12.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · exact e_17_23 (c17.trans c23.symm)
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · exact e_22_26 (c22.trans c26.symm)
                        · exact e_17_26 (c17.trans c26.symm)
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · exact e_4_14 (c4.trans c14.symm)
                          · exact e_14_17 (c14.trans c17.symm)
                          · exact e_14_26 (c14.trans c26.symm)
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · exact e_22_26 (c22.trans c26.symm)
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · exact e_4_14 (c4.trans c14.symm)
                          · exact e_14_26 (c14.trans c26.symm)
                          · exact e_14_17 (c14.trans c17.symm)
                        · exact e_17_26 (c17.trans c26.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · exact e_5_17 (c5.trans c17.symm)
                      · rcases fin3 (col 16) with c16 | c16 | c16
                        · exact e_16_24 (c16.trans c24.symm)
                        · exact e_5_16 (c5.trans c16.symm)
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · exact e_1_6 (c1.trans c6.symm)
                          · rcases fin3 (col 27) with c27 | c27 | c27
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact e_18_27 (c18.trans c27.symm)
                              · exact e_6_18 (c6.trans c18.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact e_17_21 (c17.trans c21.symm)
                                · rcases fin3 (col 7) with c7 | c7 | c7
                                  · exact e_1_7 (c1.trans c7.symm)
                                  · exact e_7_21 (c7.trans c21.symm)
                                  · rcases fin3 (col 20) with c20 | c20 | c20
                                    · rcases fin3 (col 13) with c13 | c13 | c13
                                      · rcases fin3 (col 25) with c25 | c25 | c25
                                        · exact e_13_25 (c13.trans c25.symm)
                                        · exact e_23_25 (c23.trans c25.symm)
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · exact e_11_22 (c11.trans c22.symm)
                                          · rcases fin3 (col 2) with c2 | c2 | c2
                                            · rcases fin3 (col 9) with c9 | c9 | c9
                                              · exact e_2_9 (c2.trans c9.symm)
                                              · exact e_9_21 (c9.trans c21.symm)
                                              · exact e_9_25 (c9.trans c25.symm)
                                            · exact e_2_11 (c2.trans c11.symm)
                                            · exact e_0_2 (c0.trans c2.symm)
                                          · exact e_11_25 (c11.trans c25.symm)
                                      · exact e_3_13 (c3.trans c13.symm)
                                      · exact e_13_18 (c13.trans c18.symm)
                                    · exact e_20_21 (c20.trans c21.symm)
                                    · exact e_7_20 (c7.trans c20.symm)
                                · exact e_18_21 (c18.trans c21.symm)
                            · exact e_23_27 (c23.trans c27.symm)
                            · exact e_16_27 (c16.trans c27.symm)
                          · exact e_6_16 (c6.trans c16.symm)
                      · exact e_0_5 (c0.trans c5.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_22_26 (c22.trans c26.symm)
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_4_14 (c4.trans c14.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_14_17 (c14.trans c17.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                  · exact e_8_23 (c8.trans c23.symm)
                · exact e_15_24 (c15.trans c24.symm)
                · exact e_8_24 (c8.trans c24.symm)
              · exact e_4_15 (c4.trans c15.symm)
              · exact e_0_4 (c0.trans c4.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_12_23 (c12.trans c23.symm)
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · exact e_13_25 (c13.trans c25.symm)
                    · exact e_23_25 (c23.trans c25.symm)
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · exact e_11_22 (c11.trans c22.symm)
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact e_2_9 (c2.trans c9.symm)
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · exact e_2_10 (c2.trans c10.symm)
                            · exact e_10_11 (c10.trans c11.symm)
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · exact e_12_20 (c12.trans c20.symm)
                              · rcases fin3 (col 7) with c7 | c7 | c7
                                · exact e_1_7 (c1.trans c7.symm)
                                · exact e_7_20 (c7.trans c20.symm)
                                · rcases fin3 (col 21) with c21 | c21 | c21
                                  · rcases fin3 (col 17) with c17 | c17 | c17
                                    · exact e_17_21 (c17.trans c21.symm)
                                    · exact e_17_23 (c17.trans c23.symm)
                                    · rcases fin3 (col 26) with c26 | c26 | c26
                                      · exact e_22_26 (c22.trans c26.symm)
                                      · exact e_20_26 (c20.trans c26.symm)
                                      · exact e_17_26 (c17.trans c26.symm)
                                  · exact e_9_21 (c9.trans c21.symm)
                                  · exact e_7_21 (c7.trans c21.symm)
                              · exact e_10_20 (c10.trans c20.symm)
                          · exact e_9_25 (c9.trans c25.symm)
                        · exact e_2_11 (c2.trans c11.symm)
                        · exact e_0_2 (c0.trans c2.symm)
                      · exact e_11_25 (c11.trans c25.symm)
                  · exact e_3_13 (c3.trans c13.symm)
                  · exact e_13_15 (c13.trans c15.symm)
                · exact e_8_23 (c8.trans c23.symm)
              · exact e_3_12 (c3.trans c12.symm)
              · exact e_12_15 (c12.trans c15.symm)
          · rcases fin3 (col 15) with c15 | c15 | c15
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_12_15 (c12.trans c15.symm)
              · exact e_3_12 (c3.trans c12.symm)
              · rcases fin3 (col 13) with c13 | c13 | c13
                · exact e_13_15 (c13.trans c15.symm)
                · exact e_3_13 (c3.trans c13.symm)
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · exact e_4_15 (c4.trans c15.symm)
                  · rcases fin3 (col 24) with c24 | c24 | c24
                    · exact e_15_24 (c15.trans c24.symm)
                    · rcases fin3 (col 18) with c18 | c18 | c18
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · exact e_18_19 (c18.trans c19.symm)
                        · rcases fin3 (col 7) with c7 | c7 | c7
                          · exact e_1_7 (c1.trans c7.symm)
                          · exact e_7_19 (c7.trans c19.symm)
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · exact e_18_21 (c18.trans c21.symm)
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · rcases fin3 (col 10) with c10 | c10 | c10
                                · exact e_10_20 (c10.trans c20.symm)
                                · exact e_10_22 (c10.trans c22.symm)
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · rcases fin3 (col 25) with c25 | c25 | c25
                                    · exact e_11_25 (c11.trans c25.symm)
                                    · rcases fin3 (col 23) with c23 | c23 | c23
                                      · rcases fin3 (col 17) with c17 | c17 | c17
                                        · exact e_17_23 (c17.trans c23.symm)
                                        · exact e_17_21 (c17.trans c21.symm)
                                        · rcases fin3 (col 26) with c26 | c26 | c26
                                          · exact e_20_26 (c20.trans c26.symm)
                                          · exact e_22_26 (c22.trans c26.symm)
                                          · exact e_17_26 (c17.trans c26.symm)
                                      · exact e_23_25 (c23.trans c25.symm)
                                      · exact e_8_23 (c8.trans c23.symm)
                                    · exact e_13_25 (c13.trans c25.symm)
                                  · exact e_11_22 (c11.trans c22.symm)
                                  · exact e_10_11 (c10.trans c11.symm)
                              · exact e_20_21 (c20.trans c21.symm)
                              · exact e_7_20 (c7.trans c20.symm)
                            · exact e_7_21 (c7.trans c21.symm)
                        · exact e_8_19 (c8.trans c19.symm)
                      · rcases fin3 (col 6) with c6 | c6 | c6
                        · exact e_1_6 (c1.trans c6.symm)
                        · exact e_6_18 (c6.trans c18.symm)
                        · rcases fin3 (col 16) with c16 | c16 | c16
                          · rcases fin3 (col 5) with c5 | c5 | c5
                            · exact e_5_16 (c5.trans c16.symm)
                            · rcases fin3 (col 19) with c19 | c19 | c19
                              · rcases fin3 (col 27) with c27 | c27 | c27
                                · exact e_16_27 (c16.trans c27.symm)
                                · exact e_18_27 (c18.trans c27.symm)
                                · rcases fin3 (col 17) with c17 | c17 | c17
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact e_17_21 (c17.trans c21.symm)
                                    · exact e_18_21 (c18.trans c21.symm)
                                    · rcases fin3 (col 26) with c26 | c26 | c26
                                      · exact e_17_26 (c17.trans c26.symm)
                                      · exact e_22_26 (c22.trans c26.symm)
                                      · rcases fin3 (col 14) with c14 | c14 | c14
                                        · exact e_14_17 (c14.trans c17.symm)
                                        · exact e_4_14 (c4.trans c14.symm)
                                        · exact e_14_26 (c14.trans c26.symm)
                                  · exact e_5_17 (c5.trans c17.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · rcases fin3 (col 20) with c20 | c20 | c20
                                      · exact e_20_21 (c20.trans c21.symm)
                                      · rcases fin3 (col 14) with c14 | c14 | c14
                                        · rcases fin3 (col 26) with c26 | c26 | c26
                                          · exact e_14_26 (c14.trans c26.symm)
                                          · exact e_20_26 (c20.trans c26.symm)
                                          · exact e_17_26 (c17.trans c26.symm)
                                        · exact e_4_14 (c4.trans c14.symm)
                                        · exact e_14_17 (c14.trans c17.symm)
                                      · exact e_12_20 (c12.trans c20.symm)
                                    · exact e_18_21 (c18.trans c21.symm)
                                    · exact e_17_21 (c17.trans c21.symm)
                              · exact e_18_19 (c18.trans c19.symm)
                              · exact e_8_19 (c8.trans c19.symm)
                            · exact e_0_5 (c0.trans c5.symm)
                          · exact e_16_24 (c16.trans c24.symm)
                          · exact e_6_16 (c6.trans c16.symm)
                      · exact e_13_18 (c13.trans c18.symm)
                    · exact e_8_24 (c8.trans c24.symm)
                  · exact e_0_4 (c0.trans c4.symm)
            · exact e_15_22 (c15.trans c22.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_12_23 (c12.trans c23.symm)
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · exact e_13_25 (c13.trans c25.symm)
                    · exact e_23_25 (c23.trans c25.symm)
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · exact e_2_11 (c2.trans c11.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · exact e_10_11 (c10.trans c11.symm)
                            · exact e_2_10 (c2.trans c10.symm)
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · exact e_12_20 (c12.trans c20.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact e_9_21 (c9.trans c21.symm)
                                · exact e_20_21 (c20.trans c21.symm)
                                · rcases fin3 (col 7) with c7 | c7 | c7
                                  · exact e_1_7 (c1.trans c7.symm)
                                  · exact e_7_20 (c7.trans c20.symm)
                                  · exact e_7_21 (c7.trans c21.symm)
                              · exact e_10_20 (c10.trans c20.symm)
                          · exact e_2_9 (c2.trans c9.symm)
                          · exact e_9_25 (c9.trans c25.symm)
                        · exact e_0_2 (c0.trans c2.symm)
                      · exact e_11_22 (c11.trans c22.symm)
                      · exact e_11_25 (c11.trans c25.symm)
                  · exact e_3_13 (c3.trans c13.symm)
                  · exact e_13_15 (c13.trans c15.symm)
                · exact e_8_23 (c8.trans c23.symm)
              · exact e_3_12 (c3.trans c12.symm)
              · exact e_12_15 (c12.trans c15.symm)
          · exact e_8_22 (c8.trans c22.symm)
      · exact e_0_3 (c0.trans c3.symm)
    · rcases fin3 (col 3) with c3 | c3 | c3
      · rcases fin3 (col 8) with c8 | c8 | c8
        · rcases fin3 (col 22) with c22 | c22 | c22
          · exact e_8_22 (c8.trans c22.symm)
          · rcases fin3 (col 15) with c15 | c15 | c15
            · rcases fin3 (col 4) with c4 | c4 | c4
              · exact e_4_15 (c4.trans c15.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_8_23 (c8.trans c23.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact e_3_12 (c3.trans c12.symm)
                  · exact e_12_23 (c12.trans c23.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_17_26 (c17.trans c26.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_14_17 (c14.trans c17.symm)
                        · exact e_4_14 (c4.trans c14.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_4_14 (c4.trans c14.symm)
                        · exact e_14_17 (c14.trans c17.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact e_3_12 (c3.trans c12.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_17_26 (c17.trans c26.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_14_17 (c14.trans c17.symm)
                        · exact e_4_14 (c4.trans c14.symm)
                        · exact e_14_26 (c14.trans c26.symm)
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · exact e_20_21 (c20.trans c21.symm)
                          · exact e_17_21 (c17.trans c21.symm)
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_7_20 (c7.trans c20.symm)
                            · exact e_1_7 (c1.trans c7.symm)
                            · exact e_7_21 (c7.trans c21.symm)
                        · exact e_12_20 (c12.trans c20.symm)
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_7_21 (c7.trans c21.symm)
                            · exact e_1_7 (c1.trans c7.symm)
                            · exact e_7_20 (c7.trans c20.symm)
                          · exact e_17_21 (c17.trans c21.symm)
                          · exact e_20_21 (c20.trans c21.symm)
                      · exact e_5_17 (c5.trans c17.symm)
                      · exact e_0_5 (c0.trans c5.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                  · exact e_12_23 (c12.trans c23.symm)
              · exact e_0_4 (c0.trans c4.symm)
            · exact e_15_22 (c15.trans c22.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_3_12 (c3.trans c12.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_8_23 (c8.trans c23.symm)
                · exact e_12_23 (c12.trans c23.symm)
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · exact e_3_13 (c3.trans c13.symm)
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · exact e_11_25 (c11.trans c25.symm)
                      · exact e_11_22 (c11.trans c22.symm)
                      · rcases fin3 (col 10) with c10 | c10 | c10
                        · rcases fin3 (col 20) with c20 | c20 | c20
                          · exact e_10_20 (c10.trans c20.symm)
                          · exact e_12_20 (c12.trans c20.symm)
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · rcases fin3 (col 21) with c21 | c21 | c21
                              · exact e_7_21 (c7.trans c21.symm)
                              · rcases fin3 (col 17) with c17 | c17 | c17
                                · rcases fin3 (col 26) with c26 | c26 | c26
                                  · exact e_17_26 (c17.trans c26.symm)
                                  · exact e_22_26 (c22.trans c26.symm)
                                  · exact e_20_26 (c20.trans c26.symm)
                                · exact e_17_21 (c17.trans c21.symm)
                                · exact e_17_23 (c17.trans c23.symm)
                              · exact e_20_21 (c20.trans c21.symm)
                            · exact e_1_7 (c1.trans c7.symm)
                            · exact e_7_20 (c7.trans c20.symm)
                        · exact e_10_22 (c10.trans c22.symm)
                        · exact e_10_11 (c10.trans c11.symm)
                    · exact e_13_25 (c13.trans c25.symm)
                    · exact e_23_25 (c23.trans c25.symm)
                  · exact e_13_15 (c13.trans c15.symm)
              · exact e_12_15 (c12.trans c15.symm)
          · rcases fin3 (col 15) with c15 | c15 | c15
            · rcases fin3 (col 4) with c4 | c4 | c4
              · exact e_4_15 (c4.trans c15.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_8_23 (c8.trans c23.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact e_3_12 (c3.trans c12.symm)
                  · exact e_12_23 (c12.trans c23.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_17_26 (c17.trans c26.symm)
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · rcases fin3 (col 7) with c7 | c7 | c7
                          · exact e_7_20 (c7.trans c20.symm)
                          · exact e_1_7 (c1.trans c7.symm)
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · exact e_10_20 (c10.trans c20.symm)
                            · rcases fin3 (col 2) with c2 | c2 | c2
                              · rcases fin3 (col 11) with c11 | c11 | c11
                                · exact e_2_11 (c2.trans c11.symm)
                                · exact e_10_11 (c10.trans c11.symm)
                                · exact e_11_22 (c11.trans c22.symm)
                              · exact e_2_10 (c2.trans c10.symm)
                              · exact e_0_2 (c0.trans c2.symm)
                            · exact e_10_22 (c10.trans c22.symm)
                        · exact e_20_26 (c20.trans c26.symm)
                        · exact e_12_20 (c12.trans c20.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 14) with c14 | c14 | c14
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · exact e_14_26 (c14.trans c26.symm)
                        · rcases fin3 (col 20) with c20 | c20 | c20
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · exact e_20_21 (c20.trans c21.symm)
                            · rcases fin3 (col 10) with c10 | c10 | c10
                              · exact e_10_20 (c10.trans c20.symm)
                              · rcases fin3 (col 2) with c2 | c2 | c2
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact e_2_11 (c2.trans c11.symm)
                                  · exact e_10_11 (c10.trans c11.symm)
                                  · exact e_11_22 (c11.trans c22.symm)
                                · exact e_2_10 (c2.trans c10.symm)
                                · exact e_0_2 (c0.trans c2.symm)
                              · exact e_10_22 (c10.trans c22.symm)
                            · exact e_17_21 (c17.trans c21.symm)
                          · exact e_20_26 (c20.trans c26.symm)
                          · exact e_12_20 (c12.trans c20.symm)
                        · exact e_17_26 (c17.trans c26.symm)
                      · exact e_4_14 (c4.trans c14.symm)
                      · exact e_14_17 (c14.trans c17.symm)
                · rcases fin3 (col 12) with c12 | c12 | c12
                  · exact e_3_12 (c3.trans c12.symm)
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · exact e_17_26 (c17.trans c26.symm)
                      · rcases fin3 (col 5) with c5 | c5 | c5
                        · exact e_5_17 (c5.trans c17.symm)
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · exact e_14_17 (c14.trans c17.symm)
                          · exact e_4_14 (c4.trans c14.symm)
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · exact e_17_21 (c17.trans c21.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · rcases fin3 (col 6) with c6 | c6 | c6
                                · exact e_6_18 (c6.trans c18.symm)
                                · exact e_1_6 (c1.trans c6.symm)
                                · rcases fin3 (col 16) with c16 | c16 | c16
                                  · rcases fin3 (col 27) with c27 | c27 | c27
                                    · exact e_16_27 (c16.trans c27.symm)
                                    · rcases fin3 (col 2) with c2 | c2 | c2
                                      · rcases fin3 (col 10) with c10 | c10 | c10
                                        · exact e_2_10 (c2.trans c10.symm)
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · exact e_2_11 (c2.trans c11.symm)
                                          · exact e_10_11 (c10.trans c11.symm)
                                          · exact e_11_22 (c11.trans c22.symm)
                                        · exact e_10_22 (c10.trans c22.symm)
                                      · rcases fin3 (col 10) with c10 | c10 | c10
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · exact e_10_11 (c10.trans c11.symm)
                                          · exact e_2_11 (c2.trans c11.symm)
                                          · exact e_11_22 (c11.trans c22.symm)
                                        · exact e_2_10 (c2.trans c10.symm)
                                        · exact e_10_22 (c10.trans c22.symm)
                                      · exact e_0_2 (c0.trans c2.symm)
                                    · exact e_23_27 (c23.trans c27.symm)
                                  · exact e_5_16 (c5.trans c16.symm)
                                  · exact e_6_16 (c6.trans c16.symm)
                              · exact e_18_21 (c18.trans c21.symm)
                              · rcases fin3 (col 6) with c6 | c6 | c6
                                · rcases fin3 (col 16) with c16 | c16 | c16
                                  · exact e_6_16 (c6.trans c16.symm)
                                  · exact e_5_16 (c5.trans c16.symm)
                                  · rcases fin3 (col 13) with c13 | c13 | c13
                                    · exact e_3_13 (c3.trans c13.symm)
                                    · rcases fin3 (col 25) with c25 | c25 | c25
                                      · rcases fin3 (col 11) with c11 | c11 | c11
                                        · exact e_11_25 (c11.trans c25.symm)
                                        · rcases fin3 (col 2) with c2 | c2 | c2
                                          · rcases fin3 (col 10) with c10 | c10 | c10
                                            · exact e_2_10 (c2.trans c10.symm)
                                            · exact e_10_11 (c10.trans c11.symm)
                                            · exact e_10_22 (c10.trans c22.symm)
                                          · exact e_2_11 (c2.trans c11.symm)
                                          · exact e_0_2 (c0.trans c2.symm)
                                        · exact e_11_22 (c11.trans c22.symm)
                                      · exact e_13_25 (c13.trans c25.symm)
                                      · exact e_23_25 (c23.trans c25.symm)
                                    · exact e_13_18 (c13.trans c18.symm)
                                · exact e_1_6 (c1.trans c6.symm)
                                · exact e_6_18 (c6.trans c18.symm)
                            · rcases fin3 (col 7) with c7 | c7 | c7
                              · rcases fin3 (col 20) with c20 | c20 | c20
                                · exact e_7_20 (c7.trans c20.symm)
                                · exact e_12_20 (c12.trans c20.symm)
                                · exact e_20_21 (c20.trans c21.symm)
                              · exact e_1_7 (c1.trans c7.symm)
                              · exact e_7_21 (c7.trans c21.symm)
                        · exact e_0_5 (c0.trans c5.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · rcases fin3 (col 20) with c20 | c20 | c20
                        · exact e_20_26 (c20.trans c26.symm)
                        · exact e_12_20 (c12.trans c20.symm)
                        · rcases fin3 (col 21) with c21 | c21 | c21
                          · rcases fin3 (col 7) with c7 | c7 | c7
                            · exact e_7_21 (c7.trans c21.symm)
                            · exact e_1_7 (c1.trans c7.symm)
                            · exact e_7_20 (c7.trans c20.symm)
                          · exact e_17_21 (c17.trans c21.symm)
                          · exact e_20_21 (c20.trans c21.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                    · exact e_17_23 (c17.trans c23.symm)
                  · exact e_12_23 (c12.trans c23.symm)
              · exact e_0_4 (c0.trans c4.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_3_12 (c3.trans c12.symm)
              · exact e_12_15 (c12.trans c15.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · exact e_8_23 (c8.trans c23.symm)
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · exact e_3_13 (c3.trans c13.symm)
                  · exact e_13_15 (c13.trans c15.symm)
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · exact e_11_25 (c11.trans c25.symm)
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · rcases fin3 (col 10) with c10 | c10 | c10
                          · exact e_2_10 (c2.trans c10.symm)
                          · exact e_10_11 (c10.trans c11.symm)
                          · exact e_10_22 (c10.trans c22.symm)
                        · exact e_2_11 (c2.trans c11.symm)
                        · exact e_0_2 (c0.trans c2.symm)
                      · exact e_11_22 (c11.trans c22.symm)
                    · exact e_23_25 (c23.trans c25.symm)
                    · exact e_13_25 (c13.trans c25.symm)
                · exact e_12_23 (c12.trans c23.symm)
            · exact e_15_22 (c15.trans c22.symm)
        · exact e_1_8 (c1.trans c8.symm)
        · rcases fin3 (col 22) with c22 | c22 | c22
          · rcases fin3 (col 15) with c15 | c15 | c15
            · exact e_15_22 (c15.trans c22.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_3_12 (c3.trans c12.symm)
              · exact e_12_15 (c12.trans c15.symm)
              · rcases fin3 (col 13) with c13 | c13 | c13
                · exact e_3_13 (c3.trans c13.symm)
                · exact e_13_15 (c13.trans c15.symm)
                · rcases fin3 (col 4) with c4 | c4 | c4
                  · rcases fin3 (col 24) with c24 | c24 | c24
                    · rcases fin3 (col 18) with c18 | c18 | c18
                      · rcases fin3 (col 6) with c6 | c6 | c6
                        · exact e_6_18 (c6.trans c18.symm)
                        · exact e_1_6 (c1.trans c6.symm)
                        · rcases fin3 (col 16) with c16 | c16 | c16
                          · exact e_16_24 (c16.trans c24.symm)
                          · rcases fin3 (col 5) with c5 | c5 | c5
                            · rcases fin3 (col 19) with c19 | c19 | c19
                              · exact e_18_19 (c18.trans c19.symm)
                              · rcases fin3 (col 27) with c27 | c27 | c27
                                · exact e_18_27 (c18.trans c27.symm)
                                · exact e_16_27 (c16.trans c27.symm)
                                · rcases fin3 (col 17) with c17 | c17 | c17
                                  · exact e_5_17 (c5.trans c17.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact e_18_21 (c18.trans c21.symm)
                                    · exact e_17_21 (c17.trans c21.symm)
                                    · rcases fin3 (col 26) with c26 | c26 | c26
                                      · exact e_22_26 (c22.trans c26.symm)
                                      · exact e_17_26 (c17.trans c26.symm)
                                      · rcases fin3 (col 14) with c14 | c14 | c14
                                        · exact e_4_14 (c4.trans c14.symm)
                                        · exact e_14_17 (c14.trans c17.symm)
                                        · exact e_14_26 (c14.trans c26.symm)
                                  · rcases fin3 (col 21) with c21 | c21 | c21
                                    · exact e_18_21 (c18.trans c21.symm)
                                    · rcases fin3 (col 20) with c20 | c20 | c20
                                      · rcases fin3 (col 14) with c14 | c14 | c14
                                        · exact e_4_14 (c4.trans c14.symm)
                                        · rcases fin3 (col 26) with c26 | c26 | c26
                                          · exact e_20_26 (c20.trans c26.symm)
                                          · exact e_14_26 (c14.trans c26.symm)
                                          · exact e_17_26 (c17.trans c26.symm)
                                        · exact e_14_17 (c14.trans c17.symm)
                                      · exact e_20_21 (c20.trans c21.symm)
                                      · exact e_12_20 (c12.trans c20.symm)
                                    · exact e_17_21 (c17.trans c21.symm)
                              · exact e_8_19 (c8.trans c19.symm)
                            · exact e_5_16 (c5.trans c16.symm)
                            · exact e_0_5 (c0.trans c5.symm)
                          · exact e_6_16 (c6.trans c16.symm)
                      · rcases fin3 (col 19) with c19 | c19 | c19
                        · rcases fin3 (col 7) with c7 | c7 | c7
                          · exact e_7_19 (c7.trans c19.symm)
                          · exact e_1_7 (c1.trans c7.symm)
                          · rcases fin3 (col 21) with c21 | c21 | c21
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · exact e_20_21 (c20.trans c21.symm)
                              · rcases fin3 (col 10) with c10 | c10 | c10
                                · exact e_10_22 (c10.trans c22.symm)
                                · exact e_10_20 (c10.trans c20.symm)
                                · rcases fin3 (col 11) with c11 | c11 | c11
                                  · exact e_11_22 (c11.trans c22.symm)
                                  · rcases fin3 (col 25) with c25 | c25 | c25
                                    · rcases fin3 (col 23) with c23 | c23 | c23
                                      · exact e_23_25 (c23.trans c25.symm)
                                      · rcases fin3 (col 17) with c17 | c17 | c17
                                        · exact e_17_21 (c17.trans c21.symm)
                                        · exact e_17_23 (c17.trans c23.symm)
                                        · rcases fin3 (col 26) with c26 | c26 | c26
                                          · exact e_22_26 (c22.trans c26.symm)
                                          · exact e_20_26 (c20.trans c26.symm)
                                          · exact e_17_26 (c17.trans c26.symm)
                                      · exact e_8_23 (c8.trans c23.symm)
                                    · exact e_11_25 (c11.trans c25.symm)
                                    · exact e_13_25 (c13.trans c25.symm)
                                  · exact e_10_11 (c10.trans c11.symm)
                              · exact e_7_20 (c7.trans c20.symm)
                            · exact e_18_21 (c18.trans c21.symm)
                            · exact e_7_21 (c7.trans c21.symm)
                        · exact e_18_19 (c18.trans c19.symm)
                        · exact e_8_19 (c8.trans c19.symm)
                      · exact e_13_18 (c13.trans c18.symm)
                    · exact e_15_24 (c15.trans c24.symm)
                    · exact e_8_24 (c8.trans c24.symm)
                  · exact e_4_15 (c4.trans c15.symm)
                  · exact e_0_4 (c0.trans c4.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_3_12 (c3.trans c12.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · exact e_3_13 (c3.trans c13.symm)
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · exact e_23_25 (c23.trans c25.symm)
                    · exact e_13_25 (c13.trans c25.symm)
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · exact e_11_22 (c11.trans c22.symm)
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · exact e_2_9 (c2.trans c9.symm)
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · exact e_2_10 (c2.trans c10.symm)
                            · exact e_10_11 (c10.trans c11.symm)
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · exact e_20_21 (c20.trans c21.symm)
                                · exact e_9_21 (c9.trans c21.symm)
                                · rcases fin3 (col 7) with c7 | c7 | c7
                                  · exact e_7_20 (c7.trans c20.symm)
                                  · exact e_1_7 (c1.trans c7.symm)
                                  · exact e_7_21 (c7.trans c21.symm)
                              · exact e_12_20 (c12.trans c20.symm)
                              · exact e_10_20 (c10.trans c20.symm)
                          · exact e_9_25 (c9.trans c25.symm)
                        · exact e_2_11 (c2.trans c11.symm)
                        · exact e_0_2 (c0.trans c2.symm)
                      · exact e_11_25 (c11.trans c25.symm)
                  · exact e_13_15 (c13.trans c15.symm)
                · exact e_12_23 (c12.trans c23.symm)
                · exact e_8_23 (c8.trans c23.symm)
              · exact e_12_15 (c12.trans c15.symm)
          · rcases fin3 (col 15) with c15 | c15 | c15
            · rcases fin3 (col 4) with c4 | c4 | c4
              · exact e_4_15 (c4.trans c15.symm)
              · rcases fin3 (col 24) with c24 | c24 | c24
                · exact e_15_24 (c15.trans c24.symm)
                · rcases fin3 (col 23) with c23 | c23 | c23
                  · rcases fin3 (col 17) with c17 | c17 | c17
                    · exact e_17_23 (c17.trans c23.symm)
                    · rcases fin3 (col 5) with c5 | c5 | c5
                      · rcases fin3 (col 16) with c16 | c16 | c16
                        · exact e_5_16 (c5.trans c16.symm)
                        · exact e_16_24 (c16.trans c24.symm)
                        · rcases fin3 (col 6) with c6 | c6 | c6
                          · rcases fin3 (col 27) with c27 | c27 | c27
                            · exact e_23_27 (c23.trans c27.symm)
                            · rcases fin3 (col 18) with c18 | c18 | c18
                              · exact e_6_18 (c6.trans c18.symm)
                              · exact e_18_27 (c18.trans c27.symm)
                              · rcases fin3 (col 21) with c21 | c21 | c21
                                · rcases fin3 (col 7) with c7 | c7 | c7
                                  · exact e_7_21 (c7.trans c21.symm)
                                  · exact e_1_7 (c1.trans c7.symm)
                                  · rcases fin3 (col 20) with c20 | c20 | c20
                                    · exact e_20_21 (c20.trans c21.symm)
                                    · rcases fin3 (col 13) with c13 | c13 | c13
                                      · exact e_3_13 (c3.trans c13.symm)
                                      · rcases fin3 (col 25) with c25 | c25 | c25
                                        · exact e_23_25 (c23.trans c25.symm)
                                        · exact e_13_25 (c13.trans c25.symm)
                                        · rcases fin3 (col 11) with c11 | c11 | c11
                                          · rcases fin3 (col 2) with c2 | c2 | c2
                                            · exact e_2_11 (c2.trans c11.symm)
                                            · rcases fin3 (col 9) with c9 | c9 | c9
                                              · exact e_9_21 (c9.trans c21.symm)
                                              · exact e_2_9 (c2.trans c9.symm)
                                              · exact e_9_25 (c9.trans c25.symm)
                                            · exact e_0_2 (c0.trans c2.symm)
                                          · exact e_11_22 (c11.trans c22.symm)
                                          · exact e_11_25 (c11.trans c25.symm)
                                      · exact e_13_18 (c13.trans c18.symm)
                                    · exact e_7_20 (c7.trans c20.symm)
                                · exact e_17_21 (c17.trans c21.symm)
                                · exact e_18_21 (c18.trans c21.symm)
                            · exact e_16_27 (c16.trans c27.symm)
                          · exact e_1_6 (c1.trans c6.symm)
                          · exact e_6_16 (c6.trans c16.symm)
                      · exact e_5_17 (c5.trans c17.symm)
                      · exact e_0_5 (c0.trans c5.symm)
                    · rcases fin3 (col 26) with c26 | c26 | c26
                      · rcases fin3 (col 14) with c14 | c14 | c14
                        · exact e_14_26 (c14.trans c26.symm)
                        · exact e_4_14 (c4.trans c14.symm)
                        · exact e_14_17 (c14.trans c17.symm)
                      · exact e_22_26 (c22.trans c26.symm)
                      · exact e_17_26 (c17.trans c26.symm)
                  · rcases fin3 (col 12) with c12 | c12 | c12
                    · exact e_3_12 (c3.trans c12.symm)
                    · exact e_12_23 (c12.trans c23.symm)
                    · rcases fin3 (col 17) with c17 | c17 | c17
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · exact e_17_26 (c17.trans c26.symm)
                        · exact e_22_26 (c22.trans c26.symm)
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · exact e_14_17 (c14.trans c17.symm)
                          · exact e_4_14 (c4.trans c14.symm)
                          · exact e_14_26 (c14.trans c26.symm)
                      · exact e_17_23 (c17.trans c23.symm)
                      · rcases fin3 (col 26) with c26 | c26 | c26
                        · rcases fin3 (col 14) with c14 | c14 | c14
                          · exact e_14_26 (c14.trans c26.symm)
                          · exact e_4_14 (c4.trans c14.symm)
                          · exact e_14_17 (c14.trans c17.symm)
                        · exact e_22_26 (c22.trans c26.symm)
                        · exact e_17_26 (c17.trans c26.symm)
                  · exact e_8_23 (c8.trans c23.symm)
                · exact e_8_24 (c8.trans c24.symm)
              · exact e_0_4 (c0.trans c4.symm)
            · exact e_15_22 (c15.trans c22.symm)
            · rcases fin3 (col 12) with c12 | c12 | c12
              · exact e_3_12 (c3.trans c12.symm)
              · rcases fin3 (col 23) with c23 | c23 | c23
                · rcases fin3 (col 13) with c13 | c13 | c13
                  · exact e_3_13 (c3.trans c13.symm)
                  · rcases fin3 (col 25) with c25 | c25 | c25
                    · exact e_23_25 (c23.trans c25.symm)
                    · exact e_13_25 (c13.trans c25.symm)
                    · rcases fin3 (col 11) with c11 | c11 | c11
                      · rcases fin3 (col 2) with c2 | c2 | c2
                        · exact e_2_11 (c2.trans c11.symm)
                        · rcases fin3 (col 9) with c9 | c9 | c9
                          · rcases fin3 (col 10) with c10 | c10 | c10
                            · exact e_10_11 (c10.trans c11.symm)
                            · exact e_2_10 (c2.trans c10.symm)
                            · rcases fin3 (col 20) with c20 | c20 | c20
                              · rcases fin3 (col 7) with c7 | c7 | c7
                                · exact e_7_20 (c7.trans c20.symm)
                                · exact e_1_7 (c1.trans c7.symm)
                                · rcases fin3 (col 21) with c21 | c21 | c21
                                  · exact e_9_21 (c9.trans c21.symm)
                                  · rcases fin3 (col 17) with c17 | c17 | c17
                                    · exact e_17_23 (c17.trans c23.symm)
                                    · exact e_17_21 (c17.trans c21.symm)
                                    · rcases fin3 (col 26) with c26 | c26 | c26
                                      · exact e_20_26 (c20.trans c26.symm)
                                      · exact e_22_26 (c22.trans c26.symm)
                                      · exact e_17_26 (c17.trans c26.symm)
                                  · exact e_7_21 (c7.trans c21.symm)
                              · exact e_12_20 (c12.trans c20.symm)
                              · exact e_10_20 (c10.trans c20.symm)
                          · exact e_2_9 (c2.trans c9.symm)
                          · exact e_9_25 (c9.trans c25.symm)
                        · exact e_0_2 (c0.trans c2.symm)
                      · exact e_11_22 (c11.trans c22.symm)
                      · exact e_11_25 (c11.trans c25.symm)
                  · exact e_13_15 (c13.trans c15.symm)
                · exact e_12_23 (c12.trans c23.symm)
                · exact e_8_23 (c8.trans c23.symm)
              · exact e_12_15 (c12.trans c15.symm)
          · exact e_8_22 (c8.trans c22.symm)
      · exact e_1_3 (c1.trans c3.symm)
      · exact e_0_3 (c0.trans c3.symm)
    · exact e_0_1 (c0.trans c1.symm)

