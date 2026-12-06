import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27293

theorem fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

end PEqualNP.Outside.L_lib_27293

theorem PEqualNP.Outside.L_lib_27293 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 10), (0, 16), (0, 24), (1, 13), (1, 19), (2, 9), (2, 19), (2, 24), (3, 9), (3, 19), (3, 20), (4, 9), (4, 17), (4, 20), (4, 21), (5, 10), (5, 19), (5, 24), (6, 11), (6, 15), (6, 16), (7, 9), (7, 16), (7, 21), (8, 13), (8, 20), (8, 21), (8, 25), (9, 18), (10, 13), (10, 21), (10, 25), (11, 12), (11, 14), (11, 19), (12, 14), (12, 15), (13, 22), (14, 16), (14, 23), (15, 23), (16, 18), (16, 23), (17, 18), (17, 19), (18, 24), (19, 21), (19, 22), (19, 25), (20, 22)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  rintro ⟨col, hc⟩
  subst hE
  have fin3 := PEqualNP.Outside.L_lib_27293.fin3
  have e0 : col 0 ≠ col 1 := hc (0, 1) (by simp)
  have e1 : col 0 ≠ col 10 := hc (0, 10) (by simp)
  have e2 : col 0 ≠ col 16 := hc (0, 16) (by simp)
  have e3 : col 0 ≠ col 24 := hc (0, 24) (by simp)
  have e4 : col 1 ≠ col 13 := hc (1, 13) (by simp)
  have e5 : col 1 ≠ col 19 := hc (1, 19) (by simp)
  have e6 : col 2 ≠ col 9 := hc (2, 9) (by simp)
  have e7 : col 2 ≠ col 19 := hc (2, 19) (by simp)
  have e8 : col 2 ≠ col 24 := hc (2, 24) (by simp)
  have e9 : col 3 ≠ col 9 := hc (3, 9) (by simp)
  have e10 : col 3 ≠ col 19 := hc (3, 19) (by simp)
  have e11 : col 3 ≠ col 20 := hc (3, 20) (by simp)
  have e12 : col 4 ≠ col 9 := hc (4, 9) (by simp)
  have e13 : col 4 ≠ col 17 := hc (4, 17) (by simp)
  have e14 : col 4 ≠ col 20 := hc (4, 20) (by simp)
  have e15 : col 4 ≠ col 21 := hc (4, 21) (by simp)
  have e16 : col 5 ≠ col 10 := hc (5, 10) (by simp)
  have e17 : col 5 ≠ col 19 := hc (5, 19) (by simp)
  have e18 : col 5 ≠ col 24 := hc (5, 24) (by simp)
  have e19 : col 6 ≠ col 11 := hc (6, 11) (by simp)
  have e20 : col 6 ≠ col 15 := hc (6, 15) (by simp)
  have e21 : col 6 ≠ col 16 := hc (6, 16) (by simp)
  have e22 : col 7 ≠ col 9 := hc (7, 9) (by simp)
  have e23 : col 7 ≠ col 16 := hc (7, 16) (by simp)
  have e24 : col 7 ≠ col 21 := hc (7, 21) (by simp)
  have e25 : col 8 ≠ col 13 := hc (8, 13) (by simp)
  have e26 : col 8 ≠ col 20 := hc (8, 20) (by simp)
  have e27 : col 8 ≠ col 21 := hc (8, 21) (by simp)
  have e28 : col 8 ≠ col 25 := hc (8, 25) (by simp)
  have e29 : col 9 ≠ col 18 := hc (9, 18) (by simp)
  have e30 : col 10 ≠ col 13 := hc (10, 13) (by simp)
  have e31 : col 10 ≠ col 21 := hc (10, 21) (by simp)
  have e32 : col 10 ≠ col 25 := hc (10, 25) (by simp)
  have e33 : col 11 ≠ col 12 := hc (11, 12) (by simp)
  have e34 : col 11 ≠ col 14 := hc (11, 14) (by simp)
  have e35 : col 11 ≠ col 19 := hc (11, 19) (by simp)
  have e36 : col 12 ≠ col 14 := hc (12, 14) (by simp)
  have e37 : col 12 ≠ col 15 := hc (12, 15) (by simp)
  have e38 : col 13 ≠ col 22 := hc (13, 22) (by simp)
  have e39 : col 14 ≠ col 16 := hc (14, 16) (by simp)
  have e40 : col 14 ≠ col 23 := hc (14, 23) (by simp)
  have e41 : col 15 ≠ col 23 := hc (15, 23) (by simp)
  have e42 : col 16 ≠ col 18 := hc (16, 18) (by simp)
  have e43 : col 16 ≠ col 23 := hc (16, 23) (by simp)
  have e44 : col 17 ≠ col 18 := hc (17, 18) (by simp)
  have e45 : col 17 ≠ col 19 := hc (17, 19) (by simp)
  have e46 : col 18 ≠ col 24 := hc (18, 24) (by simp)
  have e47 : col 19 ≠ col 21 := hc (19, 21) (by simp)
  have e48 : col 19 ≠ col 22 := hc (19, 22) (by simp)
  have e49 : col 19 ≠ col 25 := hc (19, 25) (by simp)
  have e50 : col 20 ≠ col 22 := hc (20, 22) (by simp)
  rcases fin3 (col 19) with h19 | h19 | h19
  · rcases fin3 (col 21) with h21 | h21 | h21
    · exact e47 (h19.trans h21.symm)
    · rcases fin3 (col 10) with h10 | h10 | h10
      · rcases fin3 (col 0) with h0 | h0 | h0
        · exact e1 (h0.trans h10.symm)
        · rcases fin3 (col 1) with h1 | h1 | h1
          · exact e5 (h1.trans h19.symm)
          · exact e0 (h0.trans h1.symm)
          · rcases fin3 (col 13) with h13 | h13 | h13
            · exact e30 (h10.trans h13.symm)
            · rcases fin3 (col 22) with h22 | h22 | h22
              · exact e48 (h19.trans h22.symm)
              · exact e38 (h13.trans h22.symm)
              · rcases fin3 (col 16) with h16 | h16 | h16
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e23 (h7.trans h16.symm)
                  · exact e24 (h7.trans h21.symm)
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · exact e12 (h4.trans h9.symm)
                      · exact e15 (h4.trans h21.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e45 (h17.trans h19.symm)
                        · rcases fin3 (col 18) with h18 | h18 | h18
                          · exact e29 (h9.trans h18.symm)
                          · exact e44 (h17.trans h18.symm)
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 20) with h20 | h20 | h20
                                · exact e26 (h8.trans h20.symm)
                                · rcases fin3 (col 3) with h3 | h3 | h3
                                  · exact e9 (h3.trans h9.symm)
                                  · exact e11 (h3.trans h20.symm)
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · exact e35 (h11.trans h19.symm)
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact e39 (h14.trans h16.symm)
                                      · exact e34 (h11.trans h14.symm)
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · exact e21 (h6.trans h16.symm)
                                        · exact e19 (h6.trans h11.symm)
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e37 (h12.trans h15.symm)
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e43 (h16.trans h23.symm)
                                              · exact e41 (h15.trans h23.symm)
                                              · exact e40 (h14.trans h23.symm)
                                            · exact e20 (h6.trans h15.symm)
                                          · exact e33 (h11.trans h12.symm)
                                          · exact e36 (h12.trans h14.symm)
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact e39 (h14.trans h16.symm)
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · exact e21 (h6.trans h16.symm)
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e37 (h12.trans h15.symm)
                                            · exact e20 (h6.trans h15.symm)
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e43 (h16.trans h23.symm)
                                              · exact e40 (h14.trans h23.symm)
                                              · exact e41 (h15.trans h23.symm)
                                          · exact e36 (h12.trans h14.symm)
                                          · exact e33 (h11.trans h12.symm)
                                        · exact e19 (h6.trans h11.symm)
                                      · exact e34 (h11.trans h14.symm)
                                · exact e14 (h4.trans h20.symm)
                              · exact e25 (h8.trans h13.symm)
                              · rcases fin3 (col 25) with h25 | h25 | h25
                                · exact e32 (h10.trans h25.symm)
                                · rcases fin3 (col 11) with h11 | h11 | h11
                                  · exact e35 (h11.trans h19.symm)
                                  · rcases fin3 (col 14) with h14 | h14 | h14
                                    · exact e39 (h14.trans h16.symm)
                                    · exact e34 (h11.trans h14.symm)
                                    · rcases fin3 (col 6) with h6 | h6 | h6
                                      · exact e21 (h6.trans h16.symm)
                                      · exact e19 (h6.trans h11.symm)
                                      · rcases fin3 (col 12) with h12 | h12 | h12
                                        · rcases fin3 (col 15) with h15 | h15 | h15
                                          · exact e37 (h12.trans h15.symm)
                                          · rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact e43 (h16.trans h23.symm)
                                            · exact e41 (h15.trans h23.symm)
                                            · exact e40 (h14.trans h23.symm)
                                          · exact e20 (h6.trans h15.symm)
                                        · exact e33 (h11.trans h12.symm)
                                        · exact e36 (h12.trans h14.symm)
                                  · rcases fin3 (col 14) with h14 | h14 | h14
                                    · exact e39 (h14.trans h16.symm)
                                    · rcases fin3 (col 6) with h6 | h6 | h6
                                      · exact e21 (h6.trans h16.symm)
                                      · rcases fin3 (col 12) with h12 | h12 | h12
                                        · rcases fin3 (col 15) with h15 | h15 | h15
                                          · exact e37 (h12.trans h15.symm)
                                          · exact e20 (h6.trans h15.symm)
                                          · rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact e43 (h16.trans h23.symm)
                                            · exact e40 (h14.trans h23.symm)
                                            · exact e41 (h15.trans h23.symm)
                                        · exact e36 (h12.trans h14.symm)
                                        · exact e33 (h11.trans h12.symm)
                                      · exact e19 (h6.trans h11.symm)
                                    · exact e34 (h11.trans h14.symm)
                                · exact e28 (h8.trans h25.symm)
                            · exact e3 (h0.trans h24.symm)
                            · exact e46 (h18.trans h24.symm)
                        · exact e13 (h4.trans h17.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e42 (h16.trans h18.symm)
                      · exact e29 (h9.trans h18.symm)
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e7 (h2.trans h19.symm)
                          · exact e6 (h2.trans h9.symm)
                          · rcases fin3 (col 3) with h3 | h3 | h3
                            · exact e10 (h3.trans h19.symm)
                            · exact e9 (h3.trans h9.symm)
                            · rcases fin3 (col 17) with h17 | h17 | h17
                              · exact e45 (h17.trans h19.symm)
                              · rcases fin3 (col 4) with h4 | h4 | h4
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · exact e14 (h4.trans h20.symm)
                                  · rcases fin3 (col 8) with h8 | h8 | h8
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · exact e35 (h11.trans h19.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e39 (h14.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e21 (h6.trans h16.symm)
                                          · exact e19 (h6.trans h11.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e37 (h12.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                              · exact e20 (h6.trans h15.symm)
                                            · exact e33 (h11.trans h12.symm)
                                            · exact e36 (h12.trans h14.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e21 (h6.trans h16.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e37 (h12.trans h15.symm)
                                              · exact e20 (h6.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                            · exact e36 (h12.trans h14.symm)
                                            · exact e33 (h11.trans h12.symm)
                                          · exact e19 (h6.trans h11.symm)
                                        · exact e34 (h11.trans h14.symm)
                                    · exact e25 (h8.trans h13.symm)
                                    · rcases fin3 (col 25) with h25 | h25 | h25
                                      · exact e32 (h10.trans h25.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e35 (h11.trans h19.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e39 (h14.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e21 (h6.trans h16.symm)
                                            · exact e19 (h6.trans h11.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e37 (h12.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                · exact e20 (h6.trans h15.symm)
                                              · exact e33 (h11.trans h12.symm)
                                              · exact e36 (h12.trans h14.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e39 (h14.trans h16.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e21 (h6.trans h16.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e37 (h12.trans h15.symm)
                                                · exact e20 (h6.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                              · exact e36 (h12.trans h14.symm)
                                              · exact e33 (h11.trans h12.symm)
                                            · exact e19 (h6.trans h11.symm)
                                          · exact e34 (h11.trans h14.symm)
                                      · exact e28 (h8.trans h25.symm)
                                  · exact e11 (h3.trans h20.symm)
                                · exact e12 (h4.trans h9.symm)
                                · rcases fin3 (col 8) with h8 | h8 | h8
                                  · rcases fin3 (col 20) with h20 | h20 | h20
                                    · exact e26 (h8.trans h20.symm)
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · exact e35 (h11.trans h19.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e39 (h14.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e21 (h6.trans h16.symm)
                                          · exact e19 (h6.trans h11.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e37 (h12.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                              · exact e20 (h6.trans h15.symm)
                                            · exact e33 (h11.trans h12.symm)
                                            · exact e36 (h12.trans h14.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e21 (h6.trans h16.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e37 (h12.trans h15.symm)
                                              · exact e20 (h6.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                            · exact e36 (h12.trans h14.symm)
                                            · exact e33 (h11.trans h12.symm)
                                          · exact e19 (h6.trans h11.symm)
                                        · exact e34 (h11.trans h14.symm)
                                    · exact e11 (h3.trans h20.symm)
                                  · exact e25 (h8.trans h13.symm)
                                  · rcases fin3 (col 25) with h25 | h25 | h25
                                    · exact e32 (h10.trans h25.symm)
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · exact e35 (h11.trans h19.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e39 (h14.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e21 (h6.trans h16.symm)
                                          · exact e19 (h6.trans h11.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e37 (h12.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                              · exact e20 (h6.trans h15.symm)
                                            · exact e33 (h11.trans h12.symm)
                                            · exact e36 (h12.trans h14.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e21 (h6.trans h16.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e37 (h12.trans h15.symm)
                                              · exact e20 (h6.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                            · exact e36 (h12.trans h14.symm)
                                            · exact e33 (h11.trans h12.symm)
                                          · exact e19 (h6.trans h11.symm)
                                        · exact e34 (h11.trans h14.symm)
                                    · exact e28 (h8.trans h25.symm)
                              · exact e44 (h17.trans h18.symm)
                        · exact e3 (h0.trans h24.symm)
                        · exact e46 (h18.trans h24.symm)
                    · exact e22 (h7.trans h9.symm)
                · exact e2 (h0.trans h16.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · exact e22 (h7.trans h9.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · exact e46 (h18.trans h24.symm)
                        · exact e3 (h0.trans h24.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e7 (h2.trans h19.symm)
                          · exact e6 (h2.trans h9.symm)
                          · exact e8 (h2.trans h24.symm)
                      · exact e29 (h9.trans h18.symm)
                      · exact e42 (h16.trans h18.symm)
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · exact e14 (h4.trans h20.symm)
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e10 (h3.trans h19.symm)
                          · exact e11 (h3.trans h20.symm)
                          · exact e9 (h3.trans h9.symm)
                        · exact e50 (h20.trans h22.symm)
                      · exact e15 (h4.trans h21.symm)
                      · exact e12 (h4.trans h9.symm)
                  · exact e24 (h7.trans h21.symm)
                  · exact e23 (h7.trans h16.symm)
            · exact e4 (h1.trans h13.symm)
        · rcases fin3 (col 1) with h1 | h1 | h1
          · exact e5 (h1.trans h19.symm)
          · rcases fin3 (col 13) with h13 | h13 | h13
            · exact e30 (h10.trans h13.symm)
            · exact e4 (h1.trans h13.symm)
            · rcases fin3 (col 8) with h8 | h8 | h8
              · rcases fin3 (col 22) with h22 | h22 | h22
                · exact e48 (h19.trans h22.symm)
                · rcases fin3 (col 20) with h20 | h20 | h20
                  · exact e26 (h8.trans h20.symm)
                  · exact e50 (h20.trans h22.symm)
                  · rcases fin3 (col 4) with h4 | h4 | h4
                    · rcases fin3 (col 3) with h3 | h3 | h3
                      · exact e10 (h3.trans h19.symm)
                      · rcases fin3 (col 9) with h9 | h9 | h9
                        · exact e12 (h4.trans h9.symm)
                        · exact e9 (h3.trans h9.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e7 (h2.trans h19.symm)
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · rcases fin3 (col 18) with h18 | h18 | h18
                              · exact e46 (h18.trans h24.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 7) with h7 | h7 | h7
                                  · exact e23 (h7.trans h16.symm)
                                  · exact e24 (h7.trans h21.symm)
                                  · exact e22 (h7.trans h9.symm)
                                · exact e42 (h16.trans h18.symm)
                                · exact e2 (h0.trans h16.symm)
                              · exact e29 (h9.trans h18.symm)
                            · exact e8 (h2.trans h24.symm)
                            · exact e3 (h0.trans h24.symm)
                          · exact e6 (h2.trans h9.symm)
                      · exact e11 (h3.trans h20.symm)
                    · exact e15 (h4.trans h21.symm)
                    · exact e14 (h4.trans h20.symm)
                · exact e38 (h13.trans h22.symm)
              · exact e27 (h8.trans h21.symm)
              · exact e25 (h8.trans h13.symm)
          · exact e0 (h0.trans h1.symm)
      · exact e31 (h10.trans h21.symm)
      · rcases fin3 (col 5) with h5 | h5 | h5
        · exact e17 (h5.trans h19.symm)
        · rcases fin3 (col 25) with h25 | h25 | h25
          · exact e49 (h19.trans h25.symm)
          · rcases fin3 (col 0) with h0 | h0 | h0
            · rcases fin3 (col 24) with h24 | h24 | h24
              · exact e3 (h0.trans h24.symm)
              · exact e18 (h5.trans h24.symm)
              · rcases fin3 (col 2) with h2 | h2 | h2
                · exact e7 (h2.trans h19.symm)
                · rcases fin3 (col 16) with h16 | h16 | h16
                  · exact e2 (h0.trans h16.symm)
                  · rcases fin3 (col 18) with h18 | h18 | h18
                    · rcases fin3 (col 9) with h9 | h9 | h9
                      · exact e29 (h9.trans h18.symm)
                      · exact e6 (h2.trans h9.symm)
                      · rcases fin3 (col 4) with h4 | h4 | h4
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e10 (h3.trans h19.symm)
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · exact e14 (h4.trans h20.symm)
                            · exact e11 (h3.trans h20.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · exact e25 (h8.trans h13.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e48 (h19.trans h22.symm)
                                  · exact e38 (h13.trans h22.symm)
                                  · exact e50 (h20.trans h22.symm)
                                · exact e30 (h10.trans h13.symm)
                              · exact e27 (h8.trans h21.symm)
                              · exact e26 (h8.trans h20.symm)
                          · exact e9 (h3.trans h9.symm)
                        · exact e15 (h4.trans h21.symm)
                        · exact e12 (h4.trans h9.symm)
                    · exact e42 (h16.trans h18.symm)
                    · exact e46 (h18.trans h24.symm)
                  · rcases fin3 (col 7) with h7 | h7 | h7
                    · rcases fin3 (col 9) with h9 | h9 | h9
                      · exact e22 (h7.trans h9.symm)
                      · exact e6 (h2.trans h9.symm)
                      · rcases fin3 (col 4) with h4 | h4 | h4
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e10 (h3.trans h19.symm)
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · exact e14 (h4.trans h20.symm)
                            · exact e11 (h3.trans h20.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · exact e25 (h8.trans h13.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e48 (h19.trans h22.symm)
                                  · exact e38 (h13.trans h22.symm)
                                  · exact e50 (h20.trans h22.symm)
                                · exact e30 (h10.trans h13.symm)
                              · exact e27 (h8.trans h21.symm)
                              · exact e26 (h8.trans h20.symm)
                          · exact e9 (h3.trans h9.symm)
                        · exact e15 (h4.trans h21.symm)
                        · exact e12 (h4.trans h9.symm)
                    · exact e24 (h7.trans h21.symm)
                    · exact e23 (h7.trans h16.symm)
                · exact e8 (h2.trans h24.symm)
            · rcases fin3 (col 1) with h1 | h1 | h1
              · exact e5 (h1.trans h19.symm)
              · exact e0 (h0.trans h1.symm)
              · rcases fin3 (col 16) with h16 | h16 | h16
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e23 (h7.trans h16.symm)
                  · exact e24 (h7.trans h21.symm)
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · exact e12 (h4.trans h9.symm)
                      · exact e15 (h4.trans h21.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e45 (h17.trans h19.symm)
                        · rcases fin3 (col 18) with h18 | h18 | h18
                          · exact e29 (h9.trans h18.symm)
                          · exact e44 (h17.trans h18.symm)
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · exact e25 (h8.trans h13.symm)
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · exact e26 (h8.trans h20.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e9 (h3.trans h9.symm)
                                    · exact e11 (h3.trans h20.symm)
                                    · rcases fin3 (col 22) with h22 | h22 | h22
                                      · exact e48 (h19.trans h22.symm)
                                      · exact e38 (h13.trans h22.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e35 (h11.trans h19.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e39 (h14.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e21 (h6.trans h16.symm)
                                            · exact e19 (h6.trans h11.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e37 (h12.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                · exact e20 (h6.trans h15.symm)
                                              · exact e33 (h11.trans h12.symm)
                                              · exact e36 (h12.trans h14.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e39 (h14.trans h16.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e21 (h6.trans h16.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e37 (h12.trans h15.symm)
                                                · exact e20 (h6.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                              · exact e36 (h12.trans h14.symm)
                                              · exact e33 (h11.trans h12.symm)
                                            · exact e19 (h6.trans h11.symm)
                                          · exact e34 (h11.trans h14.symm)
                                  · exact e14 (h4.trans h20.symm)
                                · exact e4 (h1.trans h13.symm)
                              · exact e27 (h8.trans h21.symm)
                              · rcases fin3 (col 11) with h11 | h11 | h11
                                · exact e35 (h11.trans h19.symm)
                                · rcases fin3 (col 14) with h14 | h14 | h14
                                  · exact e39 (h14.trans h16.symm)
                                  · exact e34 (h11.trans h14.symm)
                                  · rcases fin3 (col 6) with h6 | h6 | h6
                                    · exact e21 (h6.trans h16.symm)
                                    · exact e19 (h6.trans h11.symm)
                                    · rcases fin3 (col 12) with h12 | h12 | h12
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e37 (h12.trans h15.symm)
                                        · rcases fin3 (col 23) with h23 | h23 | h23
                                          · exact e43 (h16.trans h23.symm)
                                          · exact e41 (h15.trans h23.symm)
                                          · exact e40 (h14.trans h23.symm)
                                        · exact e20 (h6.trans h15.symm)
                                      · exact e33 (h11.trans h12.symm)
                                      · exact e36 (h12.trans h14.symm)
                                · rcases fin3 (col 14) with h14 | h14 | h14
                                  · exact e39 (h14.trans h16.symm)
                                  · rcases fin3 (col 6) with h6 | h6 | h6
                                    · exact e21 (h6.trans h16.symm)
                                    · rcases fin3 (col 12) with h12 | h12 | h12
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e37 (h12.trans h15.symm)
                                        · exact e20 (h6.trans h15.symm)
                                        · rcases fin3 (col 23) with h23 | h23 | h23
                                          · exact e43 (h16.trans h23.symm)
                                          · exact e40 (h14.trans h23.symm)
                                          · exact e41 (h15.trans h23.symm)
                                      · exact e36 (h12.trans h14.symm)
                                      · exact e33 (h11.trans h12.symm)
                                    · exact e19 (h6.trans h11.symm)
                                  · exact e34 (h11.trans h14.symm)
                            · exact e3 (h0.trans h24.symm)
                            · exact e46 (h18.trans h24.symm)
                        · exact e13 (h4.trans h17.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e42 (h16.trans h18.symm)
                      · exact e29 (h9.trans h18.symm)
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e7 (h2.trans h19.symm)
                          · exact e6 (h2.trans h9.symm)
                          · rcases fin3 (col 3) with h3 | h3 | h3
                            · exact e10 (h3.trans h19.symm)
                            · exact e9 (h3.trans h9.symm)
                            · rcases fin3 (col 17) with h17 | h17 | h17
                              · exact e45 (h17.trans h19.symm)
                              · rcases fin3 (col 4) with h4 | h4 | h4
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · exact e14 (h4.trans h20.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e48 (h19.trans h22.symm)
                                    · exact e50 (h20.trans h22.symm)
                                    · rcases fin3 (col 8) with h8 | h8 | h8
                                      · rcases fin3 (col 13) with h13 | h13 | h13
                                        · exact e25 (h8.trans h13.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e35 (h11.trans h19.symm)
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact e39 (h14.trans h16.symm)
                                            · exact e34 (h11.trans h14.symm)
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact e21 (h6.trans h16.symm)
                                              · exact e19 (h6.trans h11.symm)
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · exact e37 (h12.trans h15.symm)
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e43 (h16.trans h23.symm)
                                                    · exact e41 (h15.trans h23.symm)
                                                    · exact e40 (h14.trans h23.symm)
                                                  · exact e20 (h6.trans h15.symm)
                                                · exact e33 (h11.trans h12.symm)
                                                · exact e36 (h12.trans h14.symm)
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact e39 (h14.trans h16.symm)
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact e21 (h6.trans h16.symm)
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · exact e37 (h12.trans h15.symm)
                                                  · exact e20 (h6.trans h15.symm)
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e43 (h16.trans h23.symm)
                                                    · exact e40 (h14.trans h23.symm)
                                                    · exact e41 (h15.trans h23.symm)
                                                · exact e36 (h12.trans h14.symm)
                                                · exact e33 (h11.trans h12.symm)
                                              · exact e19 (h6.trans h11.symm)
                                            · exact e34 (h11.trans h14.symm)
                                        · exact e4 (h1.trans h13.symm)
                                      · exact e26 (h8.trans h20.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e35 (h11.trans h19.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e39 (h14.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e21 (h6.trans h16.symm)
                                            · exact e19 (h6.trans h11.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e37 (h12.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                · exact e20 (h6.trans h15.symm)
                                              · exact e33 (h11.trans h12.symm)
                                              · exact e36 (h12.trans h14.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e39 (h14.trans h16.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e21 (h6.trans h16.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e37 (h12.trans h15.symm)
                                                · exact e20 (h6.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                              · exact e36 (h12.trans h14.symm)
                                              · exact e33 (h11.trans h12.symm)
                                            · exact e19 (h6.trans h11.symm)
                                          · exact e34 (h11.trans h14.symm)
                                  · exact e11 (h3.trans h20.symm)
                                · exact e12 (h4.trans h9.symm)
                                · rcases fin3 (col 8) with h8 | h8 | h8
                                  · rcases fin3 (col 13) with h13 | h13 | h13
                                    · exact e25 (h8.trans h13.symm)
                                    · rcases fin3 (col 20) with h20 | h20 | h20
                                      · exact e26 (h8.trans h20.symm)
                                      · rcases fin3 (col 22) with h22 | h22 | h22
                                        · exact e48 (h19.trans h22.symm)
                                        · exact e38 (h13.trans h22.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e35 (h11.trans h19.symm)
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact e39 (h14.trans h16.symm)
                                            · exact e34 (h11.trans h14.symm)
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact e21 (h6.trans h16.symm)
                                              · exact e19 (h6.trans h11.symm)
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · exact e37 (h12.trans h15.symm)
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e43 (h16.trans h23.symm)
                                                    · exact e41 (h15.trans h23.symm)
                                                    · exact e40 (h14.trans h23.symm)
                                                  · exact e20 (h6.trans h15.symm)
                                                · exact e33 (h11.trans h12.symm)
                                                · exact e36 (h12.trans h14.symm)
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact e39 (h14.trans h16.symm)
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact e21 (h6.trans h16.symm)
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · exact e37 (h12.trans h15.symm)
                                                  · exact e20 (h6.trans h15.symm)
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e43 (h16.trans h23.symm)
                                                    · exact e40 (h14.trans h23.symm)
                                                    · exact e41 (h15.trans h23.symm)
                                                · exact e36 (h12.trans h14.symm)
                                                · exact e33 (h11.trans h12.symm)
                                              · exact e19 (h6.trans h11.symm)
                                            · exact e34 (h11.trans h14.symm)
                                      · exact e11 (h3.trans h20.symm)
                                    · exact e4 (h1.trans h13.symm)
                                  · exact e27 (h8.trans h21.symm)
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · exact e35 (h11.trans h19.symm)
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact e39 (h14.trans h16.symm)
                                      · exact e34 (h11.trans h14.symm)
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · exact e21 (h6.trans h16.symm)
                                        · exact e19 (h6.trans h11.symm)
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e37 (h12.trans h15.symm)
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e43 (h16.trans h23.symm)
                                              · exact e41 (h15.trans h23.symm)
                                              · exact e40 (h14.trans h23.symm)
                                            · exact e20 (h6.trans h15.symm)
                                          · exact e33 (h11.trans h12.symm)
                                          · exact e36 (h12.trans h14.symm)
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact e39 (h14.trans h16.symm)
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · exact e21 (h6.trans h16.symm)
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e37 (h12.trans h15.symm)
                                            · exact e20 (h6.trans h15.symm)
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e43 (h16.trans h23.symm)
                                              · exact e40 (h14.trans h23.symm)
                                              · exact e41 (h15.trans h23.symm)
                                          · exact e36 (h12.trans h14.symm)
                                          · exact e33 (h11.trans h12.symm)
                                        · exact e19 (h6.trans h11.symm)
                                      · exact e34 (h11.trans h14.symm)
                              · exact e44 (h17.trans h18.symm)
                        · exact e3 (h0.trans h24.symm)
                        · exact e46 (h18.trans h24.symm)
                    · exact e22 (h7.trans h9.symm)
                · exact e2 (h0.trans h16.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · exact e22 (h7.trans h9.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · exact e46 (h18.trans h24.symm)
                        · exact e3 (h0.trans h24.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e7 (h2.trans h19.symm)
                          · exact e6 (h2.trans h9.symm)
                          · exact e8 (h2.trans h24.symm)
                      · exact e29 (h9.trans h18.symm)
                      · exact e42 (h16.trans h18.symm)
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · rcases fin3 (col 2) with h2 | h2 | h2
                        · exact e7 (h2.trans h19.symm)
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e10 (h3.trans h19.symm)
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · exact e14 (h4.trans h20.symm)
                            · exact e11 (h3.trans h20.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · exact e25 (h8.trans h13.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e48 (h19.trans h22.symm)
                                  · exact e38 (h13.trans h22.symm)
                                  · exact e50 (h20.trans h22.symm)
                                · exact e4 (h1.trans h13.symm)
                              · exact e27 (h8.trans h21.symm)
                              · exact e26 (h8.trans h20.symm)
                          · exact e9 (h3.trans h9.symm)
                        · exact e6 (h2.trans h9.symm)
                      · exact e15 (h4.trans h21.symm)
                      · exact e12 (h4.trans h9.symm)
                  · exact e24 (h7.trans h21.symm)
                  · exact e23 (h7.trans h16.symm)
            · exact e1 (h0.trans h10.symm)
          · exact e32 (h10.trans h25.symm)
        · exact e16 (h5.trans h10.symm)
    · rcases fin3 (col 10) with h10 | h10 | h10
      · rcases fin3 (col 0) with h0 | h0 | h0
        · exact e1 (h0.trans h10.symm)
        · rcases fin3 (col 1) with h1 | h1 | h1
          · exact e5 (h1.trans h19.symm)
          · exact e0 (h0.trans h1.symm)
          · rcases fin3 (col 13) with h13 | h13 | h13
            · exact e30 (h10.trans h13.symm)
            · rcases fin3 (col 8) with h8 | h8 | h8
              · rcases fin3 (col 22) with h22 | h22 | h22
                · exact e48 (h19.trans h22.symm)
                · exact e38 (h13.trans h22.symm)
                · rcases fin3 (col 20) with h20 | h20 | h20
                  · exact e26 (h8.trans h20.symm)
                  · rcases fin3 (col 4) with h4 | h4 | h4
                    · rcases fin3 (col 3) with h3 | h3 | h3
                      · exact e10 (h3.trans h19.symm)
                      · exact e11 (h3.trans h20.symm)
                      · rcases fin3 (col 9) with h9 | h9 | h9
                        · exact e12 (h4.trans h9.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e7 (h2.trans h19.symm)
                          · exact e6 (h2.trans h9.symm)
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · rcases fin3 (col 18) with h18 | h18 | h18
                              · exact e46 (h18.trans h24.symm)
                              · exact e29 (h9.trans h18.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 7) with h7 | h7 | h7
                                  · exact e23 (h7.trans h16.symm)
                                  · exact e22 (h7.trans h9.symm)
                                  · exact e24 (h7.trans h21.symm)
                                · exact e2 (h0.trans h16.symm)
                                · exact e42 (h16.trans h18.symm)
                            · exact e3 (h0.trans h24.symm)
                            · exact e8 (h2.trans h24.symm)
                        · exact e9 (h3.trans h9.symm)
                    · exact e14 (h4.trans h20.symm)
                    · exact e15 (h4.trans h21.symm)
                  · exact e50 (h20.trans h22.symm)
              · exact e25 (h8.trans h13.symm)
              · exact e27 (h8.trans h21.symm)
            · exact e4 (h1.trans h13.symm)
        · rcases fin3 (col 1) with h1 | h1 | h1
          · exact e5 (h1.trans h19.symm)
          · rcases fin3 (col 13) with h13 | h13 | h13
            · exact e30 (h10.trans h13.symm)
            · exact e4 (h1.trans h13.symm)
            · rcases fin3 (col 22) with h22 | h22 | h22
              · exact e48 (h19.trans h22.symm)
              · rcases fin3 (col 16) with h16 | h16 | h16
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e23 (h7.trans h16.symm)
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · exact e12 (h4.trans h9.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e45 (h17.trans h19.symm)
                        · exact e13 (h4.trans h17.symm)
                        · rcases fin3 (col 18) with h18 | h18 | h18
                          · exact e29 (h9.trans h18.symm)
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 20) with h20 | h20 | h20
                                · exact e26 (h8.trans h20.symm)
                                · exact e14 (h4.trans h20.symm)
                                · rcases fin3 (col 3) with h3 | h3 | h3
                                  · exact e9 (h3.trans h9.symm)
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · exact e35 (h11.trans h19.symm)
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact e39 (h14.trans h16.symm)
                                      · exact e34 (h11.trans h14.symm)
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · exact e21 (h6.trans h16.symm)
                                        · exact e19 (h6.trans h11.symm)
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e37 (h12.trans h15.symm)
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e43 (h16.trans h23.symm)
                                              · exact e41 (h15.trans h23.symm)
                                              · exact e40 (h14.trans h23.symm)
                                            · exact e20 (h6.trans h15.symm)
                                          · exact e33 (h11.trans h12.symm)
                                          · exact e36 (h12.trans h14.symm)
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact e39 (h14.trans h16.symm)
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · exact e21 (h6.trans h16.symm)
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e37 (h12.trans h15.symm)
                                            · exact e20 (h6.trans h15.symm)
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e43 (h16.trans h23.symm)
                                              · exact e40 (h14.trans h23.symm)
                                              · exact e41 (h15.trans h23.symm)
                                          · exact e36 (h12.trans h14.symm)
                                          · exact e33 (h11.trans h12.symm)
                                        · exact e19 (h6.trans h11.symm)
                                      · exact e34 (h11.trans h14.symm)
                                  · exact e11 (h3.trans h20.symm)
                              · rcases fin3 (col 25) with h25 | h25 | h25
                                · exact e32 (h10.trans h25.symm)
                                · exact e28 (h8.trans h25.symm)
                                · rcases fin3 (col 11) with h11 | h11 | h11
                                  · exact e35 (h11.trans h19.symm)
                                  · rcases fin3 (col 14) with h14 | h14 | h14
                                    · exact e39 (h14.trans h16.symm)
                                    · exact e34 (h11.trans h14.symm)
                                    · rcases fin3 (col 6) with h6 | h6 | h6
                                      · exact e21 (h6.trans h16.symm)
                                      · exact e19 (h6.trans h11.symm)
                                      · rcases fin3 (col 12) with h12 | h12 | h12
                                        · rcases fin3 (col 15) with h15 | h15 | h15
                                          · exact e37 (h12.trans h15.symm)
                                          · rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact e43 (h16.trans h23.symm)
                                            · exact e41 (h15.trans h23.symm)
                                            · exact e40 (h14.trans h23.symm)
                                          · exact e20 (h6.trans h15.symm)
                                        · exact e33 (h11.trans h12.symm)
                                        · exact e36 (h12.trans h14.symm)
                                  · rcases fin3 (col 14) with h14 | h14 | h14
                                    · exact e39 (h14.trans h16.symm)
                                    · rcases fin3 (col 6) with h6 | h6 | h6
                                      · exact e21 (h6.trans h16.symm)
                                      · rcases fin3 (col 12) with h12 | h12 | h12
                                        · rcases fin3 (col 15) with h15 | h15 | h15
                                          · exact e37 (h12.trans h15.symm)
                                          · exact e20 (h6.trans h15.symm)
                                          · rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact e43 (h16.trans h23.symm)
                                            · exact e40 (h14.trans h23.symm)
                                            · exact e41 (h15.trans h23.symm)
                                        · exact e36 (h12.trans h14.symm)
                                        · exact e33 (h11.trans h12.symm)
                                      · exact e19 (h6.trans h11.symm)
                                    · exact e34 (h11.trans h14.symm)
                              · exact e25 (h8.trans h13.symm)
                            · exact e46 (h18.trans h24.symm)
                            · exact e3 (h0.trans h24.symm)
                          · exact e44 (h17.trans h18.symm)
                      · exact e15 (h4.trans h21.symm)
                    · exact e22 (h7.trans h9.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e42 (h16.trans h18.symm)
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e7 (h2.trans h19.symm)
                          · rcases fin3 (col 3) with h3 | h3 | h3
                            · exact e10 (h3.trans h19.symm)
                            · rcases fin3 (col 17) with h17 | h17 | h17
                              · exact e45 (h17.trans h19.symm)
                              · exact e44 (h17.trans h18.symm)
                              · rcases fin3 (col 4) with h4 | h4 | h4
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · exact e14 (h4.trans h20.symm)
                                  · exact e11 (h3.trans h20.symm)
                                  · rcases fin3 (col 8) with h8 | h8 | h8
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · exact e35 (h11.trans h19.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e39 (h14.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e21 (h6.trans h16.symm)
                                          · exact e19 (h6.trans h11.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e37 (h12.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                              · exact e20 (h6.trans h15.symm)
                                            · exact e33 (h11.trans h12.symm)
                                            · exact e36 (h12.trans h14.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e21 (h6.trans h16.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e37 (h12.trans h15.symm)
                                              · exact e20 (h6.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                            · exact e36 (h12.trans h14.symm)
                                            · exact e33 (h11.trans h12.symm)
                                          · exact e19 (h6.trans h11.symm)
                                        · exact e34 (h11.trans h14.symm)
                                    · rcases fin3 (col 25) with h25 | h25 | h25
                                      · exact e32 (h10.trans h25.symm)
                                      · exact e28 (h8.trans h25.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e35 (h11.trans h19.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e39 (h14.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e21 (h6.trans h16.symm)
                                            · exact e19 (h6.trans h11.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e37 (h12.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                · exact e20 (h6.trans h15.symm)
                                              · exact e33 (h11.trans h12.symm)
                                              · exact e36 (h12.trans h14.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e39 (h14.trans h16.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e21 (h6.trans h16.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e37 (h12.trans h15.symm)
                                                · exact e20 (h6.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                              · exact e36 (h12.trans h14.symm)
                                              · exact e33 (h11.trans h12.symm)
                                            · exact e19 (h6.trans h11.symm)
                                          · exact e34 (h11.trans h14.symm)
                                    · exact e25 (h8.trans h13.symm)
                                · rcases fin3 (col 8) with h8 | h8 | h8
                                  · rcases fin3 (col 20) with h20 | h20 | h20
                                    · exact e26 (h8.trans h20.symm)
                                    · exact e11 (h3.trans h20.symm)
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · exact e35 (h11.trans h19.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e39 (h14.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e21 (h6.trans h16.symm)
                                          · exact e19 (h6.trans h11.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e37 (h12.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                              · exact e20 (h6.trans h15.symm)
                                            · exact e33 (h11.trans h12.symm)
                                            · exact e36 (h12.trans h14.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e21 (h6.trans h16.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e37 (h12.trans h15.symm)
                                              · exact e20 (h6.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                            · exact e36 (h12.trans h14.symm)
                                            · exact e33 (h11.trans h12.symm)
                                          · exact e19 (h6.trans h11.symm)
                                        · exact e34 (h11.trans h14.symm)
                                  · rcases fin3 (col 25) with h25 | h25 | h25
                                    · exact e32 (h10.trans h25.symm)
                                    · exact e28 (h8.trans h25.symm)
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · exact e35 (h11.trans h19.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e39 (h14.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e21 (h6.trans h16.symm)
                                          · exact e19 (h6.trans h11.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e37 (h12.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                              · exact e20 (h6.trans h15.symm)
                                            · exact e33 (h11.trans h12.symm)
                                            · exact e36 (h12.trans h14.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e21 (h6.trans h16.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e37 (h12.trans h15.symm)
                                              · exact e20 (h6.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                            · exact e36 (h12.trans h14.symm)
                                            · exact e33 (h11.trans h12.symm)
                                          · exact e19 (h6.trans h11.symm)
                                        · exact e34 (h11.trans h14.symm)
                                  · exact e25 (h8.trans h13.symm)
                                · exact e12 (h4.trans h9.symm)
                            · exact e9 (h3.trans h9.symm)
                          · exact e6 (h2.trans h9.symm)
                        · exact e46 (h18.trans h24.symm)
                        · exact e3 (h0.trans h24.symm)
                      · exact e29 (h9.trans h18.symm)
                  · exact e24 (h7.trans h21.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · exact e22 (h7.trans h9.symm)
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · exact e14 (h4.trans h20.symm)
                        · exact e50 (h20.trans h22.symm)
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e10 (h3.trans h19.symm)
                          · exact e9 (h3.trans h9.symm)
                          · exact e11 (h3.trans h20.symm)
                      · exact e12 (h4.trans h9.symm)
                      · exact e15 (h4.trans h21.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · exact e46 (h18.trans h24.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e7 (h2.trans h19.symm)
                          · exact e8 (h2.trans h24.symm)
                          · exact e6 (h2.trans h9.symm)
                        · exact e3 (h0.trans h24.symm)
                      · exact e42 (h16.trans h18.symm)
                      · exact e29 (h9.trans h18.symm)
                  · exact e23 (h7.trans h16.symm)
                  · exact e24 (h7.trans h21.symm)
                · exact e2 (h0.trans h16.symm)
              · exact e38 (h13.trans h22.symm)
          · exact e0 (h0.trans h1.symm)
      · rcases fin3 (col 5) with h5 | h5 | h5
        · exact e17 (h5.trans h19.symm)
        · exact e16 (h5.trans h10.symm)
        · rcases fin3 (col 25) with h25 | h25 | h25
          · exact e49 (h19.trans h25.symm)
          · exact e32 (h10.trans h25.symm)
          · rcases fin3 (col 0) with h0 | h0 | h0
            · rcases fin3 (col 24) with h24 | h24 | h24
              · exact e3 (h0.trans h24.symm)
              · rcases fin3 (col 2) with h2 | h2 | h2
                · exact e7 (h2.trans h19.symm)
                · exact e8 (h2.trans h24.symm)
                · rcases fin3 (col 16) with h16 | h16 | h16
                  · exact e2 (h0.trans h16.symm)
                  · rcases fin3 (col 7) with h7 | h7 | h7
                    · rcases fin3 (col 9) with h9 | h9 | h9
                      · exact e22 (h7.trans h9.symm)
                      · rcases fin3 (col 4) with h4 | h4 | h4
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e10 (h3.trans h19.symm)
                          · exact e9 (h3.trans h9.symm)
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · exact e14 (h4.trans h20.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · exact e25 (h8.trans h13.symm)
                                · exact e30 (h10.trans h13.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e48 (h19.trans h22.symm)
                                  · exact e50 (h20.trans h22.symm)
                                  · exact e38 (h13.trans h22.symm)
                              · exact e26 (h8.trans h20.symm)
                              · exact e27 (h8.trans h21.symm)
                            · exact e11 (h3.trans h20.symm)
                        · exact e12 (h4.trans h9.symm)
                        · exact e15 (h4.trans h21.symm)
                      · exact e6 (h2.trans h9.symm)
                    · exact e23 (h7.trans h16.symm)
                    · exact e24 (h7.trans h21.symm)
                  · rcases fin3 (col 18) with h18 | h18 | h18
                    · rcases fin3 (col 9) with h9 | h9 | h9
                      · exact e29 (h9.trans h18.symm)
                      · rcases fin3 (col 4) with h4 | h4 | h4
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e10 (h3.trans h19.symm)
                          · exact e9 (h3.trans h9.symm)
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · exact e14 (h4.trans h20.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · exact e25 (h8.trans h13.symm)
                                · exact e30 (h10.trans h13.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e48 (h19.trans h22.symm)
                                  · exact e50 (h20.trans h22.symm)
                                  · exact e38 (h13.trans h22.symm)
                              · exact e26 (h8.trans h20.symm)
                              · exact e27 (h8.trans h21.symm)
                            · exact e11 (h3.trans h20.symm)
                        · exact e12 (h4.trans h9.symm)
                        · exact e15 (h4.trans h21.symm)
                      · exact e6 (h2.trans h9.symm)
                    · exact e46 (h18.trans h24.symm)
                    · exact e42 (h16.trans h18.symm)
              · exact e18 (h5.trans h24.symm)
            · exact e1 (h0.trans h10.symm)
            · rcases fin3 (col 1) with h1 | h1 | h1
              · exact e5 (h1.trans h19.symm)
              · rcases fin3 (col 16) with h16 | h16 | h16
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e23 (h7.trans h16.symm)
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · exact e12 (h4.trans h9.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e45 (h17.trans h19.symm)
                        · exact e13 (h4.trans h17.symm)
                        · rcases fin3 (col 18) with h18 | h18 | h18
                          · exact e29 (h9.trans h18.symm)
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · exact e25 (h8.trans h13.symm)
                                · exact e4 (h1.trans h13.symm)
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · exact e26 (h8.trans h20.symm)
                                  · exact e14 (h4.trans h20.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e9 (h3.trans h9.symm)
                                    · rcases fin3 (col 22) with h22 | h22 | h22
                                      · exact e48 (h19.trans h22.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e35 (h11.trans h19.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e39 (h14.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e21 (h6.trans h16.symm)
                                            · exact e19 (h6.trans h11.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e37 (h12.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                · exact e20 (h6.trans h15.symm)
                                              · exact e33 (h11.trans h12.symm)
                                              · exact e36 (h12.trans h14.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e39 (h14.trans h16.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e21 (h6.trans h16.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e37 (h12.trans h15.symm)
                                                · exact e20 (h6.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                              · exact e36 (h12.trans h14.symm)
                                              · exact e33 (h11.trans h12.symm)
                                            · exact e19 (h6.trans h11.symm)
                                          · exact e34 (h11.trans h14.symm)
                                      · exact e38 (h13.trans h22.symm)
                                    · exact e11 (h3.trans h20.symm)
                              · rcases fin3 (col 11) with h11 | h11 | h11
                                · exact e35 (h11.trans h19.symm)
                                · rcases fin3 (col 14) with h14 | h14 | h14
                                  · exact e39 (h14.trans h16.symm)
                                  · exact e34 (h11.trans h14.symm)
                                  · rcases fin3 (col 6) with h6 | h6 | h6
                                    · exact e21 (h6.trans h16.symm)
                                    · exact e19 (h6.trans h11.symm)
                                    · rcases fin3 (col 12) with h12 | h12 | h12
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e37 (h12.trans h15.symm)
                                        · rcases fin3 (col 23) with h23 | h23 | h23
                                          · exact e43 (h16.trans h23.symm)
                                          · exact e41 (h15.trans h23.symm)
                                          · exact e40 (h14.trans h23.symm)
                                        · exact e20 (h6.trans h15.symm)
                                      · exact e33 (h11.trans h12.symm)
                                      · exact e36 (h12.trans h14.symm)
                                · rcases fin3 (col 14) with h14 | h14 | h14
                                  · exact e39 (h14.trans h16.symm)
                                  · rcases fin3 (col 6) with h6 | h6 | h6
                                    · exact e21 (h6.trans h16.symm)
                                    · rcases fin3 (col 12) with h12 | h12 | h12
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e37 (h12.trans h15.symm)
                                        · exact e20 (h6.trans h15.symm)
                                        · rcases fin3 (col 23) with h23 | h23 | h23
                                          · exact e43 (h16.trans h23.symm)
                                          · exact e40 (h14.trans h23.symm)
                                          · exact e41 (h15.trans h23.symm)
                                      · exact e36 (h12.trans h14.symm)
                                      · exact e33 (h11.trans h12.symm)
                                    · exact e19 (h6.trans h11.symm)
                                  · exact e34 (h11.trans h14.symm)
                              · exact e27 (h8.trans h21.symm)
                            · exact e46 (h18.trans h24.symm)
                            · exact e3 (h0.trans h24.symm)
                          · exact e44 (h17.trans h18.symm)
                      · exact e15 (h4.trans h21.symm)
                    · exact e22 (h7.trans h9.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e42 (h16.trans h18.symm)
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e7 (h2.trans h19.symm)
                          · rcases fin3 (col 3) with h3 | h3 | h3
                            · exact e10 (h3.trans h19.symm)
                            · rcases fin3 (col 17) with h17 | h17 | h17
                              · exact e45 (h17.trans h19.symm)
                              · exact e44 (h17.trans h18.symm)
                              · rcases fin3 (col 4) with h4 | h4 | h4
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · exact e14 (h4.trans h20.symm)
                                  · exact e11 (h3.trans h20.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e48 (h19.trans h22.symm)
                                    · rcases fin3 (col 8) with h8 | h8 | h8
                                      · rcases fin3 (col 13) with h13 | h13 | h13
                                        · exact e25 (h8.trans h13.symm)
                                        · exact e4 (h1.trans h13.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e35 (h11.trans h19.symm)
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact e39 (h14.trans h16.symm)
                                            · exact e34 (h11.trans h14.symm)
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact e21 (h6.trans h16.symm)
                                              · exact e19 (h6.trans h11.symm)
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · exact e37 (h12.trans h15.symm)
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e43 (h16.trans h23.symm)
                                                    · exact e41 (h15.trans h23.symm)
                                                    · exact e40 (h14.trans h23.symm)
                                                  · exact e20 (h6.trans h15.symm)
                                                · exact e33 (h11.trans h12.symm)
                                                · exact e36 (h12.trans h14.symm)
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact e39 (h14.trans h16.symm)
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact e21 (h6.trans h16.symm)
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · exact e37 (h12.trans h15.symm)
                                                  · exact e20 (h6.trans h15.symm)
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e43 (h16.trans h23.symm)
                                                    · exact e40 (h14.trans h23.symm)
                                                    · exact e41 (h15.trans h23.symm)
                                                · exact e36 (h12.trans h14.symm)
                                                · exact e33 (h11.trans h12.symm)
                                              · exact e19 (h6.trans h11.symm)
                                            · exact e34 (h11.trans h14.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e35 (h11.trans h19.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e39 (h14.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e21 (h6.trans h16.symm)
                                            · exact e19 (h6.trans h11.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e37 (h12.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                · exact e20 (h6.trans h15.symm)
                                              · exact e33 (h11.trans h12.symm)
                                              · exact e36 (h12.trans h14.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e39 (h14.trans h16.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e21 (h6.trans h16.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e37 (h12.trans h15.symm)
                                                · exact e20 (h6.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                              · exact e36 (h12.trans h14.symm)
                                              · exact e33 (h11.trans h12.symm)
                                            · exact e19 (h6.trans h11.symm)
                                          · exact e34 (h11.trans h14.symm)
                                      · exact e26 (h8.trans h20.symm)
                                    · exact e50 (h20.trans h22.symm)
                                · rcases fin3 (col 8) with h8 | h8 | h8
                                  · rcases fin3 (col 13) with h13 | h13 | h13
                                    · exact e25 (h8.trans h13.symm)
                                    · exact e4 (h1.trans h13.symm)
                                    · rcases fin3 (col 20) with h20 | h20 | h20
                                      · exact e26 (h8.trans h20.symm)
                                      · exact e11 (h3.trans h20.symm)
                                      · rcases fin3 (col 22) with h22 | h22 | h22
                                        · exact e48 (h19.trans h22.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e35 (h11.trans h19.symm)
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact e39 (h14.trans h16.symm)
                                            · exact e34 (h11.trans h14.symm)
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact e21 (h6.trans h16.symm)
                                              · exact e19 (h6.trans h11.symm)
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · exact e37 (h12.trans h15.symm)
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e43 (h16.trans h23.symm)
                                                    · exact e41 (h15.trans h23.symm)
                                                    · exact e40 (h14.trans h23.symm)
                                                  · exact e20 (h6.trans h15.symm)
                                                · exact e33 (h11.trans h12.symm)
                                                · exact e36 (h12.trans h14.symm)
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact e39 (h14.trans h16.symm)
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact e21 (h6.trans h16.symm)
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · exact e37 (h12.trans h15.symm)
                                                  · exact e20 (h6.trans h15.symm)
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e43 (h16.trans h23.symm)
                                                    · exact e40 (h14.trans h23.symm)
                                                    · exact e41 (h15.trans h23.symm)
                                                · exact e36 (h12.trans h14.symm)
                                                · exact e33 (h11.trans h12.symm)
                                              · exact e19 (h6.trans h11.symm)
                                            · exact e34 (h11.trans h14.symm)
                                        · exact e38 (h13.trans h22.symm)
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · exact e35 (h11.trans h19.symm)
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact e39 (h14.trans h16.symm)
                                      · exact e34 (h11.trans h14.symm)
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · exact e21 (h6.trans h16.symm)
                                        · exact e19 (h6.trans h11.symm)
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e37 (h12.trans h15.symm)
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e43 (h16.trans h23.symm)
                                              · exact e41 (h15.trans h23.symm)
                                              · exact e40 (h14.trans h23.symm)
                                            · exact e20 (h6.trans h15.symm)
                                          · exact e33 (h11.trans h12.symm)
                                          · exact e36 (h12.trans h14.symm)
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact e39 (h14.trans h16.symm)
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · exact e21 (h6.trans h16.symm)
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e37 (h12.trans h15.symm)
                                            · exact e20 (h6.trans h15.symm)
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e43 (h16.trans h23.symm)
                                              · exact e40 (h14.trans h23.symm)
                                              · exact e41 (h15.trans h23.symm)
                                          · exact e36 (h12.trans h14.symm)
                                          · exact e33 (h11.trans h12.symm)
                                        · exact e19 (h6.trans h11.symm)
                                      · exact e34 (h11.trans h14.symm)
                                  · exact e27 (h8.trans h21.symm)
                                · exact e12 (h4.trans h9.symm)
                            · exact e9 (h3.trans h9.symm)
                          · exact e6 (h2.trans h9.symm)
                        · exact e46 (h18.trans h24.symm)
                        · exact e3 (h0.trans h24.symm)
                      · exact e29 (h9.trans h18.symm)
                  · exact e24 (h7.trans h21.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · exact e22 (h7.trans h9.symm)
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · rcases fin3 (col 2) with h2 | h2 | h2
                        · exact e7 (h2.trans h19.symm)
                        · exact e6 (h2.trans h9.symm)
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e10 (h3.trans h19.symm)
                          · exact e9 (h3.trans h9.symm)
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · exact e14 (h4.trans h20.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · exact e25 (h8.trans h13.symm)
                                · exact e4 (h1.trans h13.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e48 (h19.trans h22.symm)
                                  · exact e50 (h20.trans h22.symm)
                                  · exact e38 (h13.trans h22.symm)
                              · exact e26 (h8.trans h20.symm)
                              · exact e27 (h8.trans h21.symm)
                            · exact e11 (h3.trans h20.symm)
                      · exact e12 (h4.trans h9.symm)
                      · exact e15 (h4.trans h21.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · exact e46 (h18.trans h24.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e7 (h2.trans h19.symm)
                          · exact e8 (h2.trans h24.symm)
                          · exact e6 (h2.trans h9.symm)
                        · exact e3 (h0.trans h24.symm)
                      · exact e42 (h16.trans h18.symm)
                      · exact e29 (h9.trans h18.symm)
                  · exact e23 (h7.trans h16.symm)
                  · exact e24 (h7.trans h21.symm)
                · exact e2 (h0.trans h16.symm)
              · exact e0 (h0.trans h1.symm)
      · exact e31 (h10.trans h21.symm)
  · rcases fin3 (col 21) with h21 | h21 | h21
    · rcases fin3 (col 10) with h10 | h10 | h10
      · exact e31 (h10.trans h21.symm)
      · rcases fin3 (col 0) with h0 | h0 | h0
        · rcases fin3 (col 1) with h1 | h1 | h1
          · exact e0 (h0.trans h1.symm)
          · exact e5 (h1.trans h19.symm)
          · rcases fin3 (col 13) with h13 | h13 | h13
            · rcases fin3 (col 22) with h22 | h22 | h22
              · exact e38 (h13.trans h22.symm)
              · exact e48 (h19.trans h22.symm)
              · rcases fin3 (col 16) with h16 | h16 | h16
                · exact e2 (h0.trans h16.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e24 (h7.trans h21.symm)
                  · exact e23 (h7.trans h16.symm)
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e29 (h9.trans h18.symm)
                      · exact e42 (h16.trans h18.symm)
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · exact e3 (h0.trans h24.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e6 (h2.trans h9.symm)
                          · exact e7 (h2.trans h19.symm)
                          · rcases fin3 (col 3) with h3 | h3 | h3
                            · exact e9 (h3.trans h9.symm)
                            · exact e10 (h3.trans h19.symm)
                            · rcases fin3 (col 17) with h17 | h17 | h17
                              · rcases fin3 (col 4) with h4 | h4 | h4
                                · exact e12 (h4.trans h9.symm)
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · rcases fin3 (col 8) with h8 | h8 | h8
                                    · exact e25 (h8.trans h13.symm)
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e34 (h11.trans h14.symm)
                                        · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e19 (h6.trans h11.symm)
                                          · exact e21 (h6.trans h16.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e33 (h11.trans h12.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                              · exact e37 (h12.trans h15.symm)
                                              · exact e20 (h6.trans h15.symm)
                                            · exact e36 (h12.trans h14.symm)
                                      · exact e35 (h11.trans h19.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e36 (h12.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e20 (h6.trans h15.symm)
                                              · exact e37 (h12.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                            · exact e33 (h11.trans h12.symm)
                                          · exact e21 (h6.trans h16.symm)
                                          · exact e19 (h6.trans h11.symm)
                                        · exact e39 (h14.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                    · rcases fin3 (col 25) with h25 | h25 | h25
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e34 (h11.trans h14.symm)
                                          · exact e39 (h14.trans h16.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e19 (h6.trans h11.symm)
                                            · exact e21 (h6.trans h16.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e33 (h11.trans h12.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                · exact e37 (h12.trans h15.symm)
                                                · exact e20 (h6.trans h15.symm)
                                              · exact e36 (h12.trans h14.symm)
                                        · exact e35 (h11.trans h19.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e36 (h12.trans h14.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e20 (h6.trans h15.symm)
                                                · exact e37 (h12.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                              · exact e33 (h11.trans h12.symm)
                                            · exact e21 (h6.trans h16.symm)
                                            · exact e19 (h6.trans h11.symm)
                                          · exact e39 (h14.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                      · exact e32 (h10.trans h25.symm)
                                      · exact e28 (h8.trans h25.symm)
                                  · exact e14 (h4.trans h20.symm)
                                  · exact e11 (h3.trans h20.symm)
                                · rcases fin3 (col 8) with h8 | h8 | h8
                                  · exact e25 (h8.trans h13.symm)
                                  · rcases fin3 (col 20) with h20 | h20 | h20
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e34 (h11.trans h14.symm)
                                        · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e19 (h6.trans h11.symm)
                                          · exact e21 (h6.trans h16.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e33 (h11.trans h12.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                              · exact e37 (h12.trans h15.symm)
                                              · exact e20 (h6.trans h15.symm)
                                            · exact e36 (h12.trans h14.symm)
                                      · exact e35 (h11.trans h19.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e36 (h12.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e20 (h6.trans h15.symm)
                                              · exact e37 (h12.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                            · exact e33 (h11.trans h12.symm)
                                          · exact e21 (h6.trans h16.symm)
                                          · exact e19 (h6.trans h11.symm)
                                        · exact e39 (h14.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                    · exact e26 (h8.trans h20.symm)
                                    · exact e11 (h3.trans h20.symm)
                                  · rcases fin3 (col 25) with h25 | h25 | h25
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e34 (h11.trans h14.symm)
                                        · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e19 (h6.trans h11.symm)
                                          · exact e21 (h6.trans h16.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e33 (h11.trans h12.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                              · exact e37 (h12.trans h15.symm)
                                              · exact e20 (h6.trans h15.symm)
                                            · exact e36 (h12.trans h14.symm)
                                      · exact e35 (h11.trans h19.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e36 (h12.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e20 (h6.trans h15.symm)
                                              · exact e37 (h12.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                            · exact e33 (h11.trans h12.symm)
                                          · exact e21 (h6.trans h16.symm)
                                          · exact e19 (h6.trans h11.symm)
                                        · exact e39 (h14.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                    · exact e32 (h10.trans h25.symm)
                                    · exact e28 (h8.trans h25.symm)
                              · exact e45 (h17.trans h19.symm)
                              · exact e44 (h17.trans h18.symm)
                        · exact e46 (h18.trans h24.symm)
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · exact e15 (h4.trans h21.symm)
                      · exact e12 (h4.trans h9.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · rcases fin3 (col 18) with h18 | h18 | h18
                          · exact e44 (h17.trans h18.symm)
                          · exact e29 (h9.trans h18.symm)
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · exact e3 (h0.trans h24.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e25 (h8.trans h13.symm)
                              · rcases fin3 (col 20) with h20 | h20 | h20
                                · rcases fin3 (col 3) with h3 | h3 | h3
                                  · exact e11 (h3.trans h20.symm)
                                  · exact e9 (h3.trans h9.symm)
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact e34 (h11.trans h14.symm)
                                      · exact e39 (h14.trans h16.symm)
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · exact e19 (h6.trans h11.symm)
                                        · exact e21 (h6.trans h16.symm)
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · exact e33 (h11.trans h12.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e41 (h15.trans h23.symm)
                                              · exact e43 (h16.trans h23.symm)
                                              · exact e40 (h14.trans h23.symm)
                                            · exact e37 (h12.trans h15.symm)
                                            · exact e20 (h6.trans h15.symm)
                                          · exact e36 (h12.trans h14.symm)
                                    · exact e35 (h11.trans h19.symm)
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · exact e36 (h12.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e20 (h6.trans h15.symm)
                                            · exact e37 (h12.trans h15.symm)
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e40 (h14.trans h23.symm)
                                              · exact e43 (h16.trans h23.symm)
                                              · exact e41 (h15.trans h23.symm)
                                          · exact e33 (h11.trans h12.symm)
                                        · exact e21 (h6.trans h16.symm)
                                        · exact e19 (h6.trans h11.symm)
                                      · exact e39 (h14.trans h16.symm)
                                      · exact e34 (h11.trans h14.symm)
                                · exact e26 (h8.trans h20.symm)
                                · exact e14 (h4.trans h20.symm)
                              · rcases fin3 (col 25) with h25 | h25 | h25
                                · rcases fin3 (col 11) with h11 | h11 | h11
                                  · rcases fin3 (col 14) with h14 | h14 | h14
                                    · exact e34 (h11.trans h14.symm)
                                    · exact e39 (h14.trans h16.symm)
                                    · rcases fin3 (col 6) with h6 | h6 | h6
                                      · exact e19 (h6.trans h11.symm)
                                      · exact e21 (h6.trans h16.symm)
                                      · rcases fin3 (col 12) with h12 | h12 | h12
                                        · exact e33 (h11.trans h12.symm)
                                        · rcases fin3 (col 15) with h15 | h15 | h15
                                          · rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact e41 (h15.trans h23.symm)
                                            · exact e43 (h16.trans h23.symm)
                                            · exact e40 (h14.trans h23.symm)
                                          · exact e37 (h12.trans h15.symm)
                                          · exact e20 (h6.trans h15.symm)
                                        · exact e36 (h12.trans h14.symm)
                                  · exact e35 (h11.trans h19.symm)
                                  · rcases fin3 (col 14) with h14 | h14 | h14
                                    · rcases fin3 (col 6) with h6 | h6 | h6
                                      · rcases fin3 (col 12) with h12 | h12 | h12
                                        · exact e36 (h12.trans h14.symm)
                                        · rcases fin3 (col 15) with h15 | h15 | h15
                                          · exact e20 (h6.trans h15.symm)
                                          · exact e37 (h12.trans h15.symm)
                                          · rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact e40 (h14.trans h23.symm)
                                            · exact e43 (h16.trans h23.symm)
                                            · exact e41 (h15.trans h23.symm)
                                        · exact e33 (h11.trans h12.symm)
                                      · exact e21 (h6.trans h16.symm)
                                      · exact e19 (h6.trans h11.symm)
                                    · exact e39 (h14.trans h16.symm)
                                    · exact e34 (h11.trans h14.symm)
                                · exact e32 (h10.trans h25.symm)
                                · exact e28 (h8.trans h25.symm)
                            · exact e46 (h18.trans h24.symm)
                        · exact e45 (h17.trans h19.symm)
                        · exact e13 (h4.trans h17.symm)
                    · exact e22 (h7.trans h9.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e24 (h7.trans h21.symm)
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e29 (h9.trans h18.symm)
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · exact e3 (h0.trans h24.symm)
                        · exact e46 (h18.trans h24.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e6 (h2.trans h9.symm)
                          · exact e7 (h2.trans h19.symm)
                          · exact e8 (h2.trans h24.symm)
                      · exact e42 (h16.trans h18.symm)
                    · exact e22 (h7.trans h9.symm)
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · exact e15 (h4.trans h21.symm)
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e11 (h3.trans h20.symm)
                          · exact e10 (h3.trans h19.symm)
                          · exact e9 (h3.trans h9.symm)
                        · exact e14 (h4.trans h20.symm)
                        · exact e50 (h20.trans h22.symm)
                      · exact e12 (h4.trans h9.symm)
                  · exact e23 (h7.trans h16.symm)
            · exact e30 (h10.trans h13.symm)
            · exact e4 (h1.trans h13.symm)
        · exact e1 (h0.trans h10.symm)
        · rcases fin3 (col 1) with h1 | h1 | h1
          · rcases fin3 (col 13) with h13 | h13 | h13
            · exact e4 (h1.trans h13.symm)
            · exact e30 (h10.trans h13.symm)
            · rcases fin3 (col 8) with h8 | h8 | h8
              · exact e27 (h8.trans h21.symm)
              · rcases fin3 (col 22) with h22 | h22 | h22
                · rcases fin3 (col 20) with h20 | h20 | h20
                  · exact e50 (h20.trans h22.symm)
                  · exact e26 (h8.trans h20.symm)
                  · rcases fin3 (col 4) with h4 | h4 | h4
                    · exact e15 (h4.trans h21.symm)
                    · rcases fin3 (col 3) with h3 | h3 | h3
                      · rcases fin3 (col 9) with h9 | h9 | h9
                        · exact e9 (h3.trans h9.symm)
                        · exact e12 (h4.trans h9.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · exact e8 (h2.trans h24.symm)
                            · rcases fin3 (col 18) with h18 | h18 | h18
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e42 (h16.trans h18.symm)
                                · rcases fin3 (col 7) with h7 | h7 | h7
                                  · exact e24 (h7.trans h21.symm)
                                  · exact e23 (h7.trans h16.symm)
                                  · exact e22 (h7.trans h9.symm)
                                · exact e2 (h0.trans h16.symm)
                              · exact e46 (h18.trans h24.symm)
                              · exact e29 (h9.trans h18.symm)
                            · exact e3 (h0.trans h24.symm)
                          · exact e7 (h2.trans h19.symm)
                          · exact e6 (h2.trans h9.symm)
                      · exact e10 (h3.trans h19.symm)
                      · exact e11 (h3.trans h20.symm)
                    · exact e14 (h4.trans h20.symm)
                · exact e48 (h19.trans h22.symm)
                · exact e38 (h13.trans h22.symm)
              · exact e25 (h8.trans h13.symm)
          · exact e5 (h1.trans h19.symm)
          · exact e0 (h0.trans h1.symm)
      · rcases fin3 (col 5) with h5 | h5 | h5
        · rcases fin3 (col 25) with h25 | h25 | h25
          · rcases fin3 (col 0) with h0 | h0 | h0
            · rcases fin3 (col 1) with h1 | h1 | h1
              · exact e0 (h0.trans h1.symm)
              · exact e5 (h1.trans h19.symm)
              · rcases fin3 (col 16) with h16 | h16 | h16
                · exact e2 (h0.trans h16.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e24 (h7.trans h21.symm)
                  · exact e23 (h7.trans h16.symm)
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e29 (h9.trans h18.symm)
                      · exact e42 (h16.trans h18.symm)
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · exact e3 (h0.trans h24.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e6 (h2.trans h9.symm)
                          · exact e7 (h2.trans h19.symm)
                          · rcases fin3 (col 3) with h3 | h3 | h3
                            · exact e9 (h3.trans h9.symm)
                            · exact e10 (h3.trans h19.symm)
                            · rcases fin3 (col 17) with h17 | h17 | h17
                              · rcases fin3 (col 4) with h4 | h4 | h4
                                · exact e12 (h4.trans h9.symm)
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e50 (h20.trans h22.symm)
                                    · exact e48 (h19.trans h22.symm)
                                    · rcases fin3 (col 8) with h8 | h8 | h8
                                      · exact e26 (h8.trans h20.symm)
                                      · rcases fin3 (col 13) with h13 | h13 | h13
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact e34 (h11.trans h14.symm)
                                            · exact e39 (h14.trans h16.symm)
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact e19 (h6.trans h11.symm)
                                              · exact e21 (h6.trans h16.symm)
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact e33 (h11.trans h12.symm)
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e41 (h15.trans h23.symm)
                                                    · exact e43 (h16.trans h23.symm)
                                                    · exact e40 (h14.trans h23.symm)
                                                  · exact e37 (h12.trans h15.symm)
                                                  · exact e20 (h6.trans h15.symm)
                                                · exact e36 (h12.trans h14.symm)
                                          · exact e35 (h11.trans h19.symm)
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact e36 (h12.trans h14.symm)
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · exact e20 (h6.trans h15.symm)
                                                  · exact e37 (h12.trans h15.symm)
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e40 (h14.trans h23.symm)
                                                    · exact e43 (h16.trans h23.symm)
                                                    · exact e41 (h15.trans h23.symm)
                                                · exact e33 (h11.trans h12.symm)
                                              · exact e21 (h6.trans h16.symm)
                                              · exact e19 (h6.trans h11.symm)
                                            · exact e39 (h14.trans h16.symm)
                                            · exact e34 (h11.trans h14.symm)
                                        · exact e25 (h8.trans h13.symm)
                                        · exact e4 (h1.trans h13.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e34 (h11.trans h14.symm)
                                          · exact e39 (h14.trans h16.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e19 (h6.trans h11.symm)
                                            · exact e21 (h6.trans h16.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e33 (h11.trans h12.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                · exact e37 (h12.trans h15.symm)
                                                · exact e20 (h6.trans h15.symm)
                                              · exact e36 (h12.trans h14.symm)
                                        · exact e35 (h11.trans h19.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e36 (h12.trans h14.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e20 (h6.trans h15.symm)
                                                · exact e37 (h12.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                              · exact e33 (h11.trans h12.symm)
                                            · exact e21 (h6.trans h16.symm)
                                            · exact e19 (h6.trans h11.symm)
                                          · exact e39 (h14.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                  · exact e14 (h4.trans h20.symm)
                                  · exact e11 (h3.trans h20.symm)
                                · rcases fin3 (col 8) with h8 | h8 | h8
                                  · exact e27 (h8.trans h21.symm)
                                  · rcases fin3 (col 13) with h13 | h13 | h13
                                    · rcases fin3 (col 20) with h20 | h20 | h20
                                      · rcases fin3 (col 22) with h22 | h22 | h22
                                        · exact e38 (h13.trans h22.symm)
                                        · exact e48 (h19.trans h22.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact e34 (h11.trans h14.symm)
                                            · exact e39 (h14.trans h16.symm)
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact e19 (h6.trans h11.symm)
                                              · exact e21 (h6.trans h16.symm)
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact e33 (h11.trans h12.symm)
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e41 (h15.trans h23.symm)
                                                    · exact e43 (h16.trans h23.symm)
                                                    · exact e40 (h14.trans h23.symm)
                                                  · exact e37 (h12.trans h15.symm)
                                                  · exact e20 (h6.trans h15.symm)
                                                · exact e36 (h12.trans h14.symm)
                                          · exact e35 (h11.trans h19.symm)
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact e36 (h12.trans h14.symm)
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · exact e20 (h6.trans h15.symm)
                                                  · exact e37 (h12.trans h15.symm)
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e40 (h14.trans h23.symm)
                                                    · exact e43 (h16.trans h23.symm)
                                                    · exact e41 (h15.trans h23.symm)
                                                · exact e33 (h11.trans h12.symm)
                                              · exact e21 (h6.trans h16.symm)
                                              · exact e19 (h6.trans h11.symm)
                                            · exact e39 (h14.trans h16.symm)
                                            · exact e34 (h11.trans h14.symm)
                                      · exact e26 (h8.trans h20.symm)
                                      · exact e11 (h3.trans h20.symm)
                                    · exact e25 (h8.trans h13.symm)
                                    · exact e4 (h1.trans h13.symm)
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact e34 (h11.trans h14.symm)
                                      · exact e39 (h14.trans h16.symm)
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · exact e19 (h6.trans h11.symm)
                                        · exact e21 (h6.trans h16.symm)
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · exact e33 (h11.trans h12.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e41 (h15.trans h23.symm)
                                              · exact e43 (h16.trans h23.symm)
                                              · exact e40 (h14.trans h23.symm)
                                            · exact e37 (h12.trans h15.symm)
                                            · exact e20 (h6.trans h15.symm)
                                          · exact e36 (h12.trans h14.symm)
                                    · exact e35 (h11.trans h19.symm)
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · exact e36 (h12.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e20 (h6.trans h15.symm)
                                            · exact e37 (h12.trans h15.symm)
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e40 (h14.trans h23.symm)
                                              · exact e43 (h16.trans h23.symm)
                                              · exact e41 (h15.trans h23.symm)
                                          · exact e33 (h11.trans h12.symm)
                                        · exact e21 (h6.trans h16.symm)
                                        · exact e19 (h6.trans h11.symm)
                                      · exact e39 (h14.trans h16.symm)
                                      · exact e34 (h11.trans h14.symm)
                              · exact e45 (h17.trans h19.symm)
                              · exact e44 (h17.trans h18.symm)
                        · exact e46 (h18.trans h24.symm)
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · exact e15 (h4.trans h21.symm)
                      · exact e12 (h4.trans h9.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · rcases fin3 (col 18) with h18 | h18 | h18
                          · exact e44 (h17.trans h18.symm)
                          · exact e29 (h9.trans h18.symm)
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · exact e3 (h0.trans h24.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e27 (h8.trans h21.symm)
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h20.symm)
                                    · exact e9 (h3.trans h9.symm)
                                    · rcases fin3 (col 22) with h22 | h22 | h22
                                      · exact e38 (h13.trans h22.symm)
                                      · exact e48 (h19.trans h22.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e34 (h11.trans h14.symm)
                                          · exact e39 (h14.trans h16.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e19 (h6.trans h11.symm)
                                            · exact e21 (h6.trans h16.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e33 (h11.trans h12.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                · exact e37 (h12.trans h15.symm)
                                                · exact e20 (h6.trans h15.symm)
                                              · exact e36 (h12.trans h14.symm)
                                        · exact e35 (h11.trans h19.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e36 (h12.trans h14.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e20 (h6.trans h15.symm)
                                                · exact e37 (h12.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                              · exact e33 (h11.trans h12.symm)
                                            · exact e21 (h6.trans h16.symm)
                                            · exact e19 (h6.trans h11.symm)
                                          · exact e39 (h14.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                  · exact e26 (h8.trans h20.symm)
                                  · exact e14 (h4.trans h20.symm)
                                · exact e25 (h8.trans h13.symm)
                                · exact e4 (h1.trans h13.symm)
                              · rcases fin3 (col 11) with h11 | h11 | h11
                                · rcases fin3 (col 14) with h14 | h14 | h14
                                  · exact e34 (h11.trans h14.symm)
                                  · exact e39 (h14.trans h16.symm)
                                  · rcases fin3 (col 6) with h6 | h6 | h6
                                    · exact e19 (h6.trans h11.symm)
                                    · exact e21 (h6.trans h16.symm)
                                    · rcases fin3 (col 12) with h12 | h12 | h12
                                      · exact e33 (h11.trans h12.symm)
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · rcases fin3 (col 23) with h23 | h23 | h23
                                          · exact e41 (h15.trans h23.symm)
                                          · exact e43 (h16.trans h23.symm)
                                          · exact e40 (h14.trans h23.symm)
                                        · exact e37 (h12.trans h15.symm)
                                        · exact e20 (h6.trans h15.symm)
                                      · exact e36 (h12.trans h14.symm)
                                · exact e35 (h11.trans h19.symm)
                                · rcases fin3 (col 14) with h14 | h14 | h14
                                  · rcases fin3 (col 6) with h6 | h6 | h6
                                    · rcases fin3 (col 12) with h12 | h12 | h12
                                      · exact e36 (h12.trans h14.symm)
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e20 (h6.trans h15.symm)
                                        · exact e37 (h12.trans h15.symm)
                                        · rcases fin3 (col 23) with h23 | h23 | h23
                                          · exact e40 (h14.trans h23.symm)
                                          · exact e43 (h16.trans h23.symm)
                                          · exact e41 (h15.trans h23.symm)
                                      · exact e33 (h11.trans h12.symm)
                                    · exact e21 (h6.trans h16.symm)
                                    · exact e19 (h6.trans h11.symm)
                                  · exact e39 (h14.trans h16.symm)
                                  · exact e34 (h11.trans h14.symm)
                            · exact e46 (h18.trans h24.symm)
                        · exact e45 (h17.trans h19.symm)
                        · exact e13 (h4.trans h17.symm)
                    · exact e22 (h7.trans h9.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e24 (h7.trans h21.symm)
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e29 (h9.trans h18.symm)
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · exact e3 (h0.trans h24.symm)
                        · exact e46 (h18.trans h24.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e6 (h2.trans h9.symm)
                          · exact e7 (h2.trans h19.symm)
                          · exact e8 (h2.trans h24.symm)
                      · exact e42 (h16.trans h18.symm)
                    · exact e22 (h7.trans h9.symm)
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · exact e15 (h4.trans h21.symm)
                      · rcases fin3 (col 2) with h2 | h2 | h2
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · exact e11 (h3.trans h20.symm)
                            · exact e14 (h4.trans h20.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e27 (h8.trans h21.symm)
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h13.trans h22.symm)
                                  · exact e48 (h19.trans h22.symm)
                                  · exact e50 (h20.trans h22.symm)
                                · exact e25 (h8.trans h13.symm)
                                · exact e4 (h1.trans h13.symm)
                              · exact e26 (h8.trans h20.symm)
                          · exact e10 (h3.trans h19.symm)
                          · exact e9 (h3.trans h9.symm)
                        · exact e7 (h2.trans h19.symm)
                        · exact e6 (h2.trans h9.symm)
                      · exact e12 (h4.trans h9.symm)
                  · exact e23 (h7.trans h16.symm)
            · rcases fin3 (col 24) with h24 | h24 | h24
              · exact e18 (h5.trans h24.symm)
              · exact e3 (h0.trans h24.symm)
              · rcases fin3 (col 2) with h2 | h2 | h2
                · rcases fin3 (col 16) with h16 | h16 | h16
                  · rcases fin3 (col 18) with h18 | h18 | h18
                    · exact e42 (h16.trans h18.symm)
                    · rcases fin3 (col 9) with h9 | h9 | h9
                      · exact e6 (h2.trans h9.symm)
                      · exact e29 (h9.trans h18.symm)
                      · rcases fin3 (col 4) with h4 | h4 | h4
                        · exact e15 (h4.trans h21.symm)
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · exact e11 (h3.trans h20.symm)
                            · exact e14 (h4.trans h20.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e27 (h8.trans h21.symm)
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h13.trans h22.symm)
                                  · exact e48 (h19.trans h22.symm)
                                  · exact e50 (h20.trans h22.symm)
                                · exact e25 (h8.trans h13.symm)
                                · exact e30 (h10.trans h13.symm)
                              · exact e26 (h8.trans h20.symm)
                          · exact e10 (h3.trans h19.symm)
                          · exact e9 (h3.trans h9.symm)
                        · exact e12 (h4.trans h9.symm)
                    · exact e46 (h18.trans h24.symm)
                  · exact e2 (h0.trans h16.symm)
                  · rcases fin3 (col 7) with h7 | h7 | h7
                    · exact e24 (h7.trans h21.symm)
                    · rcases fin3 (col 9) with h9 | h9 | h9
                      · exact e6 (h2.trans h9.symm)
                      · exact e22 (h7.trans h9.symm)
                      · rcases fin3 (col 4) with h4 | h4 | h4
                        · exact e15 (h4.trans h21.symm)
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · exact e11 (h3.trans h20.symm)
                            · exact e14 (h4.trans h20.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e27 (h8.trans h21.symm)
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h13.trans h22.symm)
                                  · exact e48 (h19.trans h22.symm)
                                  · exact e50 (h20.trans h22.symm)
                                · exact e25 (h8.trans h13.symm)
                                · exact e30 (h10.trans h13.symm)
                              · exact e26 (h8.trans h20.symm)
                          · exact e10 (h3.trans h19.symm)
                          · exact e9 (h3.trans h9.symm)
                        · exact e12 (h4.trans h9.symm)
                    · exact e23 (h7.trans h16.symm)
                · exact e7 (h2.trans h19.symm)
                · exact e8 (h2.trans h24.symm)
            · exact e1 (h0.trans h10.symm)
          · exact e49 (h19.trans h25.symm)
          · exact e32 (h10.trans h25.symm)
        · exact e17 (h5.trans h19.symm)
        · exact e16 (h5.trans h10.symm)
    · exact e47 (h19.trans h21.symm)
    · rcases fin3 (col 10) with h10 | h10 | h10
      · rcases fin3 (col 5) with h5 | h5 | h5
        · exact e16 (h5.trans h10.symm)
        · exact e17 (h5.trans h19.symm)
        · rcases fin3 (col 25) with h25 | h25 | h25
          · exact e32 (h10.trans h25.symm)
          · exact e49 (h19.trans h25.symm)
          · rcases fin3 (col 0) with h0 | h0 | h0
            · exact e1 (h0.trans h10.symm)
            · rcases fin3 (col 24) with h24 | h24 | h24
              · rcases fin3 (col 2) with h2 | h2 | h2
                · exact e8 (h2.trans h24.symm)
                · exact e7 (h2.trans h19.symm)
                · rcases fin3 (col 16) with h16 | h16 | h16
                  · rcases fin3 (col 7) with h7 | h7 | h7
                    · exact e23 (h7.trans h16.symm)
                    · rcases fin3 (col 9) with h9 | h9 | h9
                      · rcases fin3 (col 4) with h4 | h4 | h4
                        · exact e12 (h4.trans h9.symm)
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e9 (h3.trans h9.symm)
                          · exact e10 (h3.trans h19.symm)
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e26 (h8.trans h20.symm)
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · exact e30 (h10.trans h13.symm)
                                · exact e25 (h8.trans h13.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e50 (h20.trans h22.symm)
                                  · exact e48 (h19.trans h22.symm)
                                  · exact e38 (h13.trans h22.symm)
                              · exact e27 (h8.trans h21.symm)
                            · exact e14 (h4.trans h20.symm)
                            · exact e11 (h3.trans h20.symm)
                        · exact e15 (h4.trans h21.symm)
                      · exact e22 (h7.trans h9.symm)
                      · exact e6 (h2.trans h9.symm)
                    · exact e24 (h7.trans h21.symm)
                  · exact e2 (h0.trans h16.symm)
                  · rcases fin3 (col 18) with h18 | h18 | h18
                    · exact e46 (h18.trans h24.symm)
                    · rcases fin3 (col 9) with h9 | h9 | h9
                      · rcases fin3 (col 4) with h4 | h4 | h4
                        · exact e12 (h4.trans h9.symm)
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e9 (h3.trans h9.symm)
                          · exact e10 (h3.trans h19.symm)
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e26 (h8.trans h20.symm)
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · exact e30 (h10.trans h13.symm)
                                · exact e25 (h8.trans h13.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e50 (h20.trans h22.symm)
                                  · exact e48 (h19.trans h22.symm)
                                  · exact e38 (h13.trans h22.symm)
                              · exact e27 (h8.trans h21.symm)
                            · exact e14 (h4.trans h20.symm)
                            · exact e11 (h3.trans h20.symm)
                        · exact e15 (h4.trans h21.symm)
                      · exact e29 (h9.trans h18.symm)
                      · exact e6 (h2.trans h9.symm)
                    · exact e42 (h16.trans h18.symm)
              · exact e3 (h0.trans h24.symm)
              · exact e18 (h5.trans h24.symm)
            · rcases fin3 (col 1) with h1 | h1 | h1
              · rcases fin3 (col 16) with h16 | h16 | h16
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e23 (h7.trans h16.symm)
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · exact e12 (h4.trans h9.symm)
                      · rcases fin3 (col 2) with h2 | h2 | h2
                        · exact e6 (h2.trans h9.symm)
                        · exact e7 (h2.trans h19.symm)
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e9 (h3.trans h9.symm)
                          · exact e10 (h3.trans h19.symm)
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e26 (h8.trans h20.symm)
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · exact e4 (h1.trans h13.symm)
                                · exact e25 (h8.trans h13.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e50 (h20.trans h22.symm)
                                  · exact e48 (h19.trans h22.symm)
                                  · exact e38 (h13.trans h22.symm)
                              · exact e27 (h8.trans h21.symm)
                            · exact e14 (h4.trans h20.symm)
                            · exact e11 (h3.trans h20.symm)
                      · exact e15 (h4.trans h21.symm)
                    · exact e22 (h7.trans h9.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e42 (h16.trans h18.symm)
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e8 (h2.trans h24.symm)
                          · exact e7 (h2.trans h19.symm)
                          · exact e6 (h2.trans h9.symm)
                        · exact e46 (h18.trans h24.symm)
                        · exact e3 (h0.trans h24.symm)
                      · exact e29 (h9.trans h18.symm)
                  · exact e24 (h7.trans h21.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · exact e22 (h7.trans h9.symm)
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e13 (h4.trans h17.symm)
                        · exact e45 (h17.trans h19.symm)
                        · rcases fin3 (col 18) with h18 | h18 | h18
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · exact e46 (h18.trans h24.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 11) with h11 | h11 | h11
                                · rcases fin3 (col 14) with h14 | h14 | h14
                                  · exact e34 (h11.trans h14.symm)
                                  · exact e39 (h14.trans h16.symm)
                                  · rcases fin3 (col 6) with h6 | h6 | h6
                                    · exact e19 (h6.trans h11.symm)
                                    · exact e21 (h6.trans h16.symm)
                                    · rcases fin3 (col 12) with h12 | h12 | h12
                                      · exact e33 (h11.trans h12.symm)
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · rcases fin3 (col 23) with h23 | h23 | h23
                                          · exact e41 (h15.trans h23.symm)
                                          · exact e43 (h16.trans h23.symm)
                                          · exact e40 (h14.trans h23.symm)
                                        · exact e37 (h12.trans h15.symm)
                                        · exact e20 (h6.trans h15.symm)
                                      · exact e36 (h12.trans h14.symm)
                                · exact e35 (h11.trans h19.symm)
                                · rcases fin3 (col 14) with h14 | h14 | h14
                                  · rcases fin3 (col 6) with h6 | h6 | h6
                                    · rcases fin3 (col 12) with h12 | h12 | h12
                                      · exact e36 (h12.trans h14.symm)
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e20 (h6.trans h15.symm)
                                        · exact e37 (h12.trans h15.symm)
                                        · rcases fin3 (col 23) with h23 | h23 | h23
                                          · exact e40 (h14.trans h23.symm)
                                          · exact e43 (h16.trans h23.symm)
                                          · exact e41 (h15.trans h23.symm)
                                      · exact e33 (h11.trans h12.symm)
                                    · exact e21 (h6.trans h16.symm)
                                    · exact e19 (h6.trans h11.symm)
                                  · exact e39 (h14.trans h16.symm)
                                  · exact e34 (h11.trans h14.symm)
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · exact e4 (h1.trans h13.symm)
                                · exact e25 (h8.trans h13.symm)
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · exact e14 (h4.trans h20.symm)
                                  · exact e26 (h8.trans h20.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 22) with h22 | h22 | h22
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e34 (h11.trans h14.symm)
                                          · exact e39 (h14.trans h16.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e19 (h6.trans h11.symm)
                                            · exact e21 (h6.trans h16.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e33 (h11.trans h12.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                · exact e37 (h12.trans h15.symm)
                                                · exact e20 (h6.trans h15.symm)
                                              · exact e36 (h12.trans h14.symm)
                                        · exact e35 (h11.trans h19.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e36 (h12.trans h14.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e20 (h6.trans h15.symm)
                                                · exact e37 (h12.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                              · exact e33 (h11.trans h12.symm)
                                            · exact e21 (h6.trans h16.symm)
                                            · exact e19 (h6.trans h11.symm)
                                          · exact e39 (h14.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                      · exact e48 (h19.trans h22.symm)
                                      · exact e38 (h13.trans h22.symm)
                                    · exact e9 (h3.trans h9.symm)
                                    · exact e11 (h3.trans h20.symm)
                              · exact e27 (h8.trans h21.symm)
                            · exact e3 (h0.trans h24.symm)
                          · exact e29 (h9.trans h18.symm)
                          · exact e44 (h17.trans h18.symm)
                      · exact e12 (h4.trans h9.symm)
                      · exact e15 (h4.trans h21.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · exact e46 (h18.trans h24.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · rcases fin3 (col 3) with h3 | h3 | h3
                            · rcases fin3 (col 17) with h17 | h17 | h17
                              · exact e44 (h17.trans h18.symm)
                              · exact e45 (h17.trans h19.symm)
                              · rcases fin3 (col 4) with h4 | h4 | h4
                                · rcases fin3 (col 8) with h8 | h8 | h8
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact e34 (h11.trans h14.symm)
                                      · exact e39 (h14.trans h16.symm)
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · exact e19 (h6.trans h11.symm)
                                        · exact e21 (h6.trans h16.symm)
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · exact e33 (h11.trans h12.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e41 (h15.trans h23.symm)
                                              · exact e43 (h16.trans h23.symm)
                                              · exact e40 (h14.trans h23.symm)
                                            · exact e37 (h12.trans h15.symm)
                                            · exact e20 (h6.trans h15.symm)
                                          · exact e36 (h12.trans h14.symm)
                                    · exact e35 (h11.trans h19.symm)
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · exact e36 (h12.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e20 (h6.trans h15.symm)
                                            · exact e37 (h12.trans h15.symm)
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e40 (h14.trans h23.symm)
                                              · exact e43 (h16.trans h23.symm)
                                              · exact e41 (h15.trans h23.symm)
                                          · exact e33 (h11.trans h12.symm)
                                        · exact e21 (h6.trans h16.symm)
                                        · exact e19 (h6.trans h11.symm)
                                      · exact e39 (h14.trans h16.symm)
                                      · exact e34 (h11.trans h14.symm)
                                  · rcases fin3 (col 13) with h13 | h13 | h13
                                    · exact e4 (h1.trans h13.symm)
                                    · exact e25 (h8.trans h13.symm)
                                    · rcases fin3 (col 20) with h20 | h20 | h20
                                      · exact e11 (h3.trans h20.symm)
                                      · exact e26 (h8.trans h20.symm)
                                      · rcases fin3 (col 22) with h22 | h22 | h22
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact e34 (h11.trans h14.symm)
                                            · exact e39 (h14.trans h16.symm)
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact e19 (h6.trans h11.symm)
                                              · exact e21 (h6.trans h16.symm)
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact e33 (h11.trans h12.symm)
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e41 (h15.trans h23.symm)
                                                    · exact e43 (h16.trans h23.symm)
                                                    · exact e40 (h14.trans h23.symm)
                                                  · exact e37 (h12.trans h15.symm)
                                                  · exact e20 (h6.trans h15.symm)
                                                · exact e36 (h12.trans h14.symm)
                                          · exact e35 (h11.trans h19.symm)
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact e36 (h12.trans h14.symm)
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · exact e20 (h6.trans h15.symm)
                                                  · exact e37 (h12.trans h15.symm)
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e40 (h14.trans h23.symm)
                                                    · exact e43 (h16.trans h23.symm)
                                                    · exact e41 (h15.trans h23.symm)
                                                · exact e33 (h11.trans h12.symm)
                                              · exact e21 (h6.trans h16.symm)
                                              · exact e19 (h6.trans h11.symm)
                                            · exact e39 (h14.trans h16.symm)
                                            · exact e34 (h11.trans h14.symm)
                                        · exact e48 (h19.trans h22.symm)
                                        · exact e38 (h13.trans h22.symm)
                                  · exact e27 (h8.trans h21.symm)
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · exact e11 (h3.trans h20.symm)
                                  · exact e14 (h4.trans h20.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · rcases fin3 (col 8) with h8 | h8 | h8
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e34 (h11.trans h14.symm)
                                          · exact e39 (h14.trans h16.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e19 (h6.trans h11.symm)
                                            · exact e21 (h6.trans h16.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e33 (h11.trans h12.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                · exact e37 (h12.trans h15.symm)
                                                · exact e20 (h6.trans h15.symm)
                                              · exact e36 (h12.trans h14.symm)
                                        · exact e35 (h11.trans h19.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e36 (h12.trans h14.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e20 (h6.trans h15.symm)
                                                · exact e37 (h12.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                              · exact e33 (h11.trans h12.symm)
                                            · exact e21 (h6.trans h16.symm)
                                            · exact e19 (h6.trans h11.symm)
                                          · exact e39 (h14.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                      · rcases fin3 (col 13) with h13 | h13 | h13
                                        · exact e4 (h1.trans h13.symm)
                                        · exact e25 (h8.trans h13.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact e34 (h11.trans h14.symm)
                                            · exact e39 (h14.trans h16.symm)
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact e19 (h6.trans h11.symm)
                                              · exact e21 (h6.trans h16.symm)
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact e33 (h11.trans h12.symm)
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e41 (h15.trans h23.symm)
                                                    · exact e43 (h16.trans h23.symm)
                                                    · exact e40 (h14.trans h23.symm)
                                                  · exact e37 (h12.trans h15.symm)
                                                  · exact e20 (h6.trans h15.symm)
                                                · exact e36 (h12.trans h14.symm)
                                          · exact e35 (h11.trans h19.symm)
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact e36 (h12.trans h14.symm)
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · exact e20 (h6.trans h15.symm)
                                                  · exact e37 (h12.trans h15.symm)
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e40 (h14.trans h23.symm)
                                                    · exact e43 (h16.trans h23.symm)
                                                    · exact e41 (h15.trans h23.symm)
                                                · exact e33 (h11.trans h12.symm)
                                              · exact e21 (h6.trans h16.symm)
                                              · exact e19 (h6.trans h11.symm)
                                            · exact e39 (h14.trans h16.symm)
                                            · exact e34 (h11.trans h14.symm)
                                      · exact e26 (h8.trans h20.symm)
                                    · exact e48 (h19.trans h22.symm)
                                    · exact e50 (h20.trans h22.symm)
                                · exact e12 (h4.trans h9.symm)
                            · exact e10 (h3.trans h19.symm)
                            · exact e9 (h3.trans h9.symm)
                          · exact e7 (h2.trans h19.symm)
                          · exact e6 (h2.trans h9.symm)
                        · exact e3 (h0.trans h24.symm)
                      · exact e42 (h16.trans h18.symm)
                      · exact e29 (h9.trans h18.symm)
                  · exact e23 (h7.trans h16.symm)
                  · exact e24 (h7.trans h21.symm)
                · exact e2 (h0.trans h16.symm)
              · exact e5 (h1.trans h19.symm)
              · exact e0 (h0.trans h1.symm)
      · rcases fin3 (col 0) with h0 | h0 | h0
        · rcases fin3 (col 1) with h1 | h1 | h1
          · exact e0 (h0.trans h1.symm)
          · exact e5 (h1.trans h19.symm)
          · rcases fin3 (col 13) with h13 | h13 | h13
            · rcases fin3 (col 8) with h8 | h8 | h8
              · exact e25 (h8.trans h13.symm)
              · rcases fin3 (col 22) with h22 | h22 | h22
                · exact e38 (h13.trans h22.symm)
                · exact e48 (h19.trans h22.symm)
                · rcases fin3 (col 20) with h20 | h20 | h20
                  · rcases fin3 (col 4) with h4 | h4 | h4
                    · exact e14 (h4.trans h20.symm)
                    · rcases fin3 (col 3) with h3 | h3 | h3
                      · exact e11 (h3.trans h20.symm)
                      · exact e10 (h3.trans h19.symm)
                      · rcases fin3 (col 9) with h9 | h9 | h9
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e6 (h2.trans h9.symm)
                          · exact e7 (h2.trans h19.symm)
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · exact e3 (h0.trans h24.symm)
                            · rcases fin3 (col 18) with h18 | h18 | h18
                              · exact e29 (h9.trans h18.symm)
                              · exact e46 (h18.trans h24.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e2 (h0.trans h16.symm)
                                · rcases fin3 (col 7) with h7 | h7 | h7
                                  · exact e22 (h7.trans h9.symm)
                                  · exact e23 (h7.trans h16.symm)
                                  · exact e24 (h7.trans h21.symm)
                                · exact e42 (h16.trans h18.symm)
                            · exact e8 (h2.trans h24.symm)
                        · exact e12 (h4.trans h9.symm)
                        · exact e9 (h3.trans h9.symm)
                    · exact e15 (h4.trans h21.symm)
                  · exact e26 (h8.trans h20.symm)
                  · exact e50 (h20.trans h22.symm)
              · exact e27 (h8.trans h21.symm)
            · exact e30 (h10.trans h13.symm)
            · exact e4 (h1.trans h13.symm)
        · exact e1 (h0.trans h10.symm)
        · rcases fin3 (col 1) with h1 | h1 | h1
          · rcases fin3 (col 13) with h13 | h13 | h13
            · exact e4 (h1.trans h13.symm)
            · exact e30 (h10.trans h13.symm)
            · rcases fin3 (col 22) with h22 | h22 | h22
              · rcases fin3 (col 16) with h16 | h16 | h16
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e23 (h7.trans h16.symm)
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · exact e12 (h4.trans h9.symm)
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · exact e50 (h20.trans h22.symm)
                        · exact e14 (h4.trans h20.symm)
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e9 (h3.trans h9.symm)
                          · exact e10 (h3.trans h19.symm)
                          · exact e11 (h3.trans h20.symm)
                      · exact e15 (h4.trans h21.symm)
                    · exact e22 (h7.trans h9.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e42 (h16.trans h18.symm)
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e8 (h2.trans h24.symm)
                          · exact e7 (h2.trans h19.symm)
                          · exact e6 (h2.trans h9.symm)
                        · exact e46 (h18.trans h24.symm)
                        · exact e3 (h0.trans h24.symm)
                      · exact e29 (h9.trans h18.symm)
                  · exact e24 (h7.trans h21.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · exact e22 (h7.trans h9.symm)
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e13 (h4.trans h17.symm)
                        · exact e45 (h17.trans h19.symm)
                        · rcases fin3 (col 18) with h18 | h18 | h18
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · exact e46 (h18.trans h24.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 25) with h25 | h25 | h25
                                · exact e28 (h8.trans h25.symm)
                                · exact e32 (h10.trans h25.symm)
                                · rcases fin3 (col 11) with h11 | h11 | h11
                                  · rcases fin3 (col 14) with h14 | h14 | h14
                                    · exact e34 (h11.trans h14.symm)
                                    · exact e39 (h14.trans h16.symm)
                                    · rcases fin3 (col 6) with h6 | h6 | h6
                                      · exact e19 (h6.trans h11.symm)
                                      · exact e21 (h6.trans h16.symm)
                                      · rcases fin3 (col 12) with h12 | h12 | h12
                                        · exact e33 (h11.trans h12.symm)
                                        · rcases fin3 (col 15) with h15 | h15 | h15
                                          · rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact e41 (h15.trans h23.symm)
                                            · exact e43 (h16.trans h23.symm)
                                            · exact e40 (h14.trans h23.symm)
                                          · exact e37 (h12.trans h15.symm)
                                          · exact e20 (h6.trans h15.symm)
                                        · exact e36 (h12.trans h14.symm)
                                  · exact e35 (h11.trans h19.symm)
                                  · rcases fin3 (col 14) with h14 | h14 | h14
                                    · rcases fin3 (col 6) with h6 | h6 | h6
                                      · rcases fin3 (col 12) with h12 | h12 | h12
                                        · exact e36 (h12.trans h14.symm)
                                        · rcases fin3 (col 15) with h15 | h15 | h15
                                          · exact e20 (h6.trans h15.symm)
                                          · exact e37 (h12.trans h15.symm)
                                          · rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact e40 (h14.trans h23.symm)
                                            · exact e43 (h16.trans h23.symm)
                                            · exact e41 (h15.trans h23.symm)
                                        · exact e33 (h11.trans h12.symm)
                                      · exact e21 (h6.trans h16.symm)
                                      · exact e19 (h6.trans h11.symm)
                                    · exact e39 (h14.trans h16.symm)
                                    · exact e34 (h11.trans h14.symm)
                              · rcases fin3 (col 20) with h20 | h20 | h20
                                · exact e14 (h4.trans h20.symm)
                                · exact e26 (h8.trans h20.symm)
                                · rcases fin3 (col 3) with h3 | h3 | h3
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact e34 (h11.trans h14.symm)
                                      · exact e39 (h14.trans h16.symm)
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · exact e19 (h6.trans h11.symm)
                                        · exact e21 (h6.trans h16.symm)
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · exact e33 (h11.trans h12.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e41 (h15.trans h23.symm)
                                              · exact e43 (h16.trans h23.symm)
                                              · exact e40 (h14.trans h23.symm)
                                            · exact e37 (h12.trans h15.symm)
                                            · exact e20 (h6.trans h15.symm)
                                          · exact e36 (h12.trans h14.symm)
                                    · exact e35 (h11.trans h19.symm)
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · exact e36 (h12.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e20 (h6.trans h15.symm)
                                            · exact e37 (h12.trans h15.symm)
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e40 (h14.trans h23.symm)
                                              · exact e43 (h16.trans h23.symm)
                                              · exact e41 (h15.trans h23.symm)
                                          · exact e33 (h11.trans h12.symm)
                                        · exact e21 (h6.trans h16.symm)
                                        · exact e19 (h6.trans h11.symm)
                                      · exact e39 (h14.trans h16.symm)
                                      · exact e34 (h11.trans h14.symm)
                                  · exact e9 (h3.trans h9.symm)
                                  · exact e11 (h3.trans h20.symm)
                              · exact e25 (h8.trans h13.symm)
                            · exact e3 (h0.trans h24.symm)
                          · exact e29 (h9.trans h18.symm)
                          · exact e44 (h17.trans h18.symm)
                      · exact e12 (h4.trans h9.symm)
                      · exact e15 (h4.trans h21.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · exact e46 (h18.trans h24.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · rcases fin3 (col 3) with h3 | h3 | h3
                            · rcases fin3 (col 17) with h17 | h17 | h17
                              · exact e44 (h17.trans h18.symm)
                              · exact e45 (h17.trans h19.symm)
                              · rcases fin3 (col 4) with h4 | h4 | h4
                                · rcases fin3 (col 8) with h8 | h8 | h8
                                  · rcases fin3 (col 25) with h25 | h25 | h25
                                    · exact e28 (h8.trans h25.symm)
                                    · exact e32 (h10.trans h25.symm)
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e34 (h11.trans h14.symm)
                                        · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e19 (h6.trans h11.symm)
                                          · exact e21 (h6.trans h16.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e33 (h11.trans h12.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                              · exact e37 (h12.trans h15.symm)
                                              · exact e20 (h6.trans h15.symm)
                                            · exact e36 (h12.trans h14.symm)
                                      · exact e35 (h11.trans h19.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e36 (h12.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e20 (h6.trans h15.symm)
                                              · exact e37 (h12.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                            · exact e33 (h11.trans h12.symm)
                                          · exact e21 (h6.trans h16.symm)
                                          · exact e19 (h6.trans h11.symm)
                                        · exact e39 (h14.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                  · rcases fin3 (col 20) with h20 | h20 | h20
                                    · exact e11 (h3.trans h20.symm)
                                    · exact e26 (h8.trans h20.symm)
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e34 (h11.trans h14.symm)
                                        · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e19 (h6.trans h11.symm)
                                          · exact e21 (h6.trans h16.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e33 (h11.trans h12.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                              · exact e37 (h12.trans h15.symm)
                                              · exact e20 (h6.trans h15.symm)
                                            · exact e36 (h12.trans h14.symm)
                                      · exact e35 (h11.trans h19.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e36 (h12.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e20 (h6.trans h15.symm)
                                              · exact e37 (h12.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                            · exact e33 (h11.trans h12.symm)
                                          · exact e21 (h6.trans h16.symm)
                                          · exact e19 (h6.trans h11.symm)
                                        · exact e39 (h14.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                  · exact e25 (h8.trans h13.symm)
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · exact e11 (h3.trans h20.symm)
                                  · exact e14 (h4.trans h20.symm)
                                  · rcases fin3 (col 8) with h8 | h8 | h8
                                    · rcases fin3 (col 25) with h25 | h25 | h25
                                      · exact e28 (h8.trans h25.symm)
                                      · exact e32 (h10.trans h25.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e34 (h11.trans h14.symm)
                                          · exact e39 (h14.trans h16.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e19 (h6.trans h11.symm)
                                            · exact e21 (h6.trans h16.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e33 (h11.trans h12.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                · exact e37 (h12.trans h15.symm)
                                                · exact e20 (h6.trans h15.symm)
                                              · exact e36 (h12.trans h14.symm)
                                        · exact e35 (h11.trans h19.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e36 (h12.trans h14.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e20 (h6.trans h15.symm)
                                                · exact e37 (h12.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                              · exact e33 (h11.trans h12.symm)
                                            · exact e21 (h6.trans h16.symm)
                                            · exact e19 (h6.trans h11.symm)
                                          · exact e39 (h14.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e34 (h11.trans h14.symm)
                                        · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e19 (h6.trans h11.symm)
                                          · exact e21 (h6.trans h16.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e33 (h11.trans h12.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                              · exact e37 (h12.trans h15.symm)
                                              · exact e20 (h6.trans h15.symm)
                                            · exact e36 (h12.trans h14.symm)
                                      · exact e35 (h11.trans h19.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e36 (h12.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e20 (h6.trans h15.symm)
                                              · exact e37 (h12.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                            · exact e33 (h11.trans h12.symm)
                                          · exact e21 (h6.trans h16.symm)
                                          · exact e19 (h6.trans h11.symm)
                                        · exact e39 (h14.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                    · exact e25 (h8.trans h13.symm)
                                · exact e12 (h4.trans h9.symm)
                            · exact e10 (h3.trans h19.symm)
                            · exact e9 (h3.trans h9.symm)
                          · exact e7 (h2.trans h19.symm)
                          · exact e6 (h2.trans h9.symm)
                        · exact e3 (h0.trans h24.symm)
                      · exact e42 (h16.trans h18.symm)
                      · exact e29 (h9.trans h18.symm)
                  · exact e23 (h7.trans h16.symm)
                  · exact e24 (h7.trans h21.symm)
                · exact e2 (h0.trans h16.symm)
              · exact e48 (h19.trans h22.symm)
              · exact e38 (h13.trans h22.symm)
          · exact e5 (h1.trans h19.symm)
          · exact e0 (h0.trans h1.symm)
      · exact e31 (h10.trans h21.symm)
  · rcases fin3 (col 21) with h21 | h21 | h21
    · rcases fin3 (col 10) with h10 | h10 | h10
      · exact e31 (h10.trans h21.symm)
      · rcases fin3 (col 5) with h5 | h5 | h5
        · rcases fin3 (col 25) with h25 | h25 | h25
          · rcases fin3 (col 0) with h0 | h0 | h0
            · rcases fin3 (col 1) with h1 | h1 | h1
              · exact e0 (h0.trans h1.symm)
              · rcases fin3 (col 16) with h16 | h16 | h16
                · exact e2 (h0.trans h16.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e24 (h7.trans h21.symm)
                  · exact e23 (h7.trans h16.symm)
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e29 (h9.trans h18.symm)
                      · exact e42 (h16.trans h18.symm)
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · exact e3 (h0.trans h24.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e6 (h2.trans h9.symm)
                          · exact e8 (h2.trans h24.symm)
                          · exact e7 (h2.trans h19.symm)
                        · exact e46 (h18.trans h24.symm)
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · exact e15 (h4.trans h21.symm)
                      · exact e12 (h4.trans h9.symm)
                      · rcases fin3 (col 2) with h2 | h2 | h2
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · exact e11 (h3.trans h20.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e27 (h8.trans h21.symm)
                              · exact e26 (h8.trans h20.symm)
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h13.trans h22.symm)
                                  · exact e50 (h20.trans h22.symm)
                                  · exact e48 (h19.trans h22.symm)
                                · exact e4 (h1.trans h13.symm)
                                · exact e25 (h8.trans h13.symm)
                            · exact e14 (h4.trans h20.symm)
                          · exact e9 (h3.trans h9.symm)
                          · exact e10 (h3.trans h19.symm)
                        · exact e6 (h2.trans h9.symm)
                        · exact e7 (h2.trans h19.symm)
                    · exact e22 (h7.trans h9.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e24 (h7.trans h21.symm)
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e29 (h9.trans h18.symm)
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · exact e3 (h0.trans h24.symm)
                        · exact e46 (h18.trans h24.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e6 (h2.trans h9.symm)
                          · rcases fin3 (col 3) with h3 | h3 | h3
                            · exact e9 (h3.trans h9.symm)
                            · rcases fin3 (col 17) with h17 | h17 | h17
                              · rcases fin3 (col 4) with h4 | h4 | h4
                                · exact e12 (h4.trans h9.symm)
                                · rcases fin3 (col 8) with h8 | h8 | h8
                                  · exact e27 (h8.trans h21.symm)
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact e34 (h11.trans h14.symm)
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · exact e19 (h6.trans h11.symm)
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · exact e33 (h11.trans h12.symm)
                                          · exact e36 (h12.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e41 (h15.trans h23.symm)
                                              · exact e40 (h14.trans h23.symm)
                                              · exact e43 (h16.trans h23.symm)
                                            · exact e20 (h6.trans h15.symm)
                                            · exact e37 (h12.trans h15.symm)
                                        · exact e21 (h6.trans h16.symm)
                                      · exact e39 (h14.trans h16.symm)
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · exact e36 (h12.trans h14.symm)
                                          · exact e33 (h11.trans h12.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e20 (h6.trans h15.symm)
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e40 (h14.trans h23.symm)
                                              · exact e41 (h15.trans h23.symm)
                                              · exact e43 (h16.trans h23.symm)
                                            · exact e37 (h12.trans h15.symm)
                                        · exact e19 (h6.trans h11.symm)
                                        · exact e21 (h6.trans h16.symm)
                                      · exact e34 (h11.trans h14.symm)
                                      · exact e39 (h14.trans h16.symm)
                                    · exact e35 (h11.trans h19.symm)
                                  · rcases fin3 (col 13) with h13 | h13 | h13
                                    · rcases fin3 (col 20) with h20 | h20 | h20
                                      · rcases fin3 (col 22) with h22 | h22 | h22
                                        · exact e38 (h13.trans h22.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact e34 (h11.trans h14.symm)
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact e19 (h6.trans h11.symm)
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact e33 (h11.trans h12.symm)
                                                · exact e36 (h12.trans h14.symm)
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e41 (h15.trans h23.symm)
                                                    · exact e40 (h14.trans h23.symm)
                                                    · exact e43 (h16.trans h23.symm)
                                                  · exact e20 (h6.trans h15.symm)
                                                  · exact e37 (h12.trans h15.symm)
                                              · exact e21 (h6.trans h16.symm)
                                            · exact e39 (h14.trans h16.symm)
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact e36 (h12.trans h14.symm)
                                                · exact e33 (h11.trans h12.symm)
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · exact e20 (h6.trans h15.symm)
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e40 (h14.trans h23.symm)
                                                    · exact e41 (h15.trans h23.symm)
                                                    · exact e43 (h16.trans h23.symm)
                                                  · exact e37 (h12.trans h15.symm)
                                              · exact e19 (h6.trans h11.symm)
                                              · exact e21 (h6.trans h16.symm)
                                            · exact e34 (h11.trans h14.symm)
                                            · exact e39 (h14.trans h16.symm)
                                          · exact e35 (h11.trans h19.symm)
                                        · exact e48 (h19.trans h22.symm)
                                      · exact e11 (h3.trans h20.symm)
                                      · exact e26 (h8.trans h20.symm)
                                    · exact e4 (h1.trans h13.symm)
                                    · exact e25 (h8.trans h13.symm)
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e50 (h20.trans h22.symm)
                                    · rcases fin3 (col 8) with h8 | h8 | h8
                                      · exact e26 (h8.trans h20.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e34 (h11.trans h14.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e19 (h6.trans h11.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e33 (h11.trans h12.symm)
                                              · exact e36 (h12.trans h14.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                · exact e20 (h6.trans h15.symm)
                                                · exact e37 (h12.trans h15.symm)
                                            · exact e21 (h6.trans h16.symm)
                                          · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e36 (h12.trans h14.symm)
                                              · exact e33 (h11.trans h12.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e20 (h6.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                · exact e37 (h12.trans h15.symm)
                                            · exact e19 (h6.trans h11.symm)
                                            · exact e21 (h6.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                          · exact e39 (h14.trans h16.symm)
                                        · exact e35 (h11.trans h19.symm)
                                      · rcases fin3 (col 13) with h13 | h13 | h13
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact e34 (h11.trans h14.symm)
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact e19 (h6.trans h11.symm)
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact e33 (h11.trans h12.symm)
                                                · exact e36 (h12.trans h14.symm)
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e41 (h15.trans h23.symm)
                                                    · exact e40 (h14.trans h23.symm)
                                                    · exact e43 (h16.trans h23.symm)
                                                  · exact e20 (h6.trans h15.symm)
                                                  · exact e37 (h12.trans h15.symm)
                                              · exact e21 (h6.trans h16.symm)
                                            · exact e39 (h14.trans h16.symm)
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact e36 (h12.trans h14.symm)
                                                · exact e33 (h11.trans h12.symm)
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · exact e20 (h6.trans h15.symm)
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e40 (h14.trans h23.symm)
                                                    · exact e41 (h15.trans h23.symm)
                                                    · exact e43 (h16.trans h23.symm)
                                                  · exact e37 (h12.trans h15.symm)
                                              · exact e19 (h6.trans h11.symm)
                                              · exact e21 (h6.trans h16.symm)
                                            · exact e34 (h11.trans h14.symm)
                                            · exact e39 (h14.trans h16.symm)
                                          · exact e35 (h11.trans h19.symm)
                                        · exact e4 (h1.trans h13.symm)
                                        · exact e25 (h8.trans h13.symm)
                                    · exact e48 (h19.trans h22.symm)
                                  · exact e11 (h3.trans h20.symm)
                                  · exact e14 (h4.trans h20.symm)
                              · exact e44 (h17.trans h18.symm)
                              · exact e45 (h17.trans h19.symm)
                            · exact e10 (h3.trans h19.symm)
                          · exact e7 (h2.trans h19.symm)
                      · exact e42 (h16.trans h18.symm)
                    · exact e22 (h7.trans h9.symm)
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · exact e15 (h4.trans h21.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · rcases fin3 (col 18) with h18 | h18 | h18
                          · exact e44 (h17.trans h18.symm)
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · exact e3 (h0.trans h24.symm)
                            · exact e46 (h18.trans h24.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e27 (h8.trans h21.symm)
                              · rcases fin3 (col 11) with h11 | h11 | h11
                                · rcases fin3 (col 14) with h14 | h14 | h14
                                  · exact e34 (h11.trans h14.symm)
                                  · rcases fin3 (col 6) with h6 | h6 | h6
                                    · exact e19 (h6.trans h11.symm)
                                    · rcases fin3 (col 12) with h12 | h12 | h12
                                      · exact e33 (h11.trans h12.symm)
                                      · exact e36 (h12.trans h14.symm)
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · rcases fin3 (col 23) with h23 | h23 | h23
                                          · exact e41 (h15.trans h23.symm)
                                          · exact e40 (h14.trans h23.symm)
                                          · exact e43 (h16.trans h23.symm)
                                        · exact e20 (h6.trans h15.symm)
                                        · exact e37 (h12.trans h15.symm)
                                    · exact e21 (h6.trans h16.symm)
                                  · exact e39 (h14.trans h16.symm)
                                · rcases fin3 (col 14) with h14 | h14 | h14
                                  · rcases fin3 (col 6) with h6 | h6 | h6
                                    · rcases fin3 (col 12) with h12 | h12 | h12
                                      · exact e36 (h12.trans h14.symm)
                                      · exact e33 (h11.trans h12.symm)
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e20 (h6.trans h15.symm)
                                        · rcases fin3 (col 23) with h23 | h23 | h23
                                          · exact e40 (h14.trans h23.symm)
                                          · exact e41 (h15.trans h23.symm)
                                          · exact e43 (h16.trans h23.symm)
                                        · exact e37 (h12.trans h15.symm)
                                    · exact e19 (h6.trans h11.symm)
                                    · exact e21 (h6.trans h16.symm)
                                  · exact e34 (h11.trans h14.symm)
                                  · exact e39 (h14.trans h16.symm)
                                · exact e35 (h11.trans h19.symm)
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h20.symm)
                                    · rcases fin3 (col 22) with h22 | h22 | h22
                                      · exact e38 (h13.trans h22.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e34 (h11.trans h14.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e19 (h6.trans h11.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e33 (h11.trans h12.symm)
                                              · exact e36 (h12.trans h14.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                · exact e20 (h6.trans h15.symm)
                                                · exact e37 (h12.trans h15.symm)
                                            · exact e21 (h6.trans h16.symm)
                                          · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e36 (h12.trans h14.symm)
                                              · exact e33 (h11.trans h12.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e20 (h6.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                · exact e37 (h12.trans h15.symm)
                                            · exact e19 (h6.trans h11.symm)
                                            · exact e21 (h6.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                          · exact e39 (h14.trans h16.symm)
                                        · exact e35 (h11.trans h19.symm)
                                      · exact e48 (h19.trans h22.symm)
                                    · exact e9 (h3.trans h9.symm)
                                  · exact e14 (h4.trans h20.symm)
                                  · exact e26 (h8.trans h20.symm)
                                · exact e4 (h1.trans h13.symm)
                                · exact e25 (h8.trans h13.symm)
                          · exact e29 (h9.trans h18.symm)
                        · exact e13 (h4.trans h17.symm)
                        · exact e45 (h17.trans h19.symm)
                      · exact e12 (h4.trans h9.symm)
                  · exact e23 (h7.trans h16.symm)
              · exact e5 (h1.trans h19.symm)
            · exact e1 (h0.trans h10.symm)
            · rcases fin3 (col 24) with h24 | h24 | h24
              · exact e18 (h5.trans h24.symm)
              · rcases fin3 (col 2) with h2 | h2 | h2
                · rcases fin3 (col 16) with h16 | h16 | h16
                  · rcases fin3 (col 18) with h18 | h18 | h18
                    · exact e42 (h16.trans h18.symm)
                    · exact e46 (h18.trans h24.symm)
                    · rcases fin3 (col 9) with h9 | h9 | h9
                      · exact e6 (h2.trans h9.symm)
                      · rcases fin3 (col 4) with h4 | h4 | h4
                        · exact e15 (h4.trans h21.symm)
                        · exact e12 (h4.trans h9.symm)
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · exact e11 (h3.trans h20.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e27 (h8.trans h21.symm)
                              · exact e26 (h8.trans h20.symm)
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h13.trans h22.symm)
                                  · exact e50 (h20.trans h22.symm)
                                  · exact e48 (h19.trans h22.symm)
                                · exact e30 (h10.trans h13.symm)
                                · exact e25 (h8.trans h13.symm)
                            · exact e14 (h4.trans h20.symm)
                          · exact e9 (h3.trans h9.symm)
                          · exact e10 (h3.trans h19.symm)
                      · exact e29 (h9.trans h18.symm)
                  · rcases fin3 (col 7) with h7 | h7 | h7
                    · exact e24 (h7.trans h21.symm)
                    · exact e23 (h7.trans h16.symm)
                    · rcases fin3 (col 9) with h9 | h9 | h9
                      · exact e6 (h2.trans h9.symm)
                      · rcases fin3 (col 4) with h4 | h4 | h4
                        · exact e15 (h4.trans h21.symm)
                        · exact e12 (h4.trans h9.symm)
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · exact e11 (h3.trans h20.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e27 (h8.trans h21.symm)
                              · exact e26 (h8.trans h20.symm)
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h13.trans h22.symm)
                                  · exact e50 (h20.trans h22.symm)
                                  · exact e48 (h19.trans h22.symm)
                                · exact e30 (h10.trans h13.symm)
                                · exact e25 (h8.trans h13.symm)
                            · exact e14 (h4.trans h20.symm)
                          · exact e9 (h3.trans h9.symm)
                          · exact e10 (h3.trans h19.symm)
                      · exact e22 (h7.trans h9.symm)
                  · exact e2 (h0.trans h16.symm)
                · exact e8 (h2.trans h24.symm)
                · exact e7 (h2.trans h19.symm)
              · exact e3 (h0.trans h24.symm)
          · exact e32 (h10.trans h25.symm)
          · exact e49 (h19.trans h25.symm)
        · exact e16 (h5.trans h10.symm)
        · exact e17 (h5.trans h19.symm)
      · rcases fin3 (col 0) with h0 | h0 | h0
        · rcases fin3 (col 1) with h1 | h1 | h1
          · exact e0 (h0.trans h1.symm)
          · rcases fin3 (col 13) with h13 | h13 | h13
            · rcases fin3 (col 22) with h22 | h22 | h22
              · exact e38 (h13.trans h22.symm)
              · rcases fin3 (col 16) with h16 | h16 | h16
                · exact e2 (h0.trans h16.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e24 (h7.trans h21.symm)
                  · exact e23 (h7.trans h16.symm)
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e29 (h9.trans h18.symm)
                      · exact e42 (h16.trans h18.symm)
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · exact e3 (h0.trans h24.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e6 (h2.trans h9.symm)
                          · exact e8 (h2.trans h24.symm)
                          · exact e7 (h2.trans h19.symm)
                        · exact e46 (h18.trans h24.symm)
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · exact e15 (h4.trans h21.symm)
                      · exact e12 (h4.trans h9.symm)
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e11 (h3.trans h20.symm)
                          · exact e9 (h3.trans h9.symm)
                          · exact e10 (h3.trans h19.symm)
                        · exact e50 (h20.trans h22.symm)
                        · exact e14 (h4.trans h20.symm)
                    · exact e22 (h7.trans h9.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e24 (h7.trans h21.symm)
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e29 (h9.trans h18.symm)
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · exact e3 (h0.trans h24.symm)
                        · exact e46 (h18.trans h24.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e6 (h2.trans h9.symm)
                          · rcases fin3 (col 3) with h3 | h3 | h3
                            · exact e9 (h3.trans h9.symm)
                            · rcases fin3 (col 17) with h17 | h17 | h17
                              · rcases fin3 (col 4) with h4 | h4 | h4
                                · exact e12 (h4.trans h9.symm)
                                · rcases fin3 (col 8) with h8 | h8 | h8
                                  · exact e25 (h8.trans h13.symm)
                                  · rcases fin3 (col 25) with h25 | h25 | h25
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e34 (h11.trans h14.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e19 (h6.trans h11.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e33 (h11.trans h12.symm)
                                            · exact e36 (h12.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                              · exact e20 (h6.trans h15.symm)
                                              · exact e37 (h12.trans h15.symm)
                                          · exact e21 (h6.trans h16.symm)
                                        · exact e39 (h14.trans h16.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e36 (h12.trans h14.symm)
                                            · exact e33 (h11.trans h12.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e20 (h6.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                              · exact e37 (h12.trans h15.symm)
                                          · exact e19 (h6.trans h11.symm)
                                          · exact e21 (h6.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                        · exact e39 (h14.trans h16.symm)
                                      · exact e35 (h11.trans h19.symm)
                                    · exact e28 (h8.trans h25.symm)
                                    · exact e32 (h10.trans h25.symm)
                                  · rcases fin3 (col 20) with h20 | h20 | h20
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e34 (h11.trans h14.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e19 (h6.trans h11.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e33 (h11.trans h12.symm)
                                            · exact e36 (h12.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                              · exact e20 (h6.trans h15.symm)
                                              · exact e37 (h12.trans h15.symm)
                                          · exact e21 (h6.trans h16.symm)
                                        · exact e39 (h14.trans h16.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e36 (h12.trans h14.symm)
                                            · exact e33 (h11.trans h12.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e20 (h6.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                              · exact e37 (h12.trans h15.symm)
                                          · exact e19 (h6.trans h11.symm)
                                          · exact e21 (h6.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                        · exact e39 (h14.trans h16.symm)
                                      · exact e35 (h11.trans h19.symm)
                                    · exact e11 (h3.trans h20.symm)
                                    · exact e26 (h8.trans h20.symm)
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · rcases fin3 (col 8) with h8 | h8 | h8
                                    · exact e25 (h8.trans h13.symm)
                                    · rcases fin3 (col 25) with h25 | h25 | h25
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e34 (h11.trans h14.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e19 (h6.trans h11.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e33 (h11.trans h12.symm)
                                              · exact e36 (h12.trans h14.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                · exact e20 (h6.trans h15.symm)
                                                · exact e37 (h12.trans h15.symm)
                                            · exact e21 (h6.trans h16.symm)
                                          · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e36 (h12.trans h14.symm)
                                              · exact e33 (h11.trans h12.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e20 (h6.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                · exact e37 (h12.trans h15.symm)
                                            · exact e19 (h6.trans h11.symm)
                                            · exact e21 (h6.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                          · exact e39 (h14.trans h16.symm)
                                        · exact e35 (h11.trans h19.symm)
                                      · exact e28 (h8.trans h25.symm)
                                      · exact e32 (h10.trans h25.symm)
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e34 (h11.trans h14.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e19 (h6.trans h11.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e33 (h11.trans h12.symm)
                                            · exact e36 (h12.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                              · exact e20 (h6.trans h15.symm)
                                              · exact e37 (h12.trans h15.symm)
                                          · exact e21 (h6.trans h16.symm)
                                        · exact e39 (h14.trans h16.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e36 (h12.trans h14.symm)
                                            · exact e33 (h11.trans h12.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e20 (h6.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                              · exact e37 (h12.trans h15.symm)
                                          · exact e19 (h6.trans h11.symm)
                                          · exact e21 (h6.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                        · exact e39 (h14.trans h16.symm)
                                      · exact e35 (h11.trans h19.symm)
                                  · exact e11 (h3.trans h20.symm)
                                  · exact e14 (h4.trans h20.symm)
                              · exact e44 (h17.trans h18.symm)
                              · exact e45 (h17.trans h19.symm)
                            · exact e10 (h3.trans h19.symm)
                          · exact e7 (h2.trans h19.symm)
                      · exact e42 (h16.trans h18.symm)
                    · exact e22 (h7.trans h9.symm)
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · exact e15 (h4.trans h21.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · rcases fin3 (col 18) with h18 | h18 | h18
                          · exact e44 (h17.trans h18.symm)
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · exact e3 (h0.trans h24.symm)
                            · exact e46 (h18.trans h24.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e25 (h8.trans h13.symm)
                              · rcases fin3 (col 25) with h25 | h25 | h25
                                · rcases fin3 (col 11) with h11 | h11 | h11
                                  · rcases fin3 (col 14) with h14 | h14 | h14
                                    · exact e34 (h11.trans h14.symm)
                                    · rcases fin3 (col 6) with h6 | h6 | h6
                                      · exact e19 (h6.trans h11.symm)
                                      · rcases fin3 (col 12) with h12 | h12 | h12
                                        · exact e33 (h11.trans h12.symm)
                                        · exact e36 (h12.trans h14.symm)
                                        · rcases fin3 (col 15) with h15 | h15 | h15
                                          · rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact e41 (h15.trans h23.symm)
                                            · exact e40 (h14.trans h23.symm)
                                            · exact e43 (h16.trans h23.symm)
                                          · exact e20 (h6.trans h15.symm)
                                          · exact e37 (h12.trans h15.symm)
                                      · exact e21 (h6.trans h16.symm)
                                    · exact e39 (h14.trans h16.symm)
                                  · rcases fin3 (col 14) with h14 | h14 | h14
                                    · rcases fin3 (col 6) with h6 | h6 | h6
                                      · rcases fin3 (col 12) with h12 | h12 | h12
                                        · exact e36 (h12.trans h14.symm)
                                        · exact e33 (h11.trans h12.symm)
                                        · rcases fin3 (col 15) with h15 | h15 | h15
                                          · exact e20 (h6.trans h15.symm)
                                          · rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact e40 (h14.trans h23.symm)
                                            · exact e41 (h15.trans h23.symm)
                                            · exact e43 (h16.trans h23.symm)
                                          · exact e37 (h12.trans h15.symm)
                                      · exact e19 (h6.trans h11.symm)
                                      · exact e21 (h6.trans h16.symm)
                                    · exact e34 (h11.trans h14.symm)
                                    · exact e39 (h14.trans h16.symm)
                                  · exact e35 (h11.trans h19.symm)
                                · exact e28 (h8.trans h25.symm)
                                · exact e32 (h10.trans h25.symm)
                              · rcases fin3 (col 20) with h20 | h20 | h20
                                · rcases fin3 (col 3) with h3 | h3 | h3
                                  · exact e11 (h3.trans h20.symm)
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact e34 (h11.trans h14.symm)
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · exact e19 (h6.trans h11.symm)
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · exact e33 (h11.trans h12.symm)
                                          · exact e36 (h12.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e41 (h15.trans h23.symm)
                                              · exact e40 (h14.trans h23.symm)
                                              · exact e43 (h16.trans h23.symm)
                                            · exact e20 (h6.trans h15.symm)
                                            · exact e37 (h12.trans h15.symm)
                                        · exact e21 (h6.trans h16.symm)
                                      · exact e39 (h14.trans h16.symm)
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · exact e36 (h12.trans h14.symm)
                                          · exact e33 (h11.trans h12.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e20 (h6.trans h15.symm)
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e40 (h14.trans h23.symm)
                                              · exact e41 (h15.trans h23.symm)
                                              · exact e43 (h16.trans h23.symm)
                                            · exact e37 (h12.trans h15.symm)
                                        · exact e19 (h6.trans h11.symm)
                                        · exact e21 (h6.trans h16.symm)
                                      · exact e34 (h11.trans h14.symm)
                                      · exact e39 (h14.trans h16.symm)
                                    · exact e35 (h11.trans h19.symm)
                                  · exact e9 (h3.trans h9.symm)
                                · exact e14 (h4.trans h20.symm)
                                · exact e26 (h8.trans h20.symm)
                          · exact e29 (h9.trans h18.symm)
                        · exact e13 (h4.trans h17.symm)
                        · exact e45 (h17.trans h19.symm)
                      · exact e12 (h4.trans h9.symm)
                  · exact e23 (h7.trans h16.symm)
              · exact e48 (h19.trans h22.symm)
            · exact e4 (h1.trans h13.symm)
            · exact e30 (h10.trans h13.symm)
          · exact e5 (h1.trans h19.symm)
        · rcases fin3 (col 1) with h1 | h1 | h1
          · rcases fin3 (col 13) with h13 | h13 | h13
            · exact e4 (h1.trans h13.symm)
            · rcases fin3 (col 8) with h8 | h8 | h8
              · exact e27 (h8.trans h21.symm)
              · exact e25 (h8.trans h13.symm)
              · rcases fin3 (col 22) with h22 | h22 | h22
                · rcases fin3 (col 20) with h20 | h20 | h20
                  · exact e50 (h20.trans h22.symm)
                  · rcases fin3 (col 4) with h4 | h4 | h4
                    · exact e15 (h4.trans h21.symm)
                    · exact e14 (h4.trans h20.symm)
                    · rcases fin3 (col 3) with h3 | h3 | h3
                      · rcases fin3 (col 9) with h9 | h9 | h9
                        · exact e9 (h3.trans h9.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · exact e8 (h2.trans h24.symm)
                            · exact e3 (h0.trans h24.symm)
                            · rcases fin3 (col 18) with h18 | h18 | h18
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e42 (h16.trans h18.symm)
                                · exact e2 (h0.trans h16.symm)
                                · rcases fin3 (col 7) with h7 | h7 | h7
                                  · exact e24 (h7.trans h21.symm)
                                  · exact e22 (h7.trans h9.symm)
                                  · exact e23 (h7.trans h16.symm)
                              · exact e29 (h9.trans h18.symm)
                              · exact e46 (h18.trans h24.symm)
                          · exact e6 (h2.trans h9.symm)
                          · exact e7 (h2.trans h19.symm)
                        · exact e12 (h4.trans h9.symm)
                      · exact e11 (h3.trans h20.symm)
                      · exact e10 (h3.trans h19.symm)
                  · exact e26 (h8.trans h20.symm)
                · exact e38 (h13.trans h22.symm)
                · exact e48 (h19.trans h22.symm)
            · exact e30 (h10.trans h13.symm)
          · exact e0 (h0.trans h1.symm)
          · exact e5 (h1.trans h19.symm)
        · exact e1 (h0.trans h10.symm)
    · rcases fin3 (col 10) with h10 | h10 | h10
      · rcases fin3 (col 5) with h5 | h5 | h5
        · exact e16 (h5.trans h10.symm)
        · rcases fin3 (col 25) with h25 | h25 | h25
          · exact e32 (h10.trans h25.symm)
          · rcases fin3 (col 0) with h0 | h0 | h0
            · exact e1 (h0.trans h10.symm)
            · rcases fin3 (col 1) with h1 | h1 | h1
              · rcases fin3 (col 16) with h16 | h16 | h16
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e23 (h7.trans h16.symm)
                  · exact e24 (h7.trans h21.symm)
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · exact e12 (h4.trans h9.symm)
                      · exact e15 (h4.trans h21.symm)
                      · rcases fin3 (col 2) with h2 | h2 | h2
                        · exact e6 (h2.trans h9.symm)
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e9 (h3.trans h9.symm)
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e26 (h8.trans h20.symm)
                              · exact e27 (h8.trans h21.symm)
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · exact e4 (h1.trans h13.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e50 (h20.trans h22.symm)
                                  · exact e38 (h13.trans h22.symm)
                                  · exact e48 (h19.trans h22.symm)
                                · exact e25 (h8.trans h13.symm)
                            · exact e11 (h3.trans h20.symm)
                            · exact e14 (h4.trans h20.symm)
                          · exact e10 (h3.trans h19.symm)
                        · exact e7 (h2.trans h19.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e42 (h16.trans h18.symm)
                      · exact e29 (h9.trans h18.symm)
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e8 (h2.trans h24.symm)
                          · exact e6 (h2.trans h9.symm)
                          · exact e7 (h2.trans h19.symm)
                        · exact e3 (h0.trans h24.symm)
                        · exact e46 (h18.trans h24.symm)
                    · exact e22 (h7.trans h9.symm)
                · exact e2 (h0.trans h16.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · exact e22 (h7.trans h9.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · exact e46 (h18.trans h24.symm)
                        · exact e3 (h0.trans h24.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · rcases fin3 (col 3) with h3 | h3 | h3
                            · rcases fin3 (col 17) with h17 | h17 | h17
                              · exact e44 (h17.trans h18.symm)
                              · rcases fin3 (col 4) with h4 | h4 | h4
                                · rcases fin3 (col 8) with h8 | h8 | h8
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact e34 (h11.trans h14.symm)
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · exact e19 (h6.trans h11.symm)
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · exact e33 (h11.trans h12.symm)
                                          · exact e36 (h12.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e41 (h15.trans h23.symm)
                                              · exact e40 (h14.trans h23.symm)
                                              · exact e43 (h16.trans h23.symm)
                                            · exact e20 (h6.trans h15.symm)
                                            · exact e37 (h12.trans h15.symm)
                                        · exact e21 (h6.trans h16.symm)
                                      · exact e39 (h14.trans h16.symm)
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · exact e36 (h12.trans h14.symm)
                                          · exact e33 (h11.trans h12.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e20 (h6.trans h15.symm)
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e40 (h14.trans h23.symm)
                                              · exact e41 (h15.trans h23.symm)
                                              · exact e43 (h16.trans h23.symm)
                                            · exact e37 (h12.trans h15.symm)
                                        · exact e19 (h6.trans h11.symm)
                                        · exact e21 (h6.trans h16.symm)
                                      · exact e34 (h11.trans h14.symm)
                                      · exact e39 (h14.trans h16.symm)
                                    · exact e35 (h11.trans h19.symm)
                                  · exact e27 (h8.trans h21.symm)
                                  · rcases fin3 (col 13) with h13 | h13 | h13
                                    · exact e4 (h1.trans h13.symm)
                                    · rcases fin3 (col 20) with h20 | h20 | h20
                                      · exact e11 (h3.trans h20.symm)
                                      · rcases fin3 (col 22) with h22 | h22 | h22
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact e34 (h11.trans h14.symm)
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact e19 (h6.trans h11.symm)
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact e33 (h11.trans h12.symm)
                                                · exact e36 (h12.trans h14.symm)
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e41 (h15.trans h23.symm)
                                                    · exact e40 (h14.trans h23.symm)
                                                    · exact e43 (h16.trans h23.symm)
                                                  · exact e20 (h6.trans h15.symm)
                                                  · exact e37 (h12.trans h15.symm)
                                              · exact e21 (h6.trans h16.symm)
                                            · exact e39 (h14.trans h16.symm)
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact e36 (h12.trans h14.symm)
                                                · exact e33 (h11.trans h12.symm)
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · exact e20 (h6.trans h15.symm)
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e40 (h14.trans h23.symm)
                                                    · exact e41 (h15.trans h23.symm)
                                                    · exact e43 (h16.trans h23.symm)
                                                  · exact e37 (h12.trans h15.symm)
                                              · exact e19 (h6.trans h11.symm)
                                              · exact e21 (h6.trans h16.symm)
                                            · exact e34 (h11.trans h14.symm)
                                            · exact e39 (h14.trans h16.symm)
                                          · exact e35 (h11.trans h19.symm)
                                        · exact e38 (h13.trans h22.symm)
                                        · exact e48 (h19.trans h22.symm)
                                      · exact e26 (h8.trans h20.symm)
                                    · exact e25 (h8.trans h13.symm)
                                · exact e12 (h4.trans h9.symm)
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · exact e11 (h3.trans h20.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · rcases fin3 (col 8) with h8 | h8 | h8
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e34 (h11.trans h14.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e19 (h6.trans h11.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e33 (h11.trans h12.symm)
                                              · exact e36 (h12.trans h14.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                · exact e20 (h6.trans h15.symm)
                                                · exact e37 (h12.trans h15.symm)
                                            · exact e21 (h6.trans h16.symm)
                                          · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e36 (h12.trans h14.symm)
                                              · exact e33 (h11.trans h12.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e20 (h6.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                · exact e37 (h12.trans h15.symm)
                                            · exact e19 (h6.trans h11.symm)
                                            · exact e21 (h6.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                          · exact e39 (h14.trans h16.symm)
                                        · exact e35 (h11.trans h19.symm)
                                      · exact e26 (h8.trans h20.symm)
                                      · rcases fin3 (col 13) with h13 | h13 | h13
                                        · exact e4 (h1.trans h13.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · exact e34 (h11.trans h14.symm)
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · exact e19 (h6.trans h11.symm)
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact e33 (h11.trans h12.symm)
                                                · exact e36 (h12.trans h14.symm)
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e41 (h15.trans h23.symm)
                                                    · exact e40 (h14.trans h23.symm)
                                                    · exact e43 (h16.trans h23.symm)
                                                  · exact e20 (h6.trans h15.symm)
                                                  · exact e37 (h12.trans h15.symm)
                                              · exact e21 (h6.trans h16.symm)
                                            · exact e39 (h14.trans h16.symm)
                                          · rcases fin3 (col 14) with h14 | h14 | h14
                                            · rcases fin3 (col 6) with h6 | h6 | h6
                                              · rcases fin3 (col 12) with h12 | h12 | h12
                                                · exact e36 (h12.trans h14.symm)
                                                · exact e33 (h11.trans h12.symm)
                                                · rcases fin3 (col 15) with h15 | h15 | h15
                                                  · exact e20 (h6.trans h15.symm)
                                                  · rcases fin3 (col 23) with h23 | h23 | h23
                                                    · exact e40 (h14.trans h23.symm)
                                                    · exact e41 (h15.trans h23.symm)
                                                    · exact e43 (h16.trans h23.symm)
                                                  · exact e37 (h12.trans h15.symm)
                                              · exact e19 (h6.trans h11.symm)
                                              · exact e21 (h6.trans h16.symm)
                                            · exact e34 (h11.trans h14.symm)
                                            · exact e39 (h14.trans h16.symm)
                                          · exact e35 (h11.trans h19.symm)
                                        · exact e25 (h8.trans h13.symm)
                                    · exact e50 (h20.trans h22.symm)
                                    · exact e48 (h19.trans h22.symm)
                                  · exact e14 (h4.trans h20.symm)
                              · exact e45 (h17.trans h19.symm)
                            · exact e9 (h3.trans h9.symm)
                            · exact e10 (h3.trans h19.symm)
                          · exact e6 (h2.trans h9.symm)
                          · exact e7 (h2.trans h19.symm)
                      · exact e29 (h9.trans h18.symm)
                      · exact e42 (h16.trans h18.symm)
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e13 (h4.trans h17.symm)
                        · rcases fin3 (col 18) with h18 | h18 | h18
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · exact e46 (h18.trans h24.symm)
                            · exact e3 (h0.trans h24.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 11) with h11 | h11 | h11
                                · rcases fin3 (col 14) with h14 | h14 | h14
                                  · exact e34 (h11.trans h14.symm)
                                  · rcases fin3 (col 6) with h6 | h6 | h6
                                    · exact e19 (h6.trans h11.symm)
                                    · rcases fin3 (col 12) with h12 | h12 | h12
                                      · exact e33 (h11.trans h12.symm)
                                      · exact e36 (h12.trans h14.symm)
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · rcases fin3 (col 23) with h23 | h23 | h23
                                          · exact e41 (h15.trans h23.symm)
                                          · exact e40 (h14.trans h23.symm)
                                          · exact e43 (h16.trans h23.symm)
                                        · exact e20 (h6.trans h15.symm)
                                        · exact e37 (h12.trans h15.symm)
                                    · exact e21 (h6.trans h16.symm)
                                  · exact e39 (h14.trans h16.symm)
                                · rcases fin3 (col 14) with h14 | h14 | h14
                                  · rcases fin3 (col 6) with h6 | h6 | h6
                                    · rcases fin3 (col 12) with h12 | h12 | h12
                                      · exact e36 (h12.trans h14.symm)
                                      · exact e33 (h11.trans h12.symm)
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e20 (h6.trans h15.symm)
                                        · rcases fin3 (col 23) with h23 | h23 | h23
                                          · exact e40 (h14.trans h23.symm)
                                          · exact e41 (h15.trans h23.symm)
                                          · exact e43 (h16.trans h23.symm)
                                        · exact e37 (h12.trans h15.symm)
                                    · exact e19 (h6.trans h11.symm)
                                    · exact e21 (h6.trans h16.symm)
                                  · exact e34 (h11.trans h14.symm)
                                  · exact e39 (h14.trans h16.symm)
                                · exact e35 (h11.trans h19.symm)
                              · exact e27 (h8.trans h21.symm)
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · exact e4 (h1.trans h13.symm)
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · exact e14 (h4.trans h20.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 22) with h22 | h22 | h22
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e34 (h11.trans h14.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e19 (h6.trans h11.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e33 (h11.trans h12.symm)
                                              · exact e36 (h12.trans h14.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                · exact e20 (h6.trans h15.symm)
                                                · exact e37 (h12.trans h15.symm)
                                            · exact e21 (h6.trans h16.symm)
                                          · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e36 (h12.trans h14.symm)
                                              · exact e33 (h11.trans h12.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e20 (h6.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                · exact e37 (h12.trans h15.symm)
                                            · exact e19 (h6.trans h11.symm)
                                            · exact e21 (h6.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                          · exact e39 (h14.trans h16.symm)
                                        · exact e35 (h11.trans h19.symm)
                                      · exact e38 (h13.trans h22.symm)
                                      · exact e48 (h19.trans h22.symm)
                                    · exact e11 (h3.trans h20.symm)
                                    · exact e9 (h3.trans h9.symm)
                                  · exact e26 (h8.trans h20.symm)
                                · exact e25 (h8.trans h13.symm)
                          · exact e44 (h17.trans h18.symm)
                          · exact e29 (h9.trans h18.symm)
                        · exact e45 (h17.trans h19.symm)
                      · exact e15 (h4.trans h21.symm)
                      · exact e12 (h4.trans h9.symm)
                  · exact e24 (h7.trans h21.symm)
                  · exact e23 (h7.trans h16.symm)
              · exact e0 (h0.trans h1.symm)
              · exact e5 (h1.trans h19.symm)
            · rcases fin3 (col 24) with h24 | h24 | h24
              · rcases fin3 (col 2) with h2 | h2 | h2
                · exact e8 (h2.trans h24.symm)
                · rcases fin3 (col 16) with h16 | h16 | h16
                  · rcases fin3 (col 7) with h7 | h7 | h7
                    · exact e23 (h7.trans h16.symm)
                    · exact e24 (h7.trans h21.symm)
                    · rcases fin3 (col 9) with h9 | h9 | h9
                      · rcases fin3 (col 4) with h4 | h4 | h4
                        · exact e12 (h4.trans h9.symm)
                        · exact e15 (h4.trans h21.symm)
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e9 (h3.trans h9.symm)
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e26 (h8.trans h20.symm)
                              · exact e27 (h8.trans h21.symm)
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · exact e30 (h10.trans h13.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e50 (h20.trans h22.symm)
                                  · exact e38 (h13.trans h22.symm)
                                  · exact e48 (h19.trans h22.symm)
                                · exact e25 (h8.trans h13.symm)
                            · exact e11 (h3.trans h20.symm)
                            · exact e14 (h4.trans h20.symm)
                          · exact e10 (h3.trans h19.symm)
                      · exact e6 (h2.trans h9.symm)
                      · exact e22 (h7.trans h9.symm)
                  · rcases fin3 (col 18) with h18 | h18 | h18
                    · exact e46 (h18.trans h24.symm)
                    · exact e42 (h16.trans h18.symm)
                    · rcases fin3 (col 9) with h9 | h9 | h9
                      · rcases fin3 (col 4) with h4 | h4 | h4
                        · exact e12 (h4.trans h9.symm)
                        · exact e15 (h4.trans h21.symm)
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e9 (h3.trans h9.symm)
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e26 (h8.trans h20.symm)
                              · exact e27 (h8.trans h21.symm)
                              · rcases fin3 (col 13) with h13 | h13 | h13
                                · exact e30 (h10.trans h13.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e50 (h20.trans h22.symm)
                                  · exact e38 (h13.trans h22.symm)
                                  · exact e48 (h19.trans h22.symm)
                                · exact e25 (h8.trans h13.symm)
                            · exact e11 (h3.trans h20.symm)
                            · exact e14 (h4.trans h20.symm)
                          · exact e10 (h3.trans h19.symm)
                      · exact e6 (h2.trans h9.symm)
                      · exact e29 (h9.trans h18.symm)
                  · exact e2 (h0.trans h16.symm)
                · exact e7 (h2.trans h19.symm)
              · exact e18 (h5.trans h24.symm)
              · exact e3 (h0.trans h24.symm)
          · exact e49 (h19.trans h25.symm)
        · exact e17 (h5.trans h19.symm)
      · exact e31 (h10.trans h21.symm)
      · rcases fin3 (col 0) with h0 | h0 | h0
        · rcases fin3 (col 1) with h1 | h1 | h1
          · exact e0 (h0.trans h1.symm)
          · rcases fin3 (col 13) with h13 | h13 | h13
            · rcases fin3 (col 8) with h8 | h8 | h8
              · exact e25 (h8.trans h13.symm)
              · exact e27 (h8.trans h21.symm)
              · rcases fin3 (col 22) with h22 | h22 | h22
                · exact e38 (h13.trans h22.symm)
                · rcases fin3 (col 20) with h20 | h20 | h20
                  · rcases fin3 (col 4) with h4 | h4 | h4
                    · exact e14 (h4.trans h20.symm)
                    · exact e15 (h4.trans h21.symm)
                    · rcases fin3 (col 3) with h3 | h3 | h3
                      · exact e11 (h3.trans h20.symm)
                      · rcases fin3 (col 9) with h9 | h9 | h9
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e6 (h2.trans h9.symm)
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · exact e3 (h0.trans h24.symm)
                            · exact e8 (h2.trans h24.symm)
                            · rcases fin3 (col 18) with h18 | h18 | h18
                              · exact e29 (h9.trans h18.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e2 (h0.trans h16.symm)
                                · exact e42 (h16.trans h18.symm)
                                · rcases fin3 (col 7) with h7 | h7 | h7
                                  · exact e22 (h7.trans h9.symm)
                                  · exact e24 (h7.trans h21.symm)
                                  · exact e23 (h7.trans h16.symm)
                              · exact e46 (h18.trans h24.symm)
                          · exact e7 (h2.trans h19.symm)
                        · exact e9 (h3.trans h9.symm)
                        · exact e12 (h4.trans h9.symm)
                      · exact e10 (h3.trans h19.symm)
                  · exact e50 (h20.trans h22.symm)
                  · exact e26 (h8.trans h20.symm)
                · exact e48 (h19.trans h22.symm)
            · exact e4 (h1.trans h13.symm)
            · exact e30 (h10.trans h13.symm)
          · exact e5 (h1.trans h19.symm)
        · rcases fin3 (col 1) with h1 | h1 | h1
          · rcases fin3 (col 13) with h13 | h13 | h13
            · exact e4 (h1.trans h13.symm)
            · rcases fin3 (col 22) with h22 | h22 | h22
              · rcases fin3 (col 16) with h16 | h16 | h16
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e23 (h7.trans h16.symm)
                  · exact e24 (h7.trans h21.symm)
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · exact e12 (h4.trans h9.symm)
                      · exact e15 (h4.trans h21.symm)
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · exact e50 (h20.trans h22.symm)
                        · rcases fin3 (col 3) with h3 | h3 | h3
                          · exact e9 (h3.trans h9.symm)
                          · exact e11 (h3.trans h20.symm)
                          · exact e10 (h3.trans h19.symm)
                        · exact e14 (h4.trans h20.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e42 (h16.trans h18.symm)
                      · exact e29 (h9.trans h18.symm)
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · exact e8 (h2.trans h24.symm)
                          · exact e6 (h2.trans h9.symm)
                          · exact e7 (h2.trans h19.symm)
                        · exact e3 (h0.trans h24.symm)
                        · exact e46 (h18.trans h24.symm)
                    · exact e22 (h7.trans h9.symm)
                · exact e2 (h0.trans h16.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · rcases fin3 (col 9) with h9 | h9 | h9
                    · exact e22 (h7.trans h9.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · rcases fin3 (col 24) with h24 | h24 | h24
                        · exact e46 (h18.trans h24.symm)
                        · exact e3 (h0.trans h24.symm)
                        · rcases fin3 (col 2) with h2 | h2 | h2
                          · rcases fin3 (col 3) with h3 | h3 | h3
                            · rcases fin3 (col 17) with h17 | h17 | h17
                              · exact e44 (h17.trans h18.symm)
                              · rcases fin3 (col 4) with h4 | h4 | h4
                                · rcases fin3 (col 8) with h8 | h8 | h8
                                  · rcases fin3 (col 25) with h25 | h25 | h25
                                    · exact e28 (h8.trans h25.symm)
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e34 (h11.trans h14.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e19 (h6.trans h11.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e33 (h11.trans h12.symm)
                                            · exact e36 (h12.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                              · exact e20 (h6.trans h15.symm)
                                              · exact e37 (h12.trans h15.symm)
                                          · exact e21 (h6.trans h16.symm)
                                        · exact e39 (h14.trans h16.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e36 (h12.trans h14.symm)
                                            · exact e33 (h11.trans h12.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e20 (h6.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                              · exact e37 (h12.trans h15.symm)
                                          · exact e19 (h6.trans h11.symm)
                                          · exact e21 (h6.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                        · exact e39 (h14.trans h16.symm)
                                      · exact e35 (h11.trans h19.symm)
                                    · exact e32 (h10.trans h25.symm)
                                  · exact e25 (h8.trans h13.symm)
                                  · rcases fin3 (col 20) with h20 | h20 | h20
                                    · exact e11 (h3.trans h20.symm)
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e34 (h11.trans h14.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e19 (h6.trans h11.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e33 (h11.trans h12.symm)
                                            · exact e36 (h12.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                              · exact e20 (h6.trans h15.symm)
                                              · exact e37 (h12.trans h15.symm)
                                          · exact e21 (h6.trans h16.symm)
                                        · exact e39 (h14.trans h16.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e36 (h12.trans h14.symm)
                                            · exact e33 (h11.trans h12.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e20 (h6.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                              · exact e37 (h12.trans h15.symm)
                                          · exact e19 (h6.trans h11.symm)
                                          · exact e21 (h6.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                        · exact e39 (h14.trans h16.symm)
                                      · exact e35 (h11.trans h19.symm)
                                    · exact e26 (h8.trans h20.symm)
                                · exact e12 (h4.trans h9.symm)
                                · rcases fin3 (col 20) with h20 | h20 | h20
                                  · exact e11 (h3.trans h20.symm)
                                  · rcases fin3 (col 8) with h8 | h8 | h8
                                    · rcases fin3 (col 25) with h25 | h25 | h25
                                      · exact e28 (h8.trans h25.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · exact e34 (h11.trans h14.symm)
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · exact e19 (h6.trans h11.symm)
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e33 (h11.trans h12.symm)
                                              · exact e36 (h12.trans h14.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                · exact e20 (h6.trans h15.symm)
                                                · exact e37 (h12.trans h15.symm)
                                            · exact e21 (h6.trans h16.symm)
                                          · exact e39 (h14.trans h16.symm)
                                        · rcases fin3 (col 14) with h14 | h14 | h14
                                          · rcases fin3 (col 6) with h6 | h6 | h6
                                            · rcases fin3 (col 12) with h12 | h12 | h12
                                              · exact e36 (h12.trans h14.symm)
                                              · exact e33 (h11.trans h12.symm)
                                              · rcases fin3 (col 15) with h15 | h15 | h15
                                                · exact e20 (h6.trans h15.symm)
                                                · rcases fin3 (col 23) with h23 | h23 | h23
                                                  · exact e40 (h14.trans h23.symm)
                                                  · exact e41 (h15.trans h23.symm)
                                                  · exact e43 (h16.trans h23.symm)
                                                · exact e37 (h12.trans h15.symm)
                                            · exact e19 (h6.trans h11.symm)
                                            · exact e21 (h6.trans h16.symm)
                                          · exact e34 (h11.trans h14.symm)
                                          · exact e39 (h14.trans h16.symm)
                                        · exact e35 (h11.trans h19.symm)
                                      · exact e32 (h10.trans h25.symm)
                                    · exact e25 (h8.trans h13.symm)
                                    · rcases fin3 (col 11) with h11 | h11 | h11
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · exact e34 (h11.trans h14.symm)
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · exact e19 (h6.trans h11.symm)
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e33 (h11.trans h12.symm)
                                            · exact e36 (h12.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                              · exact e20 (h6.trans h15.symm)
                                              · exact e37 (h12.trans h15.symm)
                                          · exact e21 (h6.trans h16.symm)
                                        · exact e39 (h14.trans h16.symm)
                                      · rcases fin3 (col 14) with h14 | h14 | h14
                                        · rcases fin3 (col 6) with h6 | h6 | h6
                                          · rcases fin3 (col 12) with h12 | h12 | h12
                                            · exact e36 (h12.trans h14.symm)
                                            · exact e33 (h11.trans h12.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e20 (h6.trans h15.symm)
                                              · rcases fin3 (col 23) with h23 | h23 | h23
                                                · exact e40 (h14.trans h23.symm)
                                                · exact e41 (h15.trans h23.symm)
                                                · exact e43 (h16.trans h23.symm)
                                              · exact e37 (h12.trans h15.symm)
                                          · exact e19 (h6.trans h11.symm)
                                          · exact e21 (h6.trans h16.symm)
                                        · exact e34 (h11.trans h14.symm)
                                        · exact e39 (h14.trans h16.symm)
                                      · exact e35 (h11.trans h19.symm)
                                  · exact e14 (h4.trans h20.symm)
                              · exact e45 (h17.trans h19.symm)
                            · exact e9 (h3.trans h9.symm)
                            · exact e10 (h3.trans h19.symm)
                          · exact e6 (h2.trans h9.symm)
                          · exact e7 (h2.trans h19.symm)
                      · exact e29 (h9.trans h18.symm)
                      · exact e42 (h16.trans h18.symm)
                    · rcases fin3 (col 4) with h4 | h4 | h4
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e13 (h4.trans h17.symm)
                        · rcases fin3 (col 18) with h18 | h18 | h18
                          · rcases fin3 (col 24) with h24 | h24 | h24
                            · exact e46 (h18.trans h24.symm)
                            · exact e3 (h0.trans h24.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 25) with h25 | h25 | h25
                                · exact e28 (h8.trans h25.symm)
                                · rcases fin3 (col 11) with h11 | h11 | h11
                                  · rcases fin3 (col 14) with h14 | h14 | h14
                                    · exact e34 (h11.trans h14.symm)
                                    · rcases fin3 (col 6) with h6 | h6 | h6
                                      · exact e19 (h6.trans h11.symm)
                                      · rcases fin3 (col 12) with h12 | h12 | h12
                                        · exact e33 (h11.trans h12.symm)
                                        · exact e36 (h12.trans h14.symm)
                                        · rcases fin3 (col 15) with h15 | h15 | h15
                                          · rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact e41 (h15.trans h23.symm)
                                            · exact e40 (h14.trans h23.symm)
                                            · exact e43 (h16.trans h23.symm)
                                          · exact e20 (h6.trans h15.symm)
                                          · exact e37 (h12.trans h15.symm)
                                      · exact e21 (h6.trans h16.symm)
                                    · exact e39 (h14.trans h16.symm)
                                  · rcases fin3 (col 14) with h14 | h14 | h14
                                    · rcases fin3 (col 6) with h6 | h6 | h6
                                      · rcases fin3 (col 12) with h12 | h12 | h12
                                        · exact e36 (h12.trans h14.symm)
                                        · exact e33 (h11.trans h12.symm)
                                        · rcases fin3 (col 15) with h15 | h15 | h15
                                          · exact e20 (h6.trans h15.symm)
                                          · rcases fin3 (col 23) with h23 | h23 | h23
                                            · exact e40 (h14.trans h23.symm)
                                            · exact e41 (h15.trans h23.symm)
                                            · exact e43 (h16.trans h23.symm)
                                          · exact e37 (h12.trans h15.symm)
                                      · exact e19 (h6.trans h11.symm)
                                      · exact e21 (h6.trans h16.symm)
                                    · exact e34 (h11.trans h14.symm)
                                    · exact e39 (h14.trans h16.symm)
                                  · exact e35 (h11.trans h19.symm)
                                · exact e32 (h10.trans h25.symm)
                              · exact e25 (h8.trans h13.symm)
                              · rcases fin3 (col 20) with h20 | h20 | h20
                                · exact e14 (h4.trans h20.symm)
                                · rcases fin3 (col 3) with h3 | h3 | h3
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · exact e34 (h11.trans h14.symm)
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · exact e19 (h6.trans h11.symm)
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · exact e33 (h11.trans h12.symm)
                                          · exact e36 (h12.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e41 (h15.trans h23.symm)
                                              · exact e40 (h14.trans h23.symm)
                                              · exact e43 (h16.trans h23.symm)
                                            · exact e20 (h6.trans h15.symm)
                                            · exact e37 (h12.trans h15.symm)
                                        · exact e21 (h6.trans h16.symm)
                                      · exact e39 (h14.trans h16.symm)
                                    · rcases fin3 (col 14) with h14 | h14 | h14
                                      · rcases fin3 (col 6) with h6 | h6 | h6
                                        · rcases fin3 (col 12) with h12 | h12 | h12
                                          · exact e36 (h12.trans h14.symm)
                                          · exact e33 (h11.trans h12.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e20 (h6.trans h15.symm)
                                            · rcases fin3 (col 23) with h23 | h23 | h23
                                              · exact e40 (h14.trans h23.symm)
                                              · exact e41 (h15.trans h23.symm)
                                              · exact e43 (h16.trans h23.symm)
                                            · exact e37 (h12.trans h15.symm)
                                        · exact e19 (h6.trans h11.symm)
                                        · exact e21 (h6.trans h16.symm)
                                      · exact e34 (h11.trans h14.symm)
                                      · exact e39 (h14.trans h16.symm)
                                    · exact e35 (h11.trans h19.symm)
                                  · exact e11 (h3.trans h20.symm)
                                  · exact e9 (h3.trans h9.symm)
                                · exact e26 (h8.trans h20.symm)
                          · exact e44 (h17.trans h18.symm)
                          · exact e29 (h9.trans h18.symm)
                        · exact e45 (h17.trans h19.symm)
                      · exact e15 (h4.trans h21.symm)
                      · exact e12 (h4.trans h9.symm)
                  · exact e24 (h7.trans h21.symm)
                  · exact e23 (h7.trans h16.symm)
              · exact e38 (h13.trans h22.symm)
              · exact e48 (h19.trans h22.symm)
            · exact e30 (h10.trans h13.symm)
          · exact e0 (h0.trans h1.symm)
          · exact e5 (h1.trans h19.symm)
        · exact e1 (h0.trans h10.symm)
    · exact e47 (h19.trans h21.symm)
