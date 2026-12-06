import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27238

theorem fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

end PEqualNP.Outside.L_lib_27238

theorem PEqualNP.Outside.L_lib_27238 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 6), (0, 7), (0, 10), (1, 4), (1, 7), (1, 12), (2, 4), (2, 6), (2, 18), (2, 20), (3, 8), (3, 13), (3, 22), (4, 5), (5, 12), (5, 20), (6, 12), (7, 14), (7, 21), (8, 9), (8, 11), (8, 16), (8, 17), (8, 22), (9, 15), (9, 16), (10, 12), (10, 14), (11, 15), (11, 22), (12, 18), (12, 19), (12, 21), (13, 14), (13, 15), (14, 16), (14, 19), (16, 22), (17, 18), (17, 20), (17, 21), (19, 20)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  rintro ⟨col, hc⟩
  subst hE
  have fin3 := PEqualNP.Outside.L_lib_27238.fin3
  have e0 : col 0 ≠ col 4 := hc (0, 4) (by simp)
  have e1 : col 0 ≠ col 6 := hc (0, 6) (by simp)
  have e2 : col 0 ≠ col 7 := hc (0, 7) (by simp)
  have e3 : col 0 ≠ col 10 := hc (0, 10) (by simp)
  have e4 : col 1 ≠ col 4 := hc (1, 4) (by simp)
  have e5 : col 1 ≠ col 7 := hc (1, 7) (by simp)
  have e6 : col 1 ≠ col 12 := hc (1, 12) (by simp)
  have e7 : col 2 ≠ col 4 := hc (2, 4) (by simp)
  have e8 : col 2 ≠ col 6 := hc (2, 6) (by simp)
  have e9 : col 2 ≠ col 18 := hc (2, 18) (by simp)
  have e10 : col 2 ≠ col 20 := hc (2, 20) (by simp)
  have e11 : col 3 ≠ col 8 := hc (3, 8) (by simp)
  have e12 : col 3 ≠ col 13 := hc (3, 13) (by simp)
  have e13 : col 3 ≠ col 22 := hc (3, 22) (by simp)
  have e14 : col 4 ≠ col 5 := hc (4, 5) (by simp)
  have e15 : col 5 ≠ col 12 := hc (5, 12) (by simp)
  have e16 : col 5 ≠ col 20 := hc (5, 20) (by simp)
  have e17 : col 6 ≠ col 12 := hc (6, 12) (by simp)
  have e18 : col 7 ≠ col 14 := hc (7, 14) (by simp)
  have e19 : col 7 ≠ col 21 := hc (7, 21) (by simp)
  have e20 : col 8 ≠ col 9 := hc (8, 9) (by simp)
  have e21 : col 8 ≠ col 11 := hc (8, 11) (by simp)
  have e22 : col 8 ≠ col 16 := hc (8, 16) (by simp)
  have e23 : col 8 ≠ col 17 := hc (8, 17) (by simp)
  have e24 : col 8 ≠ col 22 := hc (8, 22) (by simp)
  have e25 : col 9 ≠ col 15 := hc (9, 15) (by simp)
  have e26 : col 9 ≠ col 16 := hc (9, 16) (by simp)
  have e27 : col 10 ≠ col 12 := hc (10, 12) (by simp)
  have e28 : col 10 ≠ col 14 := hc (10, 14) (by simp)
  have e29 : col 11 ≠ col 15 := hc (11, 15) (by simp)
  have e30 : col 11 ≠ col 22 := hc (11, 22) (by simp)
  have e31 : col 12 ≠ col 18 := hc (12, 18) (by simp)
  have e32 : col 12 ≠ col 19 := hc (12, 19) (by simp)
  have e33 : col 12 ≠ col 21 := hc (12, 21) (by simp)
  have e34 : col 13 ≠ col 14 := hc (13, 14) (by simp)
  have e35 : col 13 ≠ col 15 := hc (13, 15) (by simp)
  have e36 : col 14 ≠ col 16 := hc (14, 16) (by simp)
  have e37 : col 14 ≠ col 19 := hc (14, 19) (by simp)
  have e38 : col 16 ≠ col 22 := hc (16, 22) (by simp)
  have e39 : col 17 ≠ col 18 := hc (17, 18) (by simp)
  have e40 : col 17 ≠ col 20 := hc (17, 20) (by simp)
  have e41 : col 17 ≠ col 21 := hc (17, 21) (by simp)
  have e42 : col 19 ≠ col 20 := hc (19, 20) (by simp)
  rcases fin3 (col 12) with h12 | h12 | h12
  · rcases fin3 (col 1) with h1 | h1 | h1
    · exact e6 (h1.trans h12.symm)
    · rcases fin3 (col 4) with h4 | h4 | h4
      · rcases fin3 (col 0) with h0 | h0 | h0
        · exact e0 (h0.trans h4.symm)
        · rcases fin3 (col 6) with h6 | h6 | h6
          · exact e17 (h6.trans h12.symm)
          · exact e1 (h0.trans h6.symm)
          · rcases fin3 (col 2) with h2 | h2 | h2
            · exact e7 (h2.trans h4.symm)
            · rcases fin3 (col 10) with h10 | h10 | h10
              · exact e27 (h10.trans h12.symm)
              · exact e3 (h0.trans h10.symm)
              · rcases fin3 (col 18) with h18 | h18 | h18
                · exact e31 (h12.trans h18.symm)
                · exact e9 (h2.trans h18.symm)
                · rcases fin3 (col 14) with h14 | h14 | h14
                  · rcases fin3 (col 7) with h7 | h7 | h7
                    · exact e18 (h7.trans h14.symm)
                    · exact e2 (h0.trans h7.symm)
                    · rcases fin3 (col 21) with h21 | h21 | h21
                      · exact e33 (h12.trans h21.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · rcases fin3 (col 20) with h20 | h20 | h20
                          · exact e40 (h17.trans h20.symm)
                          · exact e10 (h2.trans h20.symm)
                          · rcases fin3 (col 5) with h5 | h5 | h5
                            · exact e14 (h4.trans h5.symm)
                            · rcases fin3 (col 19) with h19 | h19 | h19
                              · exact e32 (h12.trans h19.symm)
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · exact e23 (h8.trans h17.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e36 (h14.trans h16.symm)
                                  · exact e22 (h8.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e13 (h3.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e30 (h11.trans h22.symm)
                                          · exact e21 (h8.trans h11.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e34 (h13.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                            · exact e12 (h3.trans h13.symm)
                                        · exact e20 (h8.trans h9.symm)
                                        · exact e26 (h9.trans h16.symm)
                                    · exact e24 (h8.trans h22.symm)
                                    · exact e38 (h16.trans h22.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e36 (h14.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e13 (h3.trans h22.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e30 (h11.trans h22.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e34 (h13.trans h14.symm)
                                            · exact e12 (h3.trans h13.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                          · exact e21 (h8.trans h11.symm)
                                        · exact e26 (h9.trans h16.symm)
                                        · exact e20 (h8.trans h9.symm)
                                      · exact e11 (h3.trans h8.symm)
                                    · exact e38 (h16.trans h22.symm)
                                    · exact e24 (h8.trans h22.symm)
                                  · exact e22 (h8.trans h16.symm)
                              · exact e42 (h19.trans h20.symm)
                            · exact e16 (h5.trans h20.symm)
                        · exact e41 (h17.trans h21.symm)
                        · exact e39 (h17.trans h18.symm)
                      · exact e19 (h7.trans h21.symm)
                  · rcases fin3 (col 19) with h19 | h19 | h19
                    · exact e32 (h12.trans h19.symm)
                    · exact e37 (h14.trans h19.symm)
                    · rcases fin3 (col 20) with h20 | h20 | h20
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e40 (h17.trans h20.symm)
                        · rcases fin3 (col 21) with h21 | h21 | h21
                          · exact e33 (h12.trans h21.symm)
                          · exact e41 (h17.trans h21.symm)
                          · rcases fin3 (col 7) with h7 | h7 | h7
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e22 (h8.trans h16.symm)
                                · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e24 (h8.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h8.symm)
                                    · exact e13 (h3.trans h22.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e20 (h8.trans h9.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e21 (h8.trans h11.symm)
                                        · exact e30 (h11.trans h22.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                          · exact e34 (h13.trans h14.symm)
                                          · exact e12 (h3.trans h13.symm)
                                      · exact e26 (h9.trans h16.symm)
                                  · exact e38 (h16.trans h22.symm)
                              · exact e23 (h8.trans h17.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h16.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e26 (h9.trans h16.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e12 (h3.trans h13.symm)
                                          · exact e34 (h13.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                        · exact e30 (h11.trans h22.symm)
                                        · exact e21 (h8.trans h11.symm)
                                      · exact e20 (h8.trans h9.symm)
                                    · exact e13 (h3.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                  · exact e24 (h8.trans h22.symm)
                                · exact e36 (h14.trans h16.symm)
                                · exact e22 (h8.trans h16.symm)
                            · exact e2 (h0.trans h7.symm)
                            · exact e19 (h7.trans h21.symm)
                        · exact e39 (h17.trans h18.symm)
                      · exact e10 (h2.trans h20.symm)
                      · exact e42 (h19.trans h20.symm)
                  · exact e28 (h10.trans h14.symm)
            · exact e8 (h2.trans h6.symm)
        · rcases fin3 (col 7) with h7 | h7 | h7
          · rcases fin3 (col 6) with h6 | h6 | h6
            · exact e17 (h6.trans h12.symm)
            · rcases fin3 (col 2) with h2 | h2 | h2
              · exact e7 (h2.trans h4.symm)
              · exact e8 (h2.trans h6.symm)
              · rcases fin3 (col 10) with h10 | h10 | h10
                · exact e27 (h10.trans h12.symm)
                · rcases fin3 (col 14) with h14 | h14 | h14
                  · exact e18 (h7.trans h14.symm)
                  · exact e28 (h10.trans h14.symm)
                  · rcases fin3 (col 18) with h18 | h18 | h18
                    · exact e31 (h12.trans h18.symm)
                    · rcases fin3 (col 19) with h19 | h19 | h19
                      · exact e32 (h12.trans h19.symm)
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e40 (h17.trans h20.symm)
                          · exact e39 (h17.trans h18.symm)
                          · rcases fin3 (col 21) with h21 | h21 | h21
                            · exact e19 (h7.trans h21.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e22 (h8.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e24 (h8.trans h22.symm)
                                  · exact e38 (h16.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e20 (h8.trans h9.symm)
                                      · exact e26 (h9.trans h16.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e21 (h8.trans h11.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                          · exact e12 (h3.trans h13.symm)
                                          · exact e34 (h13.trans h14.symm)
                                        · exact e30 (h11.trans h22.symm)
                                    · exact e13 (h3.trans h22.symm)
                                · exact e36 (h14.trans h16.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h16.trans h22.symm)
                                  · exact e24 (h8.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e26 (h9.trans h16.symm)
                                      · exact e20 (h8.trans h9.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e12 (h3.trans h13.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                          · exact e34 (h13.trans h14.symm)
                                        · exact e21 (h8.trans h11.symm)
                                        · exact e30 (h11.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · exact e13 (h3.trans h22.symm)
                                · exact e22 (h8.trans h16.symm)
                                · exact e36 (h14.trans h16.symm)
                              · exact e23 (h8.trans h17.symm)
                            · exact e41 (h17.trans h21.symm)
                        · exact e42 (h19.trans h20.symm)
                        · exact e10 (h2.trans h20.symm)
                      · exact e37 (h14.trans h19.symm)
                    · exact e9 (h2.trans h18.symm)
                · exact e3 (h0.trans h10.symm)
            · exact e1 (h0.trans h6.symm)
          · exact e5 (h1.trans h7.symm)
          · exact e2 (h0.trans h7.symm)
      · exact e4 (h1.trans h4.symm)
      · rcases fin3 (col 5) with h5 | h5 | h5
        · exact e15 (h5.trans h12.symm)
        · rcases fin3 (col 0) with h0 | h0 | h0
          · rcases fin3 (col 7) with h7 | h7 | h7
            · exact e2 (h0.trans h7.symm)
            · exact e5 (h1.trans h7.symm)
            · rcases fin3 (col 21) with h21 | h21 | h21
              · exact e33 (h12.trans h21.symm)
              · rcases fin3 (col 14) with h14 | h14 | h14
                · rcases fin3 (col 2) with h2 | h2 | h2
                  · rcases fin3 (col 20) with h20 | h20 | h20
                    · exact e10 (h2.trans h20.symm)
                    · exact e16 (h5.trans h20.symm)
                    · rcases fin3 (col 17) with h17 | h17 | h17
                      · rcases fin3 (col 19) with h19 | h19 | h19
                        · exact e32 (h12.trans h19.symm)
                        · rcases fin3 (col 8) with h8 | h8 | h8
                          · exact e23 (h8.trans h17.symm)
                          · rcases fin3 (col 16) with h16 | h16 | h16
                            · exact e36 (h14.trans h16.symm)
                            · exact e22 (h8.trans h16.symm)
                            · rcases fin3 (col 22) with h22 | h22 | h22
                              · rcases fin3 (col 3) with h3 | h3 | h3
                                · exact e13 (h3.trans h22.symm)
                                · exact e11 (h3.trans h8.symm)
                                · rcases fin3 (col 9) with h9 | h9 | h9
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · exact e30 (h11.trans h22.symm)
                                    · exact e21 (h8.trans h11.symm)
                                    · rcases fin3 (col 13) with h13 | h13 | h13
                                      · exact e34 (h13.trans h14.symm)
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e25 (h9.trans h15.symm)
                                        · exact e35 (h13.trans h15.symm)
                                        · exact e29 (h11.trans h15.symm)
                                      · exact e12 (h3.trans h13.symm)
                                  · exact e20 (h8.trans h9.symm)
                                  · exact e26 (h9.trans h16.symm)
                              · exact e24 (h8.trans h22.symm)
                              · exact e38 (h16.trans h22.symm)
                          · rcases fin3 (col 16) with h16 | h16 | h16
                            · exact e36 (h14.trans h16.symm)
                            · rcases fin3 (col 22) with h22 | h22 | h22
                              · rcases fin3 (col 3) with h3 | h3 | h3
                                · exact e13 (h3.trans h22.symm)
                                · rcases fin3 (col 9) with h9 | h9 | h9
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · exact e30 (h11.trans h22.symm)
                                    · rcases fin3 (col 13) with h13 | h13 | h13
                                      · exact e34 (h13.trans h14.symm)
                                      · exact e12 (h3.trans h13.symm)
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e25 (h9.trans h15.symm)
                                        · exact e29 (h11.trans h15.symm)
                                        · exact e35 (h13.trans h15.symm)
                                    · exact e21 (h8.trans h11.symm)
                                  · exact e26 (h9.trans h16.symm)
                                  · exact e20 (h8.trans h9.symm)
                                · exact e11 (h3.trans h8.symm)
                              · exact e38 (h16.trans h22.symm)
                              · exact e24 (h8.trans h22.symm)
                            · exact e22 (h8.trans h16.symm)
                        · exact e42 (h19.trans h20.symm)
                      · exact e41 (h17.trans h21.symm)
                      · exact e40 (h17.trans h20.symm)
                  · rcases fin3 (col 6) with h6 | h6 | h6
                    · exact e1 (h0.trans h6.symm)
                    · exact e8 (h2.trans h6.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e31 (h12.trans h18.symm)
                      · exact e9 (h2.trans h18.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · rcases fin3 (col 20) with h20 | h20 | h20
                          · exact e40 (h17.trans h20.symm)
                          · exact e10 (h2.trans h20.symm)
                          · rcases fin3 (col 19) with h19 | h19 | h19
                            · exact e32 (h12.trans h19.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e23 (h8.trans h17.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e36 (h14.trans h16.symm)
                                · exact e22 (h8.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e13 (h3.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e30 (h11.trans h22.symm)
                                        · exact e21 (h8.trans h11.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e34 (h13.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                          · exact e12 (h3.trans h13.symm)
                                      · exact e20 (h8.trans h9.symm)
                                      · exact e26 (h9.trans h16.symm)
                                  · exact e24 (h8.trans h22.symm)
                                  · exact e38 (h16.trans h22.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e13 (h3.trans h22.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e30 (h11.trans h22.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e34 (h13.trans h14.symm)
                                          · exact e12 (h3.trans h13.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                        · exact e21 (h8.trans h11.symm)
                                      · exact e26 (h9.trans h16.symm)
                                      · exact e20 (h8.trans h9.symm)
                                    · exact e11 (h3.trans h8.symm)
                                  · exact e38 (h16.trans h22.symm)
                                  · exact e24 (h8.trans h22.symm)
                                · exact e22 (h8.trans h16.symm)
                            · exact e42 (h19.trans h20.symm)
                        · exact e41 (h17.trans h21.symm)
                        · exact e39 (h17.trans h18.symm)
                  · exact e7 (h2.trans h4.symm)
                · rcases fin3 (col 10) with h10 | h10 | h10
                  · exact e3 (h0.trans h10.symm)
                  · exact e28 (h10.trans h14.symm)
                  · rcases fin3 (col 19) with h19 | h19 | h19
                    · exact e32 (h12.trans h19.symm)
                    · exact e37 (h14.trans h19.symm)
                    · rcases fin3 (col 20) with h20 | h20 | h20
                      · rcases fin3 (col 2) with h2 | h2 | h2
                        · exact e10 (h2.trans h20.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e40 (h17.trans h20.symm)
                          · exact e41 (h17.trans h21.symm)
                          · rcases fin3 (col 18) with h18 | h18 | h18
                            · exact e31 (h12.trans h18.symm)
                            · exact e9 (h2.trans h18.symm)
                            · exact e39 (h17.trans h18.symm)
                        · exact e7 (h2.trans h4.symm)
                      · exact e16 (h5.trans h20.symm)
                      · exact e42 (h19.trans h20.symm)
                · exact e18 (h7.trans h14.symm)
              · exact e19 (h7.trans h21.symm)
          · rcases fin3 (col 6) with h6 | h6 | h6
            · exact e17 (h6.trans h12.symm)
            · exact e1 (h0.trans h6.symm)
            · rcases fin3 (col 10) with h10 | h10 | h10
              · exact e27 (h10.trans h12.symm)
              · exact e3 (h0.trans h10.symm)
              · rcases fin3 (col 14) with h14 | h14 | h14
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e18 (h7.trans h14.symm)
                  · exact e2 (h0.trans h7.symm)
                  · rcases fin3 (col 21) with h21 | h21 | h21
                    · exact e33 (h12.trans h21.symm)
                    · rcases fin3 (col 2) with h2 | h2 | h2
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · exact e10 (h2.trans h20.symm)
                        · exact e16 (h5.trans h20.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · rcases fin3 (col 19) with h19 | h19 | h19
                            · exact e32 (h12.trans h19.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e23 (h8.trans h17.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e36 (h14.trans h16.symm)
                                · exact e22 (h8.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e13 (h3.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e30 (h11.trans h22.symm)
                                        · exact e21 (h8.trans h11.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e34 (h13.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                          · exact e12 (h3.trans h13.symm)
                                      · exact e20 (h8.trans h9.symm)
                                      · exact e26 (h9.trans h16.symm)
                                  · exact e24 (h8.trans h22.symm)
                                  · exact e38 (h16.trans h22.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e13 (h3.trans h22.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e30 (h11.trans h22.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e34 (h13.trans h14.symm)
                                          · exact e12 (h3.trans h13.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                        · exact e21 (h8.trans h11.symm)
                                      · exact e26 (h9.trans h16.symm)
                                      · exact e20 (h8.trans h9.symm)
                                    · exact e11 (h3.trans h8.symm)
                                  · exact e38 (h16.trans h22.symm)
                                  · exact e24 (h8.trans h22.symm)
                                · exact e22 (h8.trans h16.symm)
                            · exact e42 (h19.trans h20.symm)
                          · exact e41 (h17.trans h21.symm)
                          · exact e40 (h17.trans h20.symm)
                      · rcases fin3 (col 18) with h18 | h18 | h18
                        · exact e31 (h12.trans h18.symm)
                        · exact e9 (h2.trans h18.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · exact e40 (h17.trans h20.symm)
                            · exact e10 (h2.trans h20.symm)
                            · rcases fin3 (col 19) with h19 | h19 | h19
                              · exact e32 (h12.trans h19.symm)
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · exact e23 (h8.trans h17.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e36 (h14.trans h16.symm)
                                  · exact e22 (h8.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e13 (h3.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e30 (h11.trans h22.symm)
                                          · exact e21 (h8.trans h11.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e34 (h13.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                            · exact e12 (h3.trans h13.symm)
                                        · exact e20 (h8.trans h9.symm)
                                        · exact e26 (h9.trans h16.symm)
                                    · exact e24 (h8.trans h22.symm)
                                    · exact e38 (h16.trans h22.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e36 (h14.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e13 (h3.trans h22.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e30 (h11.trans h22.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e34 (h13.trans h14.symm)
                                            · exact e12 (h3.trans h13.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                          · exact e21 (h8.trans h11.symm)
                                        · exact e26 (h9.trans h16.symm)
                                        · exact e20 (h8.trans h9.symm)
                                      · exact e11 (h3.trans h8.symm)
                                    · exact e38 (h16.trans h22.symm)
                                    · exact e24 (h8.trans h22.symm)
                                  · exact e22 (h8.trans h16.symm)
                              · exact e42 (h19.trans h20.symm)
                          · exact e41 (h17.trans h21.symm)
                          · exact e39 (h17.trans h18.symm)
                      · exact e7 (h2.trans h4.symm)
                    · exact e19 (h7.trans h21.symm)
                · rcases fin3 (col 19) with h19 | h19 | h19
                  · exact e32 (h12.trans h19.symm)
                  · exact e37 (h14.trans h19.symm)
                  · rcases fin3 (col 20) with h20 | h20 | h20
                    · rcases fin3 (col 2) with h2 | h2 | h2
                      · exact e10 (h2.trans h20.symm)
                      · rcases fin3 (col 18) with h18 | h18 | h18
                        · exact e31 (h12.trans h18.symm)
                        · exact e9 (h2.trans h18.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e40 (h17.trans h20.symm)
                          · rcases fin3 (col 21) with h21 | h21 | h21
                            · exact e33 (h12.trans h21.symm)
                            · exact e41 (h17.trans h21.symm)
                            · rcases fin3 (col 7) with h7 | h7 | h7
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e22 (h8.trans h16.symm)
                                  · exact e36 (h14.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e24 (h8.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e11 (h3.trans h8.symm)
                                      · exact e13 (h3.trans h22.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e20 (h8.trans h9.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e21 (h8.trans h11.symm)
                                          · exact e30 (h11.trans h22.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                            · exact e34 (h13.trans h14.symm)
                                            · exact e12 (h3.trans h13.symm)
                                        · exact e26 (h9.trans h16.symm)
                                    · exact e38 (h16.trans h22.symm)
                                · exact e23 (h8.trans h17.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e38 (h16.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e26 (h9.trans h16.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e12 (h3.trans h13.symm)
                                            · exact e34 (h13.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                          · exact e30 (h11.trans h22.symm)
                                          · exact e21 (h8.trans h11.symm)
                                        · exact e20 (h8.trans h9.symm)
                                      · exact e13 (h3.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                    · exact e24 (h8.trans h22.symm)
                                  · exact e36 (h14.trans h16.symm)
                                  · exact e22 (h8.trans h16.symm)
                              · exact e2 (h0.trans h7.symm)
                              · exact e19 (h7.trans h21.symm)
                          · exact e39 (h17.trans h18.symm)
                      · exact e7 (h2.trans h4.symm)
                    · exact e16 (h5.trans h20.symm)
                    · exact e42 (h19.trans h20.symm)
                · exact e28 (h10.trans h14.symm)
          · exact e0 (h0.trans h4.symm)
        · exact e14 (h4.trans h5.symm)
    · rcases fin3 (col 4) with h4 | h4 | h4
      · rcases fin3 (col 0) with h0 | h0 | h0
        · exact e0 (h0.trans h4.symm)
        · rcases fin3 (col 7) with h7 | h7 | h7
          · rcases fin3 (col 6) with h6 | h6 | h6
            · exact e17 (h6.trans h12.symm)
            · exact e1 (h0.trans h6.symm)
            · rcases fin3 (col 2) with h2 | h2 | h2
              · exact e7 (h2.trans h4.symm)
              · rcases fin3 (col 10) with h10 | h10 | h10
                · exact e27 (h10.trans h12.symm)
                · exact e3 (h0.trans h10.symm)
                · rcases fin3 (col 14) with h14 | h14 | h14
                  · exact e18 (h7.trans h14.symm)
                  · rcases fin3 (col 18) with h18 | h18 | h18
                    · exact e31 (h12.trans h18.symm)
                    · exact e9 (h2.trans h18.symm)
                    · rcases fin3 (col 19) with h19 | h19 | h19
                      · exact e32 (h12.trans h19.symm)
                      · exact e37 (h14.trans h19.symm)
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e40 (h17.trans h20.symm)
                          · rcases fin3 (col 21) with h21 | h21 | h21
                            · exact e19 (h7.trans h21.symm)
                            · exact e41 (h17.trans h21.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e22 (h8.trans h16.symm)
                                · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e24 (h8.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h8.symm)
                                    · exact e13 (h3.trans h22.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e20 (h8.trans h9.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e21 (h8.trans h11.symm)
                                        · exact e30 (h11.trans h22.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                          · exact e34 (h13.trans h14.symm)
                                          · exact e12 (h3.trans h13.symm)
                                      · exact e26 (h9.trans h16.symm)
                                  · exact e38 (h16.trans h22.symm)
                              · exact e23 (h8.trans h17.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h16.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e26 (h9.trans h16.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e12 (h3.trans h13.symm)
                                          · exact e34 (h13.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                        · exact e30 (h11.trans h22.symm)
                                        · exact e21 (h8.trans h11.symm)
                                      · exact e20 (h8.trans h9.symm)
                                    · exact e13 (h3.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                  · exact e24 (h8.trans h22.symm)
                                · exact e36 (h14.trans h16.symm)
                                · exact e22 (h8.trans h16.symm)
                          · exact e39 (h17.trans h18.symm)
                        · exact e10 (h2.trans h20.symm)
                        · exact e42 (h19.trans h20.symm)
                  · exact e28 (h10.trans h14.symm)
              · exact e8 (h2.trans h6.symm)
          · exact e2 (h0.trans h7.symm)
          · exact e5 (h1.trans h7.symm)
        · rcases fin3 (col 6) with h6 | h6 | h6
          · exact e17 (h6.trans h12.symm)
          · rcases fin3 (col 2) with h2 | h2 | h2
            · exact e7 (h2.trans h4.symm)
            · exact e8 (h2.trans h6.symm)
            · rcases fin3 (col 10) with h10 | h10 | h10
              · exact e27 (h10.trans h12.symm)
              · rcases fin3 (col 18) with h18 | h18 | h18
                · exact e31 (h12.trans h18.symm)
                · rcases fin3 (col 14) with h14 | h14 | h14
                  · rcases fin3 (col 7) with h7 | h7 | h7
                    · exact e18 (h7.trans h14.symm)
                    · rcases fin3 (col 21) with h21 | h21 | h21
                      · exact e33 (h12.trans h21.symm)
                      · exact e19 (h7.trans h21.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · rcases fin3 (col 20) with h20 | h20 | h20
                          · exact e40 (h17.trans h20.symm)
                          · rcases fin3 (col 5) with h5 | h5 | h5
                            · exact e14 (h4.trans h5.symm)
                            · exact e16 (h5.trans h20.symm)
                            · rcases fin3 (col 19) with h19 | h19 | h19
                              · exact e32 (h12.trans h19.symm)
                              · exact e42 (h19.trans h20.symm)
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · exact e23 (h8.trans h17.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e36 (h14.trans h16.symm)
                                  · exact e22 (h8.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e13 (h3.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e30 (h11.trans h22.symm)
                                          · exact e21 (h8.trans h11.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e34 (h13.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                            · exact e12 (h3.trans h13.symm)
                                        · exact e20 (h8.trans h9.symm)
                                        · exact e26 (h9.trans h16.symm)
                                    · exact e24 (h8.trans h22.symm)
                                    · exact e38 (h16.trans h22.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e36 (h14.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e13 (h3.trans h22.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e30 (h11.trans h22.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e34 (h13.trans h14.symm)
                                            · exact e12 (h3.trans h13.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                          · exact e21 (h8.trans h11.symm)
                                        · exact e26 (h9.trans h16.symm)
                                        · exact e20 (h8.trans h9.symm)
                                      · exact e11 (h3.trans h8.symm)
                                    · exact e38 (h16.trans h22.symm)
                                    · exact e24 (h8.trans h22.symm)
                                  · exact e22 (h8.trans h16.symm)
                          · exact e10 (h2.trans h20.symm)
                        · exact e39 (h17.trans h18.symm)
                        · exact e41 (h17.trans h21.symm)
                    · exact e2 (h0.trans h7.symm)
                  · exact e28 (h10.trans h14.symm)
                  · rcases fin3 (col 19) with h19 | h19 | h19
                    · exact e32 (h12.trans h19.symm)
                    · rcases fin3 (col 20) with h20 | h20 | h20
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e40 (h17.trans h20.symm)
                        · exact e39 (h17.trans h18.symm)
                        · rcases fin3 (col 21) with h21 | h21 | h21
                          · exact e33 (h12.trans h21.symm)
                          · rcases fin3 (col 7) with h7 | h7 | h7
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e22 (h8.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e24 (h8.trans h22.symm)
                                  · exact e38 (h16.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e20 (h8.trans h9.symm)
                                      · exact e26 (h9.trans h16.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e21 (h8.trans h11.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                          · exact e12 (h3.trans h13.symm)
                                          · exact e34 (h13.trans h14.symm)
                                        · exact e30 (h11.trans h22.symm)
                                    · exact e13 (h3.trans h22.symm)
                                · exact e36 (h14.trans h16.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h16.trans h22.symm)
                                  · exact e24 (h8.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e26 (h9.trans h16.symm)
                                      · exact e20 (h8.trans h9.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e12 (h3.trans h13.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                          · exact e34 (h13.trans h14.symm)
                                        · exact e21 (h8.trans h11.symm)
                                        · exact e30 (h11.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · exact e13 (h3.trans h22.symm)
                                · exact e22 (h8.trans h16.symm)
                                · exact e36 (h14.trans h16.symm)
                              · exact e23 (h8.trans h17.symm)
                            · exact e19 (h7.trans h21.symm)
                            · exact e2 (h0.trans h7.symm)
                          · exact e41 (h17.trans h21.symm)
                      · exact e42 (h19.trans h20.symm)
                      · exact e10 (h2.trans h20.symm)
                    · exact e37 (h14.trans h19.symm)
                · exact e9 (h2.trans h18.symm)
              · exact e3 (h0.trans h10.symm)
          · exact e1 (h0.trans h6.symm)
      · rcases fin3 (col 5) with h5 | h5 | h5
        · exact e15 (h5.trans h12.symm)
        · exact e14 (h4.trans h5.symm)
        · rcases fin3 (col 0) with h0 | h0 | h0
          · rcases fin3 (col 7) with h7 | h7 | h7
            · exact e2 (h0.trans h7.symm)
            · rcases fin3 (col 21) with h21 | h21 | h21
              · exact e33 (h12.trans h21.symm)
              · exact e19 (h7.trans h21.symm)
              · rcases fin3 (col 14) with h14 | h14 | h14
                · rcases fin3 (col 2) with h2 | h2 | h2
                  · rcases fin3 (col 20) with h20 | h20 | h20
                    · exact e10 (h2.trans h20.symm)
                    · rcases fin3 (col 17) with h17 | h17 | h17
                      · rcases fin3 (col 19) with h19 | h19 | h19
                        · exact e32 (h12.trans h19.symm)
                        · exact e42 (h19.trans h20.symm)
                        · rcases fin3 (col 8) with h8 | h8 | h8
                          · exact e23 (h8.trans h17.symm)
                          · rcases fin3 (col 16) with h16 | h16 | h16
                            · exact e36 (h14.trans h16.symm)
                            · exact e22 (h8.trans h16.symm)
                            · rcases fin3 (col 22) with h22 | h22 | h22
                              · rcases fin3 (col 3) with h3 | h3 | h3
                                · exact e13 (h3.trans h22.symm)
                                · exact e11 (h3.trans h8.symm)
                                · rcases fin3 (col 9) with h9 | h9 | h9
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · exact e30 (h11.trans h22.symm)
                                    · exact e21 (h8.trans h11.symm)
                                    · rcases fin3 (col 13) with h13 | h13 | h13
                                      · exact e34 (h13.trans h14.symm)
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e25 (h9.trans h15.symm)
                                        · exact e35 (h13.trans h15.symm)
                                        · exact e29 (h11.trans h15.symm)
                                      · exact e12 (h3.trans h13.symm)
                                  · exact e20 (h8.trans h9.symm)
                                  · exact e26 (h9.trans h16.symm)
                              · exact e24 (h8.trans h22.symm)
                              · exact e38 (h16.trans h22.symm)
                          · rcases fin3 (col 16) with h16 | h16 | h16
                            · exact e36 (h14.trans h16.symm)
                            · rcases fin3 (col 22) with h22 | h22 | h22
                              · rcases fin3 (col 3) with h3 | h3 | h3
                                · exact e13 (h3.trans h22.symm)
                                · rcases fin3 (col 9) with h9 | h9 | h9
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · exact e30 (h11.trans h22.symm)
                                    · rcases fin3 (col 13) with h13 | h13 | h13
                                      · exact e34 (h13.trans h14.symm)
                                      · exact e12 (h3.trans h13.symm)
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e25 (h9.trans h15.symm)
                                        · exact e29 (h11.trans h15.symm)
                                        · exact e35 (h13.trans h15.symm)
                                    · exact e21 (h8.trans h11.symm)
                                  · exact e26 (h9.trans h16.symm)
                                  · exact e20 (h8.trans h9.symm)
                                · exact e11 (h3.trans h8.symm)
                              · exact e38 (h16.trans h22.symm)
                              · exact e24 (h8.trans h22.symm)
                            · exact e22 (h8.trans h16.symm)
                      · exact e40 (h17.trans h20.symm)
                      · exact e41 (h17.trans h21.symm)
                    · exact e16 (h5.trans h20.symm)
                  · exact e7 (h2.trans h4.symm)
                  · rcases fin3 (col 6) with h6 | h6 | h6
                    · exact e1 (h0.trans h6.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e31 (h12.trans h18.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · rcases fin3 (col 20) with h20 | h20 | h20
                          · exact e40 (h17.trans h20.symm)
                          · rcases fin3 (col 19) with h19 | h19 | h19
                            · exact e32 (h12.trans h19.symm)
                            · exact e42 (h19.trans h20.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e23 (h8.trans h17.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e36 (h14.trans h16.symm)
                                · exact e22 (h8.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e13 (h3.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e30 (h11.trans h22.symm)
                                        · exact e21 (h8.trans h11.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e34 (h13.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                          · exact e12 (h3.trans h13.symm)
                                      · exact e20 (h8.trans h9.symm)
                                      · exact e26 (h9.trans h16.symm)
                                  · exact e24 (h8.trans h22.symm)
                                  · exact e38 (h16.trans h22.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e13 (h3.trans h22.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e30 (h11.trans h22.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e34 (h13.trans h14.symm)
                                          · exact e12 (h3.trans h13.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                        · exact e21 (h8.trans h11.symm)
                                      · exact e26 (h9.trans h16.symm)
                                      · exact e20 (h8.trans h9.symm)
                                    · exact e11 (h3.trans h8.symm)
                                  · exact e38 (h16.trans h22.symm)
                                  · exact e24 (h8.trans h22.symm)
                                · exact e22 (h8.trans h16.symm)
                          · exact e10 (h2.trans h20.symm)
                        · exact e39 (h17.trans h18.symm)
                        · exact e41 (h17.trans h21.symm)
                      · exact e9 (h2.trans h18.symm)
                    · exact e8 (h2.trans h6.symm)
                · exact e18 (h7.trans h14.symm)
                · rcases fin3 (col 10) with h10 | h10 | h10
                  · exact e3 (h0.trans h10.symm)
                  · rcases fin3 (col 19) with h19 | h19 | h19
                    · exact e32 (h12.trans h19.symm)
                    · rcases fin3 (col 20) with h20 | h20 | h20
                      · rcases fin3 (col 2) with h2 | h2 | h2
                        · exact e10 (h2.trans h20.symm)
                        · exact e7 (h2.trans h4.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e40 (h17.trans h20.symm)
                          · rcases fin3 (col 18) with h18 | h18 | h18
                            · exact e31 (h12.trans h18.symm)
                            · exact e39 (h17.trans h18.symm)
                            · exact e9 (h2.trans h18.symm)
                          · exact e41 (h17.trans h21.symm)
                      · exact e42 (h19.trans h20.symm)
                      · exact e16 (h5.trans h20.symm)
                    · exact e37 (h14.trans h19.symm)
                  · exact e28 (h10.trans h14.symm)
            · exact e5 (h1.trans h7.symm)
          · exact e0 (h0.trans h4.symm)
          · rcases fin3 (col 6) with h6 | h6 | h6
            · exact e17 (h6.trans h12.symm)
            · rcases fin3 (col 10) with h10 | h10 | h10
              · exact e27 (h10.trans h12.symm)
              · rcases fin3 (col 14) with h14 | h14 | h14
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e18 (h7.trans h14.symm)
                  · rcases fin3 (col 21) with h21 | h21 | h21
                    · exact e33 (h12.trans h21.symm)
                    · exact e19 (h7.trans h21.symm)
                    · rcases fin3 (col 2) with h2 | h2 | h2
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · exact e10 (h2.trans h20.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · rcases fin3 (col 19) with h19 | h19 | h19
                            · exact e32 (h12.trans h19.symm)
                            · exact e42 (h19.trans h20.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e23 (h8.trans h17.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e36 (h14.trans h16.symm)
                                · exact e22 (h8.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e13 (h3.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e30 (h11.trans h22.symm)
                                        · exact e21 (h8.trans h11.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e34 (h13.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                          · exact e12 (h3.trans h13.symm)
                                      · exact e20 (h8.trans h9.symm)
                                      · exact e26 (h9.trans h16.symm)
                                  · exact e24 (h8.trans h22.symm)
                                  · exact e38 (h16.trans h22.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e13 (h3.trans h22.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e30 (h11.trans h22.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e34 (h13.trans h14.symm)
                                          · exact e12 (h3.trans h13.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                        · exact e21 (h8.trans h11.symm)
                                      · exact e26 (h9.trans h16.symm)
                                      · exact e20 (h8.trans h9.symm)
                                    · exact e11 (h3.trans h8.symm)
                                  · exact e38 (h16.trans h22.symm)
                                  · exact e24 (h8.trans h22.symm)
                                · exact e22 (h8.trans h16.symm)
                          · exact e40 (h17.trans h20.symm)
                          · exact e41 (h17.trans h21.symm)
                        · exact e16 (h5.trans h20.symm)
                      · exact e7 (h2.trans h4.symm)
                      · rcases fin3 (col 18) with h18 | h18 | h18
                        · exact e31 (h12.trans h18.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · exact e40 (h17.trans h20.symm)
                            · rcases fin3 (col 19) with h19 | h19 | h19
                              · exact e32 (h12.trans h19.symm)
                              · exact e42 (h19.trans h20.symm)
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · exact e23 (h8.trans h17.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e36 (h14.trans h16.symm)
                                  · exact e22 (h8.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e13 (h3.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e30 (h11.trans h22.symm)
                                          · exact e21 (h8.trans h11.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e34 (h13.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                            · exact e12 (h3.trans h13.symm)
                                        · exact e20 (h8.trans h9.symm)
                                        · exact e26 (h9.trans h16.symm)
                                    · exact e24 (h8.trans h22.symm)
                                    · exact e38 (h16.trans h22.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e36 (h14.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e13 (h3.trans h22.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e30 (h11.trans h22.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e34 (h13.trans h14.symm)
                                            · exact e12 (h3.trans h13.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                          · exact e21 (h8.trans h11.symm)
                                        · exact e26 (h9.trans h16.symm)
                                        · exact e20 (h8.trans h9.symm)
                                      · exact e11 (h3.trans h8.symm)
                                    · exact e38 (h16.trans h22.symm)
                                    · exact e24 (h8.trans h22.symm)
                                  · exact e22 (h8.trans h16.symm)
                            · exact e10 (h2.trans h20.symm)
                          · exact e39 (h17.trans h18.symm)
                          · exact e41 (h17.trans h21.symm)
                        · exact e9 (h2.trans h18.symm)
                  · exact e2 (h0.trans h7.symm)
                · exact e28 (h10.trans h14.symm)
                · rcases fin3 (col 19) with h19 | h19 | h19
                  · exact e32 (h12.trans h19.symm)
                  · rcases fin3 (col 20) with h20 | h20 | h20
                    · rcases fin3 (col 2) with h2 | h2 | h2
                      · exact e10 (h2.trans h20.symm)
                      · exact e7 (h2.trans h4.symm)
                      · rcases fin3 (col 18) with h18 | h18 | h18
                        · exact e31 (h12.trans h18.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e40 (h17.trans h20.symm)
                          · exact e39 (h17.trans h18.symm)
                          · rcases fin3 (col 21) with h21 | h21 | h21
                            · exact e33 (h12.trans h21.symm)
                            · rcases fin3 (col 7) with h7 | h7 | h7
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e22 (h8.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e24 (h8.trans h22.symm)
                                    · exact e38 (h16.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e11 (h3.trans h8.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e20 (h8.trans h9.symm)
                                        · exact e26 (h9.trans h16.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e21 (h8.trans h11.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                            · exact e12 (h3.trans h13.symm)
                                            · exact e34 (h13.trans h14.symm)
                                          · exact e30 (h11.trans h22.symm)
                                      · exact e13 (h3.trans h22.symm)
                                  · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e38 (h16.trans h22.symm)
                                    · exact e24 (h8.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e26 (h9.trans h16.symm)
                                        · exact e20 (h8.trans h9.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e12 (h3.trans h13.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                            · exact e34 (h13.trans h14.symm)
                                          · exact e21 (h8.trans h11.symm)
                                          · exact e30 (h11.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                      · exact e13 (h3.trans h22.symm)
                                  · exact e22 (h8.trans h16.symm)
                                  · exact e36 (h14.trans h16.symm)
                                · exact e23 (h8.trans h17.symm)
                              · exact e19 (h7.trans h21.symm)
                              · exact e2 (h0.trans h7.symm)
                            · exact e41 (h17.trans h21.symm)
                        · exact e9 (h2.trans h18.symm)
                    · exact e42 (h19.trans h20.symm)
                    · exact e16 (h5.trans h20.symm)
                  · exact e37 (h14.trans h19.symm)
              · exact e3 (h0.trans h10.symm)
            · exact e1 (h0.trans h6.symm)
      · exact e4 (h1.trans h4.symm)
  · rcases fin3 (col 1) with h1 | h1 | h1
    · rcases fin3 (col 4) with h4 | h4 | h4
      · exact e4 (h1.trans h4.symm)
      · rcases fin3 (col 0) with h0 | h0 | h0
        · rcases fin3 (col 6) with h6 | h6 | h6
          · exact e1 (h0.trans h6.symm)
          · exact e17 (h6.trans h12.symm)
          · rcases fin3 (col 2) with h2 | h2 | h2
            · rcases fin3 (col 10) with h10 | h10 | h10
              · exact e3 (h0.trans h10.symm)
              · exact e27 (h10.trans h12.symm)
              · rcases fin3 (col 18) with h18 | h18 | h18
                · exact e9 (h2.trans h18.symm)
                · exact e31 (h12.trans h18.symm)
                · rcases fin3 (col 14) with h14 | h14 | h14
                  · rcases fin3 (col 19) with h19 | h19 | h19
                    · exact e37 (h14.trans h19.symm)
                    · exact e32 (h12.trans h19.symm)
                    · rcases fin3 (col 20) with h20 | h20 | h20
                      · exact e10 (h2.trans h20.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · rcases fin3 (col 21) with h21 | h21 | h21
                          · exact e41 (h17.trans h21.symm)
                          · exact e33 (h12.trans h21.symm)
                          · rcases fin3 (col 7) with h7 | h7 | h7
                            · exact e2 (h0.trans h7.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e23 (h8.trans h17.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e36 (h14.trans h16.symm)
                                · exact e22 (h8.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e13 (h3.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e30 (h11.trans h22.symm)
                                        · exact e21 (h8.trans h11.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e34 (h13.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                          · exact e12 (h3.trans h13.symm)
                                      · exact e20 (h8.trans h9.symm)
                                      · exact e26 (h9.trans h16.symm)
                                  · exact e24 (h8.trans h22.symm)
                                  · exact e38 (h16.trans h22.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e13 (h3.trans h22.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e30 (h11.trans h22.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e34 (h13.trans h14.symm)
                                          · exact e12 (h3.trans h13.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                        · exact e21 (h8.trans h11.symm)
                                      · exact e26 (h9.trans h16.symm)
                                      · exact e20 (h8.trans h9.symm)
                                    · exact e11 (h3.trans h8.symm)
                                  · exact e38 (h16.trans h22.symm)
                                  · exact e24 (h8.trans h22.symm)
                                · exact e22 (h8.trans h16.symm)
                            · exact e19 (h7.trans h21.symm)
                        · exact e40 (h17.trans h20.symm)
                        · exact e39 (h17.trans h18.symm)
                      · exact e42 (h19.trans h20.symm)
                  · rcases fin3 (col 7) with h7 | h7 | h7
                    · exact e2 (h0.trans h7.symm)
                    · exact e18 (h7.trans h14.symm)
                    · rcases fin3 (col 21) with h21 | h21 | h21
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e41 (h17.trans h21.symm)
                        · rcases fin3 (col 20) with h20 | h20 | h20
                          · exact e10 (h2.trans h20.symm)
                          · exact e40 (h17.trans h20.symm)
                          · rcases fin3 (col 5) with h5 | h5 | h5
                            · rcases fin3 (col 19) with h19 | h19 | h19
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e22 (h8.trans h16.symm)
                                  · exact e36 (h14.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e24 (h8.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e11 (h3.trans h8.symm)
                                      · exact e13 (h3.trans h22.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e20 (h8.trans h9.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e21 (h8.trans h11.symm)
                                          · exact e30 (h11.trans h22.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                            · exact e34 (h13.trans h14.symm)
                                            · exact e12 (h3.trans h13.symm)
                                        · exact e26 (h9.trans h16.symm)
                                    · exact e38 (h16.trans h22.symm)
                                · exact e23 (h8.trans h17.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e38 (h16.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e26 (h9.trans h16.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e12 (h3.trans h13.symm)
                                            · exact e34 (h13.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                          · exact e30 (h11.trans h22.symm)
                                          · exact e21 (h8.trans h11.symm)
                                        · exact e20 (h8.trans h9.symm)
                                      · exact e13 (h3.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                    · exact e24 (h8.trans h22.symm)
                                  · exact e36 (h14.trans h16.symm)
                                  · exact e22 (h8.trans h16.symm)
                              · exact e32 (h12.trans h19.symm)
                              · exact e42 (h19.trans h20.symm)
                            · exact e14 (h4.trans h5.symm)
                            · exact e16 (h5.trans h20.symm)
                        · exact e39 (h17.trans h18.symm)
                      · exact e33 (h12.trans h21.symm)
                      · exact e19 (h7.trans h21.symm)
                  · exact e28 (h10.trans h14.symm)
            · exact e7 (h2.trans h4.symm)
            · exact e8 (h2.trans h6.symm)
        · exact e0 (h0.trans h4.symm)
        · rcases fin3 (col 7) with h7 | h7 | h7
          · exact e5 (h1.trans h7.symm)
          · rcases fin3 (col 6) with h6 | h6 | h6
            · rcases fin3 (col 2) with h2 | h2 | h2
              · exact e8 (h2.trans h6.symm)
              · exact e7 (h2.trans h4.symm)
              · rcases fin3 (col 10) with h10 | h10 | h10
                · rcases fin3 (col 14) with h14 | h14 | h14
                  · exact e28 (h10.trans h14.symm)
                  · exact e18 (h7.trans h14.symm)
                  · rcases fin3 (col 18) with h18 | h18 | h18
                    · rcases fin3 (col 19) with h19 | h19 | h19
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · exact e42 (h19.trans h20.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e39 (h17.trans h18.symm)
                          · exact e40 (h17.trans h20.symm)
                          · rcases fin3 (col 21) with h21 | h21 | h21
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e22 (h8.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e24 (h8.trans h22.symm)
                                  · exact e38 (h16.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e20 (h8.trans h9.symm)
                                      · exact e26 (h9.trans h16.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e21 (h8.trans h11.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                          · exact e12 (h3.trans h13.symm)
                                          · exact e34 (h13.trans h14.symm)
                                        · exact e30 (h11.trans h22.symm)
                                    · exact e13 (h3.trans h22.symm)
                                · exact e36 (h14.trans h16.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h16.trans h22.symm)
                                  · exact e24 (h8.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e26 (h9.trans h16.symm)
                                      · exact e20 (h8.trans h9.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e12 (h3.trans h13.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                          · exact e34 (h13.trans h14.symm)
                                        · exact e21 (h8.trans h11.symm)
                                        · exact e30 (h11.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · exact e13 (h3.trans h22.symm)
                                · exact e22 (h8.trans h16.symm)
                                · exact e36 (h14.trans h16.symm)
                              · exact e23 (h8.trans h17.symm)
                            · exact e19 (h7.trans h21.symm)
                            · exact e41 (h17.trans h21.symm)
                        · exact e10 (h2.trans h20.symm)
                      · exact e32 (h12.trans h19.symm)
                      · exact e37 (h14.trans h19.symm)
                    · exact e31 (h12.trans h18.symm)
                    · exact e9 (h2.trans h18.symm)
                · exact e27 (h10.trans h12.symm)
                · exact e3 (h0.trans h10.symm)
            · exact e17 (h6.trans h12.symm)
            · exact e1 (h0.trans h6.symm)
          · exact e2 (h0.trans h7.symm)
      · rcases fin3 (col 5) with h5 | h5 | h5
        · rcases fin3 (col 0) with h0 | h0 | h0
          · rcases fin3 (col 6) with h6 | h6 | h6
            · exact e1 (h0.trans h6.symm)
            · exact e17 (h6.trans h12.symm)
            · rcases fin3 (col 10) with h10 | h10 | h10
              · exact e3 (h0.trans h10.symm)
              · exact e27 (h10.trans h12.symm)
              · rcases fin3 (col 14) with h14 | h14 | h14
                · rcases fin3 (col 19) with h19 | h19 | h19
                  · exact e37 (h14.trans h19.symm)
                  · exact e32 (h12.trans h19.symm)
                  · rcases fin3 (col 20) with h20 | h20 | h20
                    · exact e16 (h5.trans h20.symm)
                    · rcases fin3 (col 2) with h2 | h2 | h2
                      · rcases fin3 (col 18) with h18 | h18 | h18
                        · exact e9 (h2.trans h18.symm)
                        · exact e31 (h12.trans h18.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · rcases fin3 (col 21) with h21 | h21 | h21
                            · exact e41 (h17.trans h21.symm)
                            · exact e33 (h12.trans h21.symm)
                            · rcases fin3 (col 7) with h7 | h7 | h7
                              · exact e2 (h0.trans h7.symm)
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · exact e23 (h8.trans h17.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e36 (h14.trans h16.symm)
                                  · exact e22 (h8.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e13 (h3.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e30 (h11.trans h22.symm)
                                          · exact e21 (h8.trans h11.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e34 (h13.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                            · exact e12 (h3.trans h13.symm)
                                        · exact e20 (h8.trans h9.symm)
                                        · exact e26 (h9.trans h16.symm)
                                    · exact e24 (h8.trans h22.symm)
                                    · exact e38 (h16.trans h22.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e36 (h14.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e13 (h3.trans h22.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e30 (h11.trans h22.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e34 (h13.trans h14.symm)
                                            · exact e12 (h3.trans h13.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                          · exact e21 (h8.trans h11.symm)
                                        · exact e26 (h9.trans h16.symm)
                                        · exact e20 (h8.trans h9.symm)
                                      · exact e11 (h3.trans h8.symm)
                                    · exact e38 (h16.trans h22.symm)
                                    · exact e24 (h8.trans h22.symm)
                                  · exact e22 (h8.trans h16.symm)
                              · exact e19 (h7.trans h21.symm)
                          · exact e40 (h17.trans h20.symm)
                          · exact e39 (h17.trans h18.symm)
                      · exact e10 (h2.trans h20.symm)
                      · exact e7 (h2.trans h4.symm)
                    · exact e42 (h19.trans h20.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e2 (h0.trans h7.symm)
                  · exact e18 (h7.trans h14.symm)
                  · rcases fin3 (col 21) with h21 | h21 | h21
                    · rcases fin3 (col 2) with h2 | h2 | h2
                      · rcases fin3 (col 18) with h18 | h18 | h18
                        · exact e9 (h2.trans h18.symm)
                        · exact e31 (h12.trans h18.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e41 (h17.trans h21.symm)
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · exact e10 (h2.trans h20.symm)
                            · exact e40 (h17.trans h20.symm)
                            · rcases fin3 (col 19) with h19 | h19 | h19
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e22 (h8.trans h16.symm)
                                  · exact e36 (h14.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e24 (h8.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e11 (h3.trans h8.symm)
                                      · exact e13 (h3.trans h22.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e20 (h8.trans h9.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e21 (h8.trans h11.symm)
                                          · exact e30 (h11.trans h22.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                            · exact e34 (h13.trans h14.symm)
                                            · exact e12 (h3.trans h13.symm)
                                        · exact e26 (h9.trans h16.symm)
                                    · exact e38 (h16.trans h22.symm)
                                · exact e23 (h8.trans h17.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e38 (h16.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e26 (h9.trans h16.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e12 (h3.trans h13.symm)
                                            · exact e34 (h13.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                          · exact e30 (h11.trans h22.symm)
                                          · exact e21 (h8.trans h11.symm)
                                        · exact e20 (h8.trans h9.symm)
                                      · exact e13 (h3.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                    · exact e24 (h8.trans h22.symm)
                                  · exact e36 (h14.trans h16.symm)
                                  · exact e22 (h8.trans h16.symm)
                              · exact e32 (h12.trans h19.symm)
                              · exact e42 (h19.trans h20.symm)
                          · exact e39 (h17.trans h18.symm)
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · exact e16 (h5.trans h20.symm)
                        · exact e10 (h2.trans h20.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e41 (h17.trans h21.symm)
                          · rcases fin3 (col 19) with h19 | h19 | h19
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e22 (h8.trans h16.symm)
                                · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e24 (h8.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h8.symm)
                                    · exact e13 (h3.trans h22.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e20 (h8.trans h9.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e21 (h8.trans h11.symm)
                                        · exact e30 (h11.trans h22.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                          · exact e34 (h13.trans h14.symm)
                                          · exact e12 (h3.trans h13.symm)
                                      · exact e26 (h9.trans h16.symm)
                                  · exact e38 (h16.trans h22.symm)
                              · exact e23 (h8.trans h17.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h16.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e26 (h9.trans h16.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e12 (h3.trans h13.symm)
                                          · exact e34 (h13.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                        · exact e30 (h11.trans h22.symm)
                                        · exact e21 (h8.trans h11.symm)
                                      · exact e20 (h8.trans h9.symm)
                                    · exact e13 (h3.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                  · exact e24 (h8.trans h22.symm)
                                · exact e36 (h14.trans h16.symm)
                                · exact e22 (h8.trans h16.symm)
                            · exact e32 (h12.trans h19.symm)
                            · exact e42 (h19.trans h20.symm)
                          · exact e40 (h17.trans h20.symm)
                      · exact e7 (h2.trans h4.symm)
                    · exact e33 (h12.trans h21.symm)
                    · exact e19 (h7.trans h21.symm)
                · exact e28 (h10.trans h14.symm)
          · rcases fin3 (col 7) with h7 | h7 | h7
            · exact e5 (h1.trans h7.symm)
            · exact e2 (h0.trans h7.symm)
            · rcases fin3 (col 21) with h21 | h21 | h21
              · rcases fin3 (col 14) with h14 | h14 | h14
                · rcases fin3 (col 10) with h10 | h10 | h10
                  · exact e28 (h10.trans h14.symm)
                  · exact e3 (h0.trans h10.symm)
                  · rcases fin3 (col 19) with h19 | h19 | h19
                    · exact e37 (h14.trans h19.symm)
                    · exact e32 (h12.trans h19.symm)
                    · rcases fin3 (col 20) with h20 | h20 | h20
                      · exact e16 (h5.trans h20.symm)
                      · rcases fin3 (col 2) with h2 | h2 | h2
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e41 (h17.trans h21.symm)
                          · exact e40 (h17.trans h20.symm)
                          · rcases fin3 (col 18) with h18 | h18 | h18
                            · exact e9 (h2.trans h18.symm)
                            · exact e31 (h12.trans h18.symm)
                            · exact e39 (h17.trans h18.symm)
                        · exact e10 (h2.trans h20.symm)
                        · exact e7 (h2.trans h4.symm)
                      · exact e42 (h19.trans h20.symm)
                · rcases fin3 (col 2) with h2 | h2 | h2
                  · rcases fin3 (col 6) with h6 | h6 | h6
                    · exact e8 (h2.trans h6.symm)
                    · exact e1 (h0.trans h6.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e9 (h2.trans h18.symm)
                      · exact e31 (h12.trans h18.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e41 (h17.trans h21.symm)
                        · rcases fin3 (col 20) with h20 | h20 | h20
                          · exact e10 (h2.trans h20.symm)
                          · exact e40 (h17.trans h20.symm)
                          · rcases fin3 (col 19) with h19 | h19 | h19
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e22 (h8.trans h16.symm)
                                · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e24 (h8.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h8.symm)
                                    · exact e13 (h3.trans h22.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e20 (h8.trans h9.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e21 (h8.trans h11.symm)
                                        · exact e30 (h11.trans h22.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                          · exact e34 (h13.trans h14.symm)
                                          · exact e12 (h3.trans h13.symm)
                                      · exact e26 (h9.trans h16.symm)
                                  · exact e38 (h16.trans h22.symm)
                              · exact e23 (h8.trans h17.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h16.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e26 (h9.trans h16.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e12 (h3.trans h13.symm)
                                          · exact e34 (h13.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                        · exact e30 (h11.trans h22.symm)
                                        · exact e21 (h8.trans h11.symm)
                                      · exact e20 (h8.trans h9.symm)
                                    · exact e13 (h3.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                  · exact e24 (h8.trans h22.symm)
                                · exact e36 (h14.trans h16.symm)
                                · exact e22 (h8.trans h16.symm)
                            · exact e32 (h12.trans h19.symm)
                            · exact e42 (h19.trans h20.symm)
                        · exact e39 (h17.trans h18.symm)
                  · rcases fin3 (col 20) with h20 | h20 | h20
                    · exact e16 (h5.trans h20.symm)
                    · exact e10 (h2.trans h20.symm)
                    · rcases fin3 (col 17) with h17 | h17 | h17
                      · exact e41 (h17.trans h21.symm)
                      · rcases fin3 (col 19) with h19 | h19 | h19
                        · rcases fin3 (col 8) with h8 | h8 | h8
                          · rcases fin3 (col 16) with h16 | h16 | h16
                            · exact e22 (h8.trans h16.symm)
                            · exact e36 (h14.trans h16.symm)
                            · rcases fin3 (col 22) with h22 | h22 | h22
                              · exact e24 (h8.trans h22.symm)
                              · rcases fin3 (col 3) with h3 | h3 | h3
                                · exact e11 (h3.trans h8.symm)
                                · exact e13 (h3.trans h22.symm)
                                · rcases fin3 (col 9) with h9 | h9 | h9
                                  · exact e20 (h8.trans h9.symm)
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · exact e21 (h8.trans h11.symm)
                                    · exact e30 (h11.trans h22.symm)
                                    · rcases fin3 (col 13) with h13 | h13 | h13
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e35 (h13.trans h15.symm)
                                        · exact e25 (h9.trans h15.symm)
                                        · exact e29 (h11.trans h15.symm)
                                      · exact e34 (h13.trans h14.symm)
                                      · exact e12 (h3.trans h13.symm)
                                  · exact e26 (h9.trans h16.symm)
                              · exact e38 (h16.trans h22.symm)
                          · exact e23 (h8.trans h17.symm)
                          · rcases fin3 (col 16) with h16 | h16 | h16
                            · rcases fin3 (col 22) with h22 | h22 | h22
                              · exact e38 (h16.trans h22.symm)
                              · rcases fin3 (col 3) with h3 | h3 | h3
                                · rcases fin3 (col 9) with h9 | h9 | h9
                                  · exact e26 (h9.trans h16.symm)
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · rcases fin3 (col 13) with h13 | h13 | h13
                                      · exact e12 (h3.trans h13.symm)
                                      · exact e34 (h13.trans h14.symm)
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e29 (h11.trans h15.symm)
                                        · exact e25 (h9.trans h15.symm)
                                        · exact e35 (h13.trans h15.symm)
                                    · exact e30 (h11.trans h22.symm)
                                    · exact e21 (h8.trans h11.symm)
                                  · exact e20 (h8.trans h9.symm)
                                · exact e13 (h3.trans h22.symm)
                                · exact e11 (h3.trans h8.symm)
                              · exact e24 (h8.trans h22.symm)
                            · exact e36 (h14.trans h16.symm)
                            · exact e22 (h8.trans h16.symm)
                        · exact e32 (h12.trans h19.symm)
                        · exact e42 (h19.trans h20.symm)
                      · exact e40 (h17.trans h20.symm)
                  · exact e7 (h2.trans h4.symm)
                · exact e18 (h7.trans h14.symm)
              · exact e33 (h12.trans h21.symm)
              · exact e19 (h7.trans h21.symm)
          · exact e0 (h0.trans h4.symm)
        · exact e15 (h5.trans h12.symm)
        · exact e14 (h4.trans h5.symm)
    · exact e6 (h1.trans h12.symm)
    · rcases fin3 (col 4) with h4 | h4 | h4
      · rcases fin3 (col 5) with h5 | h5 | h5
        · exact e14 (h4.trans h5.symm)
        · exact e15 (h5.trans h12.symm)
        · rcases fin3 (col 0) with h0 | h0 | h0
          · exact e0 (h0.trans h4.symm)
          · rcases fin3 (col 7) with h7 | h7 | h7
            · rcases fin3 (col 21) with h21 | h21 | h21
              · exact e19 (h7.trans h21.symm)
              · exact e33 (h12.trans h21.symm)
              · rcases fin3 (col 14) with h14 | h14 | h14
                · exact e18 (h7.trans h14.symm)
                · rcases fin3 (col 2) with h2 | h2 | h2
                  · exact e7 (h2.trans h4.symm)
                  · rcases fin3 (col 20) with h20 | h20 | h20
                    · rcases fin3 (col 17) with h17 | h17 | h17
                      · exact e40 (h17.trans h20.symm)
                      · rcases fin3 (col 19) with h19 | h19 | h19
                        · exact e42 (h19.trans h20.symm)
                        · exact e32 (h12.trans h19.symm)
                        · rcases fin3 (col 8) with h8 | h8 | h8
                          · rcases fin3 (col 16) with h16 | h16 | h16
                            · exact e22 (h8.trans h16.symm)
                            · exact e36 (h14.trans h16.symm)
                            · rcases fin3 (col 22) with h22 | h22 | h22
                              · exact e24 (h8.trans h22.symm)
                              · rcases fin3 (col 3) with h3 | h3 | h3
                                · exact e11 (h3.trans h8.symm)
                                · exact e13 (h3.trans h22.symm)
                                · rcases fin3 (col 9) with h9 | h9 | h9
                                  · exact e20 (h8.trans h9.symm)
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · exact e21 (h8.trans h11.symm)
                                    · exact e30 (h11.trans h22.symm)
                                    · rcases fin3 (col 13) with h13 | h13 | h13
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e35 (h13.trans h15.symm)
                                        · exact e25 (h9.trans h15.symm)
                                        · exact e29 (h11.trans h15.symm)
                                      · exact e34 (h13.trans h14.symm)
                                      · exact e12 (h3.trans h13.symm)
                                  · exact e26 (h9.trans h16.symm)
                              · exact e38 (h16.trans h22.symm)
                          · exact e23 (h8.trans h17.symm)
                          · rcases fin3 (col 16) with h16 | h16 | h16
                            · rcases fin3 (col 22) with h22 | h22 | h22
                              · exact e38 (h16.trans h22.symm)
                              · rcases fin3 (col 3) with h3 | h3 | h3
                                · rcases fin3 (col 9) with h9 | h9 | h9
                                  · exact e26 (h9.trans h16.symm)
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · rcases fin3 (col 13) with h13 | h13 | h13
                                      · exact e12 (h3.trans h13.symm)
                                      · exact e34 (h13.trans h14.symm)
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e29 (h11.trans h15.symm)
                                        · exact e25 (h9.trans h15.symm)
                                        · exact e35 (h13.trans h15.symm)
                                    · exact e30 (h11.trans h22.symm)
                                    · exact e21 (h8.trans h11.symm)
                                  · exact e20 (h8.trans h9.symm)
                                · exact e13 (h3.trans h22.symm)
                                · exact e11 (h3.trans h8.symm)
                              · exact e24 (h8.trans h22.symm)
                            · exact e36 (h14.trans h16.symm)
                            · exact e22 (h8.trans h16.symm)
                      · exact e41 (h17.trans h21.symm)
                    · exact e10 (h2.trans h20.symm)
                    · exact e16 (h5.trans h20.symm)
                  · rcases fin3 (col 6) with h6 | h6 | h6
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e39 (h17.trans h18.symm)
                        · rcases fin3 (col 20) with h20 | h20 | h20
                          · rcases fin3 (col 19) with h19 | h19 | h19
                            · exact e42 (h19.trans h20.symm)
                            · exact e32 (h12.trans h19.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e22 (h8.trans h16.symm)
                                · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e24 (h8.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h8.symm)
                                    · exact e13 (h3.trans h22.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e20 (h8.trans h9.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e21 (h8.trans h11.symm)
                                        · exact e30 (h11.trans h22.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                          · exact e34 (h13.trans h14.symm)
                                          · exact e12 (h3.trans h13.symm)
                                      · exact e26 (h9.trans h16.symm)
                                  · exact e38 (h16.trans h22.symm)
                              · exact e23 (h8.trans h17.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h16.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e26 (h9.trans h16.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e12 (h3.trans h13.symm)
                                          · exact e34 (h13.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                        · exact e30 (h11.trans h22.symm)
                                        · exact e21 (h8.trans h11.symm)
                                      · exact e20 (h8.trans h9.symm)
                                    · exact e13 (h3.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                  · exact e24 (h8.trans h22.symm)
                                · exact e36 (h14.trans h16.symm)
                                · exact e22 (h8.trans h16.symm)
                          · exact e40 (h17.trans h20.symm)
                          · exact e10 (h2.trans h20.symm)
                        · exact e41 (h17.trans h21.symm)
                      · exact e31 (h12.trans h18.symm)
                      · exact e9 (h2.trans h18.symm)
                    · exact e1 (h0.trans h6.symm)
                    · exact e8 (h2.trans h6.symm)
                · rcases fin3 (col 10) with h10 | h10 | h10
                  · rcases fin3 (col 19) with h19 | h19 | h19
                    · rcases fin3 (col 20) with h20 | h20 | h20
                      · exact e42 (h19.trans h20.symm)
                      · rcases fin3 (col 2) with h2 | h2 | h2
                        · exact e7 (h2.trans h4.symm)
                        · exact e10 (h2.trans h20.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · rcases fin3 (col 18) with h18 | h18 | h18
                            · exact e39 (h17.trans h18.symm)
                            · exact e31 (h12.trans h18.symm)
                            · exact e9 (h2.trans h18.symm)
                          · exact e40 (h17.trans h20.symm)
                          · exact e41 (h17.trans h21.symm)
                      · exact e16 (h5.trans h20.symm)
                    · exact e32 (h12.trans h19.symm)
                    · exact e37 (h14.trans h19.symm)
                  · exact e3 (h0.trans h10.symm)
                  · exact e28 (h10.trans h14.symm)
            · exact e2 (h0.trans h7.symm)
            · exact e5 (h1.trans h7.symm)
          · rcases fin3 (col 6) with h6 | h6 | h6
            · rcases fin3 (col 10) with h10 | h10 | h10
              · rcases fin3 (col 14) with h14 | h14 | h14
                · exact e28 (h10.trans h14.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · rcases fin3 (col 21) with h21 | h21 | h21
                    · exact e19 (h7.trans h21.symm)
                    · exact e33 (h12.trans h21.symm)
                    · rcases fin3 (col 2) with h2 | h2 | h2
                      · exact e7 (h2.trans h4.symm)
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e40 (h17.trans h20.symm)
                          · rcases fin3 (col 19) with h19 | h19 | h19
                            · exact e42 (h19.trans h20.symm)
                            · exact e32 (h12.trans h19.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e22 (h8.trans h16.symm)
                                · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e24 (h8.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h8.symm)
                                    · exact e13 (h3.trans h22.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e20 (h8.trans h9.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e21 (h8.trans h11.symm)
                                        · exact e30 (h11.trans h22.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                          · exact e34 (h13.trans h14.symm)
                                          · exact e12 (h3.trans h13.symm)
                                      · exact e26 (h9.trans h16.symm)
                                  · exact e38 (h16.trans h22.symm)
                              · exact e23 (h8.trans h17.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h16.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e26 (h9.trans h16.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e12 (h3.trans h13.symm)
                                          · exact e34 (h13.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                        · exact e30 (h11.trans h22.symm)
                                        · exact e21 (h8.trans h11.symm)
                                      · exact e20 (h8.trans h9.symm)
                                    · exact e13 (h3.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                  · exact e24 (h8.trans h22.symm)
                                · exact e36 (h14.trans h16.symm)
                                · exact e22 (h8.trans h16.symm)
                          · exact e41 (h17.trans h21.symm)
                        · exact e10 (h2.trans h20.symm)
                        · exact e16 (h5.trans h20.symm)
                      · rcases fin3 (col 18) with h18 | h18 | h18
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e39 (h17.trans h18.symm)
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · rcases fin3 (col 19) with h19 | h19 | h19
                              · exact e42 (h19.trans h20.symm)
                              · exact e32 (h12.trans h19.symm)
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e22 (h8.trans h16.symm)
                                  · exact e36 (h14.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e24 (h8.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e11 (h3.trans h8.symm)
                                      · exact e13 (h3.trans h22.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e20 (h8.trans h9.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e21 (h8.trans h11.symm)
                                          · exact e30 (h11.trans h22.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                            · exact e34 (h13.trans h14.symm)
                                            · exact e12 (h3.trans h13.symm)
                                        · exact e26 (h9.trans h16.symm)
                                    · exact e38 (h16.trans h22.symm)
                                · exact e23 (h8.trans h17.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e38 (h16.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e26 (h9.trans h16.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e12 (h3.trans h13.symm)
                                            · exact e34 (h13.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                          · exact e30 (h11.trans h22.symm)
                                          · exact e21 (h8.trans h11.symm)
                                        · exact e20 (h8.trans h9.symm)
                                      · exact e13 (h3.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                    · exact e24 (h8.trans h22.symm)
                                  · exact e36 (h14.trans h16.symm)
                                  · exact e22 (h8.trans h16.symm)
                            · exact e40 (h17.trans h20.symm)
                            · exact e10 (h2.trans h20.symm)
                          · exact e41 (h17.trans h21.symm)
                        · exact e31 (h12.trans h18.symm)
                        · exact e9 (h2.trans h18.symm)
                  · exact e18 (h7.trans h14.symm)
                  · exact e2 (h0.trans h7.symm)
                · rcases fin3 (col 19) with h19 | h19 | h19
                  · rcases fin3 (col 20) with h20 | h20 | h20
                    · exact e42 (h19.trans h20.symm)
                    · rcases fin3 (col 2) with h2 | h2 | h2
                      · exact e7 (h2.trans h4.symm)
                      · exact e10 (h2.trans h20.symm)
                      · rcases fin3 (col 18) with h18 | h18 | h18
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e39 (h17.trans h18.symm)
                          · exact e40 (h17.trans h20.symm)
                          · rcases fin3 (col 21) with h21 | h21 | h21
                            · rcases fin3 (col 7) with h7 | h7 | h7
                              · exact e19 (h7.trans h21.symm)
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e22 (h8.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e24 (h8.trans h22.symm)
                                    · exact e38 (h16.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e11 (h3.trans h8.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e20 (h8.trans h9.symm)
                                        · exact e26 (h9.trans h16.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e21 (h8.trans h11.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                            · exact e12 (h3.trans h13.symm)
                                            · exact e34 (h13.trans h14.symm)
                                          · exact e30 (h11.trans h22.symm)
                                      · exact e13 (h3.trans h22.symm)
                                  · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e38 (h16.trans h22.symm)
                                    · exact e24 (h8.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e26 (h9.trans h16.symm)
                                        · exact e20 (h8.trans h9.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e12 (h3.trans h13.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                            · exact e34 (h13.trans h14.symm)
                                          · exact e21 (h8.trans h11.symm)
                                          · exact e30 (h11.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                      · exact e13 (h3.trans h22.symm)
                                  · exact e22 (h8.trans h16.symm)
                                  · exact e36 (h14.trans h16.symm)
                                · exact e23 (h8.trans h17.symm)
                              · exact e2 (h0.trans h7.symm)
                            · exact e33 (h12.trans h21.symm)
                            · exact e41 (h17.trans h21.symm)
                        · exact e31 (h12.trans h18.symm)
                        · exact e9 (h2.trans h18.symm)
                    · exact e16 (h5.trans h20.symm)
                  · exact e32 (h12.trans h19.symm)
                  · exact e37 (h14.trans h19.symm)
              · exact e27 (h10.trans h12.symm)
              · exact e3 (h0.trans h10.symm)
            · exact e17 (h6.trans h12.symm)
            · exact e1 (h0.trans h6.symm)
      · rcases fin3 (col 0) with h0 | h0 | h0
        · rcases fin3 (col 7) with h7 | h7 | h7
          · exact e2 (h0.trans h7.symm)
          · rcases fin3 (col 6) with h6 | h6 | h6
            · exact e1 (h0.trans h6.symm)
            · exact e17 (h6.trans h12.symm)
            · rcases fin3 (col 2) with h2 | h2 | h2
              · rcases fin3 (col 10) with h10 | h10 | h10
                · exact e3 (h0.trans h10.symm)
                · exact e27 (h10.trans h12.symm)
                · rcases fin3 (col 14) with h14 | h14 | h14
                  · rcases fin3 (col 18) with h18 | h18 | h18
                    · exact e9 (h2.trans h18.symm)
                    · exact e31 (h12.trans h18.symm)
                    · rcases fin3 (col 19) with h19 | h19 | h19
                      · exact e37 (h14.trans h19.symm)
                      · exact e32 (h12.trans h19.symm)
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · exact e10 (h2.trans h20.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · rcases fin3 (col 21) with h21 | h21 | h21
                            · exact e41 (h17.trans h21.symm)
                            · exact e19 (h7.trans h21.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e23 (h8.trans h17.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e36 (h14.trans h16.symm)
                                · exact e22 (h8.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e13 (h3.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e30 (h11.trans h22.symm)
                                        · exact e21 (h8.trans h11.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e34 (h13.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                          · exact e12 (h3.trans h13.symm)
                                      · exact e20 (h8.trans h9.symm)
                                      · exact e26 (h9.trans h16.symm)
                                  · exact e24 (h8.trans h22.symm)
                                  · exact e38 (h16.trans h22.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e13 (h3.trans h22.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e30 (h11.trans h22.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e34 (h13.trans h14.symm)
                                          · exact e12 (h3.trans h13.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                        · exact e21 (h8.trans h11.symm)
                                      · exact e26 (h9.trans h16.symm)
                                      · exact e20 (h8.trans h9.symm)
                                    · exact e11 (h3.trans h8.symm)
                                  · exact e38 (h16.trans h22.symm)
                                  · exact e24 (h8.trans h22.symm)
                                · exact e22 (h8.trans h16.symm)
                          · exact e40 (h17.trans h20.symm)
                          · exact e39 (h17.trans h18.symm)
                        · exact e42 (h19.trans h20.symm)
                  · exact e18 (h7.trans h14.symm)
                  · exact e28 (h10.trans h14.symm)
              · exact e7 (h2.trans h4.symm)
              · exact e8 (h2.trans h6.symm)
          · exact e5 (h1.trans h7.symm)
        · exact e0 (h0.trans h4.symm)
        · rcases fin3 (col 6) with h6 | h6 | h6
          · rcases fin3 (col 2) with h2 | h2 | h2
            · exact e8 (h2.trans h6.symm)
            · exact e7 (h2.trans h4.symm)
            · rcases fin3 (col 10) with h10 | h10 | h10
              · rcases fin3 (col 18) with h18 | h18 | h18
                · rcases fin3 (col 14) with h14 | h14 | h14
                  · exact e28 (h10.trans h14.symm)
                  · rcases fin3 (col 7) with h7 | h7 | h7
                    · rcases fin3 (col 21) with h21 | h21 | h21
                      · exact e19 (h7.trans h21.symm)
                      · exact e33 (h12.trans h21.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e39 (h17.trans h18.symm)
                        · rcases fin3 (col 20) with h20 | h20 | h20
                          · rcases fin3 (col 5) with h5 | h5 | h5
                            · exact e16 (h5.trans h20.symm)
                            · exact e14 (h4.trans h5.symm)
                            · rcases fin3 (col 19) with h19 | h19 | h19
                              · exact e42 (h19.trans h20.symm)
                              · exact e32 (h12.trans h19.symm)
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e22 (h8.trans h16.symm)
                                  · exact e36 (h14.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e24 (h8.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e11 (h3.trans h8.symm)
                                      · exact e13 (h3.trans h22.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e20 (h8.trans h9.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e21 (h8.trans h11.symm)
                                          · exact e30 (h11.trans h22.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                            · exact e34 (h13.trans h14.symm)
                                            · exact e12 (h3.trans h13.symm)
                                        · exact e26 (h9.trans h16.symm)
                                    · exact e38 (h16.trans h22.symm)
                                · exact e23 (h8.trans h17.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e38 (h16.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e26 (h9.trans h16.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e12 (h3.trans h13.symm)
                                            · exact e34 (h13.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                          · exact e30 (h11.trans h22.symm)
                                          · exact e21 (h8.trans h11.symm)
                                        · exact e20 (h8.trans h9.symm)
                                      · exact e13 (h3.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                    · exact e24 (h8.trans h22.symm)
                                  · exact e36 (h14.trans h16.symm)
                                  · exact e22 (h8.trans h16.symm)
                          · exact e40 (h17.trans h20.symm)
                          · exact e10 (h2.trans h20.symm)
                        · exact e41 (h17.trans h21.symm)
                    · exact e18 (h7.trans h14.symm)
                    · exact e2 (h0.trans h7.symm)
                  · rcases fin3 (col 19) with h19 | h19 | h19
                    · rcases fin3 (col 20) with h20 | h20 | h20
                      · exact e42 (h19.trans h20.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e39 (h17.trans h18.symm)
                        · exact e40 (h17.trans h20.symm)
                        · rcases fin3 (col 21) with h21 | h21 | h21
                          · rcases fin3 (col 7) with h7 | h7 | h7
                            · exact e19 (h7.trans h21.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e22 (h8.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e24 (h8.trans h22.symm)
                                  · exact e38 (h16.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e20 (h8.trans h9.symm)
                                      · exact e26 (h9.trans h16.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e21 (h8.trans h11.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                          · exact e12 (h3.trans h13.symm)
                                          · exact e34 (h13.trans h14.symm)
                                        · exact e30 (h11.trans h22.symm)
                                    · exact e13 (h3.trans h22.symm)
                                · exact e36 (h14.trans h16.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h16.trans h22.symm)
                                  · exact e24 (h8.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e26 (h9.trans h16.symm)
                                      · exact e20 (h8.trans h9.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e12 (h3.trans h13.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                          · exact e34 (h13.trans h14.symm)
                                        · exact e21 (h8.trans h11.symm)
                                        · exact e30 (h11.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · exact e13 (h3.trans h22.symm)
                                · exact e22 (h8.trans h16.symm)
                                · exact e36 (h14.trans h16.symm)
                              · exact e23 (h8.trans h17.symm)
                            · exact e2 (h0.trans h7.symm)
                          · exact e33 (h12.trans h21.symm)
                          · exact e41 (h17.trans h21.symm)
                      · exact e10 (h2.trans h20.symm)
                    · exact e32 (h12.trans h19.symm)
                    · exact e37 (h14.trans h19.symm)
                · exact e31 (h12.trans h18.symm)
                · exact e9 (h2.trans h18.symm)
              · exact e27 (h10.trans h12.symm)
              · exact e3 (h0.trans h10.symm)
          · exact e17 (h6.trans h12.symm)
          · exact e1 (h0.trans h6.symm)
      · exact e4 (h1.trans h4.symm)
  · rcases fin3 (col 1) with h1 | h1 | h1
    · rcases fin3 (col 4) with h4 | h4 | h4
      · exact e4 (h1.trans h4.symm)
      · rcases fin3 (col 5) with h5 | h5 | h5
        · rcases fin3 (col 0) with h0 | h0 | h0
          · rcases fin3 (col 6) with h6 | h6 | h6
            · exact e1 (h0.trans h6.symm)
            · rcases fin3 (col 10) with h10 | h10 | h10
              · exact e3 (h0.trans h10.symm)
              · rcases fin3 (col 14) with h14 | h14 | h14
                · rcases fin3 (col 19) with h19 | h19 | h19
                  · exact e37 (h14.trans h19.symm)
                  · rcases fin3 (col 20) with h20 | h20 | h20
                    · exact e16 (h5.trans h20.symm)
                    · exact e42 (h19.trans h20.symm)
                    · rcases fin3 (col 2) with h2 | h2 | h2
                      · rcases fin3 (col 18) with h18 | h18 | h18
                        · exact e9 (h2.trans h18.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · rcases fin3 (col 21) with h21 | h21 | h21
                            · exact e41 (h17.trans h21.symm)
                            · rcases fin3 (col 7) with h7 | h7 | h7
                              · exact e2 (h0.trans h7.symm)
                              · exact e19 (h7.trans h21.symm)
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · exact e23 (h8.trans h17.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e36 (h14.trans h16.symm)
                                  · exact e22 (h8.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e13 (h3.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e30 (h11.trans h22.symm)
                                          · exact e21 (h8.trans h11.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e34 (h13.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                            · exact e12 (h3.trans h13.symm)
                                        · exact e20 (h8.trans h9.symm)
                                        · exact e26 (h9.trans h16.symm)
                                    · exact e24 (h8.trans h22.symm)
                                    · exact e38 (h16.trans h22.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e36 (h14.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e13 (h3.trans h22.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e30 (h11.trans h22.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e34 (h13.trans h14.symm)
                                            · exact e12 (h3.trans h13.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                          · exact e21 (h8.trans h11.symm)
                                        · exact e26 (h9.trans h16.symm)
                                        · exact e20 (h8.trans h9.symm)
                                      · exact e11 (h3.trans h8.symm)
                                    · exact e38 (h16.trans h22.symm)
                                    · exact e24 (h8.trans h22.symm)
                                  · exact e22 (h8.trans h16.symm)
                            · exact e33 (h12.trans h21.symm)
                          · exact e39 (h17.trans h18.symm)
                          · exact e40 (h17.trans h20.symm)
                        · exact e31 (h12.trans h18.symm)
                      · exact e7 (h2.trans h4.symm)
                      · exact e10 (h2.trans h20.symm)
                  · exact e32 (h12.trans h19.symm)
                · exact e28 (h10.trans h14.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · exact e2 (h0.trans h7.symm)
                  · rcases fin3 (col 21) with h21 | h21 | h21
                    · rcases fin3 (col 2) with h2 | h2 | h2
                      · rcases fin3 (col 18) with h18 | h18 | h18
                        · exact e9 (h2.trans h18.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e41 (h17.trans h21.symm)
                          · exact e39 (h17.trans h18.symm)
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · exact e10 (h2.trans h20.symm)
                            · rcases fin3 (col 19) with h19 | h19 | h19
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e22 (h8.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e24 (h8.trans h22.symm)
                                    · exact e38 (h16.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e11 (h3.trans h8.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e20 (h8.trans h9.symm)
                                        · exact e26 (h9.trans h16.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e21 (h8.trans h11.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                            · exact e12 (h3.trans h13.symm)
                                            · exact e34 (h13.trans h14.symm)
                                          · exact e30 (h11.trans h22.symm)
                                      · exact e13 (h3.trans h22.symm)
                                  · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e38 (h16.trans h22.symm)
                                    · exact e24 (h8.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e26 (h9.trans h16.symm)
                                        · exact e20 (h8.trans h9.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e12 (h3.trans h13.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                            · exact e34 (h13.trans h14.symm)
                                          · exact e21 (h8.trans h11.symm)
                                          · exact e30 (h11.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                      · exact e13 (h3.trans h22.symm)
                                  · exact e22 (h8.trans h16.symm)
                                  · exact e36 (h14.trans h16.symm)
                                · exact e23 (h8.trans h17.symm)
                              · exact e42 (h19.trans h20.symm)
                              · exact e32 (h12.trans h19.symm)
                            · exact e40 (h17.trans h20.symm)
                        · exact e31 (h12.trans h18.symm)
                      · exact e7 (h2.trans h4.symm)
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · exact e16 (h5.trans h20.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e41 (h17.trans h21.symm)
                          · exact e40 (h17.trans h20.symm)
                          · rcases fin3 (col 19) with h19 | h19 | h19
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e22 (h8.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e24 (h8.trans h22.symm)
                                  · exact e38 (h16.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e20 (h8.trans h9.symm)
                                      · exact e26 (h9.trans h16.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e21 (h8.trans h11.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                          · exact e12 (h3.trans h13.symm)
                                          · exact e34 (h13.trans h14.symm)
                                        · exact e30 (h11.trans h22.symm)
                                    · exact e13 (h3.trans h22.symm)
                                · exact e36 (h14.trans h16.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h16.trans h22.symm)
                                  · exact e24 (h8.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e26 (h9.trans h16.symm)
                                      · exact e20 (h8.trans h9.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e12 (h3.trans h13.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                          · exact e34 (h13.trans h14.symm)
                                        · exact e21 (h8.trans h11.symm)
                                        · exact e30 (h11.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · exact e13 (h3.trans h22.symm)
                                · exact e22 (h8.trans h16.symm)
                                · exact e36 (h14.trans h16.symm)
                              · exact e23 (h8.trans h17.symm)
                            · exact e42 (h19.trans h20.symm)
                            · exact e32 (h12.trans h19.symm)
                        · exact e10 (h2.trans h20.symm)
                    · exact e19 (h7.trans h21.symm)
                    · exact e33 (h12.trans h21.symm)
                  · exact e18 (h7.trans h14.symm)
              · exact e27 (h10.trans h12.symm)
            · exact e17 (h6.trans h12.symm)
          · exact e0 (h0.trans h4.symm)
          · rcases fin3 (col 7) with h7 | h7 | h7
            · exact e5 (h1.trans h7.symm)
            · rcases fin3 (col 21) with h21 | h21 | h21
              · rcases fin3 (col 14) with h14 | h14 | h14
                · rcases fin3 (col 10) with h10 | h10 | h10
                  · exact e28 (h10.trans h14.symm)
                  · rcases fin3 (col 19) with h19 | h19 | h19
                    · exact e37 (h14.trans h19.symm)
                    · rcases fin3 (col 20) with h20 | h20 | h20
                      · exact e16 (h5.trans h20.symm)
                      · exact e42 (h19.trans h20.symm)
                      · rcases fin3 (col 2) with h2 | h2 | h2
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e41 (h17.trans h21.symm)
                          · rcases fin3 (col 18) with h18 | h18 | h18
                            · exact e9 (h2.trans h18.symm)
                            · exact e39 (h17.trans h18.symm)
                            · exact e31 (h12.trans h18.symm)
                          · exact e40 (h17.trans h20.symm)
                        · exact e7 (h2.trans h4.symm)
                        · exact e10 (h2.trans h20.symm)
                    · exact e32 (h12.trans h19.symm)
                  · exact e3 (h0.trans h10.symm)
                · exact e18 (h7.trans h14.symm)
                · rcases fin3 (col 2) with h2 | h2 | h2
                  · rcases fin3 (col 6) with h6 | h6 | h6
                    · exact e8 (h2.trans h6.symm)
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · exact e9 (h2.trans h18.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e41 (h17.trans h21.symm)
                        · exact e39 (h17.trans h18.symm)
                        · rcases fin3 (col 20) with h20 | h20 | h20
                          · exact e10 (h2.trans h20.symm)
                          · rcases fin3 (col 19) with h19 | h19 | h19
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e22 (h8.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e24 (h8.trans h22.symm)
                                  · exact e38 (h16.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e20 (h8.trans h9.symm)
                                      · exact e26 (h9.trans h16.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e21 (h8.trans h11.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                          · exact e12 (h3.trans h13.symm)
                                          · exact e34 (h13.trans h14.symm)
                                        · exact e30 (h11.trans h22.symm)
                                    · exact e13 (h3.trans h22.symm)
                                · exact e36 (h14.trans h16.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h16.trans h22.symm)
                                  · exact e24 (h8.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e26 (h9.trans h16.symm)
                                      · exact e20 (h8.trans h9.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e12 (h3.trans h13.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                          · exact e34 (h13.trans h14.symm)
                                        · exact e21 (h8.trans h11.symm)
                                        · exact e30 (h11.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · exact e13 (h3.trans h22.symm)
                                · exact e22 (h8.trans h16.symm)
                                · exact e36 (h14.trans h16.symm)
                              · exact e23 (h8.trans h17.symm)
                            · exact e42 (h19.trans h20.symm)
                            · exact e32 (h12.trans h19.symm)
                          · exact e40 (h17.trans h20.symm)
                      · exact e31 (h12.trans h18.symm)
                    · exact e1 (h0.trans h6.symm)
                  · exact e7 (h2.trans h4.symm)
                  · rcases fin3 (col 20) with h20 | h20 | h20
                    · exact e16 (h5.trans h20.symm)
                    · rcases fin3 (col 17) with h17 | h17 | h17
                      · exact e41 (h17.trans h21.symm)
                      · exact e40 (h17.trans h20.symm)
                      · rcases fin3 (col 19) with h19 | h19 | h19
                        · rcases fin3 (col 8) with h8 | h8 | h8
                          · rcases fin3 (col 16) with h16 | h16 | h16
                            · exact e22 (h8.trans h16.symm)
                            · rcases fin3 (col 22) with h22 | h22 | h22
                              · exact e24 (h8.trans h22.symm)
                              · exact e38 (h16.trans h22.symm)
                              · rcases fin3 (col 3) with h3 | h3 | h3
                                · exact e11 (h3.trans h8.symm)
                                · rcases fin3 (col 9) with h9 | h9 | h9
                                  · exact e20 (h8.trans h9.symm)
                                  · exact e26 (h9.trans h16.symm)
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · exact e21 (h8.trans h11.symm)
                                    · rcases fin3 (col 13) with h13 | h13 | h13
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e35 (h13.trans h15.symm)
                                        · exact e29 (h11.trans h15.symm)
                                        · exact e25 (h9.trans h15.symm)
                                      · exact e12 (h3.trans h13.symm)
                                      · exact e34 (h13.trans h14.symm)
                                    · exact e30 (h11.trans h22.symm)
                                · exact e13 (h3.trans h22.symm)
                            · exact e36 (h14.trans h16.symm)
                          · rcases fin3 (col 16) with h16 | h16 | h16
                            · rcases fin3 (col 22) with h22 | h22 | h22
                              · exact e38 (h16.trans h22.symm)
                              · exact e24 (h8.trans h22.symm)
                              · rcases fin3 (col 3) with h3 | h3 | h3
                                · rcases fin3 (col 9) with h9 | h9 | h9
                                  · exact e26 (h9.trans h16.symm)
                                  · exact e20 (h8.trans h9.symm)
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · rcases fin3 (col 13) with h13 | h13 | h13
                                      · exact e12 (h3.trans h13.symm)
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e29 (h11.trans h15.symm)
                                        · exact e35 (h13.trans h15.symm)
                                        · exact e25 (h9.trans h15.symm)
                                      · exact e34 (h13.trans h14.symm)
                                    · exact e21 (h8.trans h11.symm)
                                    · exact e30 (h11.trans h22.symm)
                                · exact e11 (h3.trans h8.symm)
                                · exact e13 (h3.trans h22.symm)
                            · exact e22 (h8.trans h16.symm)
                            · exact e36 (h14.trans h16.symm)
                          · exact e23 (h8.trans h17.symm)
                        · exact e42 (h19.trans h20.symm)
                        · exact e32 (h12.trans h19.symm)
                    · exact e10 (h2.trans h20.symm)
              · exact e19 (h7.trans h21.symm)
              · exact e33 (h12.trans h21.symm)
            · exact e2 (h0.trans h7.symm)
        · exact e14 (h4.trans h5.symm)
        · exact e15 (h5.trans h12.symm)
      · rcases fin3 (col 0) with h0 | h0 | h0
        · rcases fin3 (col 6) with h6 | h6 | h6
          · exact e1 (h0.trans h6.symm)
          · rcases fin3 (col 2) with h2 | h2 | h2
            · rcases fin3 (col 10) with h10 | h10 | h10
              · exact e3 (h0.trans h10.symm)
              · rcases fin3 (col 18) with h18 | h18 | h18
                · exact e9 (h2.trans h18.symm)
                · rcases fin3 (col 14) with h14 | h14 | h14
                  · rcases fin3 (col 19) with h19 | h19 | h19
                    · exact e37 (h14.trans h19.symm)
                    · rcases fin3 (col 20) with h20 | h20 | h20
                      · exact e10 (h2.trans h20.symm)
                      · exact e42 (h19.trans h20.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · rcases fin3 (col 21) with h21 | h21 | h21
                          · exact e41 (h17.trans h21.symm)
                          · rcases fin3 (col 7) with h7 | h7 | h7
                            · exact e2 (h0.trans h7.symm)
                            · exact e19 (h7.trans h21.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e23 (h8.trans h17.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e36 (h14.trans h16.symm)
                                · exact e22 (h8.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e13 (h3.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e30 (h11.trans h22.symm)
                                        · exact e21 (h8.trans h11.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e34 (h13.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                          · exact e12 (h3.trans h13.symm)
                                      · exact e20 (h8.trans h9.symm)
                                      · exact e26 (h9.trans h16.symm)
                                  · exact e24 (h8.trans h22.symm)
                                  · exact e38 (h16.trans h22.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e13 (h3.trans h22.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e30 (h11.trans h22.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e34 (h13.trans h14.symm)
                                          · exact e12 (h3.trans h13.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                        · exact e21 (h8.trans h11.symm)
                                      · exact e26 (h9.trans h16.symm)
                                      · exact e20 (h8.trans h9.symm)
                                    · exact e11 (h3.trans h8.symm)
                                  · exact e38 (h16.trans h22.symm)
                                  · exact e24 (h8.trans h22.symm)
                                · exact e22 (h8.trans h16.symm)
                          · exact e33 (h12.trans h21.symm)
                        · exact e39 (h17.trans h18.symm)
                        · exact e40 (h17.trans h20.symm)
                    · exact e32 (h12.trans h19.symm)
                  · exact e28 (h10.trans h14.symm)
                  · rcases fin3 (col 7) with h7 | h7 | h7
                    · exact e2 (h0.trans h7.symm)
                    · rcases fin3 (col 21) with h21 | h21 | h21
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e41 (h17.trans h21.symm)
                        · exact e39 (h17.trans h18.symm)
                        · rcases fin3 (col 20) with h20 | h20 | h20
                          · exact e10 (h2.trans h20.symm)
                          · rcases fin3 (col 5) with h5 | h5 | h5
                            · rcases fin3 (col 19) with h19 | h19 | h19
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e22 (h8.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e24 (h8.trans h22.symm)
                                    · exact e38 (h16.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e11 (h3.trans h8.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e20 (h8.trans h9.symm)
                                        · exact e26 (h9.trans h16.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e21 (h8.trans h11.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                            · exact e12 (h3.trans h13.symm)
                                            · exact e34 (h13.trans h14.symm)
                                          · exact e30 (h11.trans h22.symm)
                                      · exact e13 (h3.trans h22.symm)
                                  · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e38 (h16.trans h22.symm)
                                    · exact e24 (h8.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e26 (h9.trans h16.symm)
                                        · exact e20 (h8.trans h9.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e12 (h3.trans h13.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                            · exact e34 (h13.trans h14.symm)
                                          · exact e21 (h8.trans h11.symm)
                                          · exact e30 (h11.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                      · exact e13 (h3.trans h22.symm)
                                  · exact e22 (h8.trans h16.symm)
                                  · exact e36 (h14.trans h16.symm)
                                · exact e23 (h8.trans h17.symm)
                              · exact e42 (h19.trans h20.symm)
                              · exact e32 (h12.trans h19.symm)
                            · exact e16 (h5.trans h20.symm)
                            · exact e14 (h4.trans h5.symm)
                          · exact e40 (h17.trans h20.symm)
                      · exact e19 (h7.trans h21.symm)
                      · exact e33 (h12.trans h21.symm)
                    · exact e18 (h7.trans h14.symm)
                · exact e31 (h12.trans h18.symm)
              · exact e27 (h10.trans h12.symm)
            · exact e8 (h2.trans h6.symm)
            · exact e7 (h2.trans h4.symm)
          · exact e17 (h6.trans h12.symm)
        · rcases fin3 (col 7) with h7 | h7 | h7
          · exact e5 (h1.trans h7.symm)
          · exact e2 (h0.trans h7.symm)
          · rcases fin3 (col 6) with h6 | h6 | h6
            · rcases fin3 (col 2) with h2 | h2 | h2
              · exact e8 (h2.trans h6.symm)
              · rcases fin3 (col 10) with h10 | h10 | h10
                · rcases fin3 (col 14) with h14 | h14 | h14
                  · exact e28 (h10.trans h14.symm)
                  · rcases fin3 (col 18) with h18 | h18 | h18
                    · rcases fin3 (col 19) with h19 | h19 | h19
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · exact e42 (h19.trans h20.symm)
                        · exact e10 (h2.trans h20.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e39 (h17.trans h18.symm)
                          · rcases fin3 (col 21) with h21 | h21 | h21
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e22 (h8.trans h16.symm)
                                · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e24 (h8.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h8.symm)
                                    · exact e13 (h3.trans h22.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e20 (h8.trans h9.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e21 (h8.trans h11.symm)
                                        · exact e30 (h11.trans h22.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                          · exact e34 (h13.trans h14.symm)
                                          · exact e12 (h3.trans h13.symm)
                                      · exact e26 (h9.trans h16.symm)
                                  · exact e38 (h16.trans h22.symm)
                              · exact e23 (h8.trans h17.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h16.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e26 (h9.trans h16.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e12 (h3.trans h13.symm)
                                          · exact e34 (h13.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                        · exact e30 (h11.trans h22.symm)
                                        · exact e21 (h8.trans h11.symm)
                                      · exact e20 (h8.trans h9.symm)
                                    · exact e13 (h3.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                  · exact e24 (h8.trans h22.symm)
                                · exact e36 (h14.trans h16.symm)
                                · exact e22 (h8.trans h16.symm)
                            · exact e41 (h17.trans h21.symm)
                            · exact e19 (h7.trans h21.symm)
                          · exact e40 (h17.trans h20.symm)
                      · exact e37 (h14.trans h19.symm)
                      · exact e32 (h12.trans h19.symm)
                    · exact e9 (h2.trans h18.symm)
                    · exact e31 (h12.trans h18.symm)
                  · exact e18 (h7.trans h14.symm)
                · exact e3 (h0.trans h10.symm)
                · exact e27 (h10.trans h12.symm)
              · exact e7 (h2.trans h4.symm)
            · exact e1 (h0.trans h6.symm)
            · exact e17 (h6.trans h12.symm)
        · exact e0 (h0.trans h4.symm)
    · rcases fin3 (col 4) with h4 | h4 | h4
      · rcases fin3 (col 5) with h5 | h5 | h5
        · exact e14 (h4.trans h5.symm)
        · rcases fin3 (col 0) with h0 | h0 | h0
          · exact e0 (h0.trans h4.symm)
          · rcases fin3 (col 6) with h6 | h6 | h6
            · rcases fin3 (col 10) with h10 | h10 | h10
              · rcases fin3 (col 14) with h14 | h14 | h14
                · exact e28 (h10.trans h14.symm)
                · rcases fin3 (col 19) with h19 | h19 | h19
                  · rcases fin3 (col 20) with h20 | h20 | h20
                    · exact e42 (h19.trans h20.symm)
                    · exact e16 (h5.trans h20.symm)
                    · rcases fin3 (col 2) with h2 | h2 | h2
                      · exact e7 (h2.trans h4.symm)
                      · rcases fin3 (col 18) with h18 | h18 | h18
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e39 (h17.trans h18.symm)
                          · rcases fin3 (col 21) with h21 | h21 | h21
                            · rcases fin3 (col 7) with h7 | h7 | h7
                              · exact e19 (h7.trans h21.symm)
                              · exact e2 (h0.trans h7.symm)
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e22 (h8.trans h16.symm)
                                  · exact e36 (h14.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e24 (h8.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e11 (h3.trans h8.symm)
                                      · exact e13 (h3.trans h22.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e20 (h8.trans h9.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e21 (h8.trans h11.symm)
                                          · exact e30 (h11.trans h22.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                            · exact e34 (h13.trans h14.symm)
                                            · exact e12 (h3.trans h13.symm)
                                        · exact e26 (h9.trans h16.symm)
                                    · exact e38 (h16.trans h22.symm)
                                · exact e23 (h8.trans h17.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e38 (h16.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e26 (h9.trans h16.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e12 (h3.trans h13.symm)
                                            · exact e34 (h13.trans h14.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                          · exact e30 (h11.trans h22.symm)
                                          · exact e21 (h8.trans h11.symm)
                                        · exact e20 (h8.trans h9.symm)
                                      · exact e13 (h3.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                    · exact e24 (h8.trans h22.symm)
                                  · exact e36 (h14.trans h16.symm)
                                  · exact e22 (h8.trans h16.symm)
                            · exact e41 (h17.trans h21.symm)
                            · exact e33 (h12.trans h21.symm)
                          · exact e40 (h17.trans h20.symm)
                        · exact e9 (h2.trans h18.symm)
                        · exact e31 (h12.trans h18.symm)
                      · exact e10 (h2.trans h20.symm)
                  · exact e37 (h14.trans h19.symm)
                  · exact e32 (h12.trans h19.symm)
                · rcases fin3 (col 7) with h7 | h7 | h7
                  · rcases fin3 (col 21) with h21 | h21 | h21
                    · exact e19 (h7.trans h21.symm)
                    · rcases fin3 (col 2) with h2 | h2 | h2
                      · exact e7 (h2.trans h4.symm)
                      · rcases fin3 (col 18) with h18 | h18 | h18
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e39 (h17.trans h18.symm)
                          · exact e41 (h17.trans h21.symm)
                          · rcases fin3 (col 20) with h20 | h20 | h20
                            · rcases fin3 (col 19) with h19 | h19 | h19
                              · exact e42 (h19.trans h20.symm)
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e22 (h8.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e24 (h8.trans h22.symm)
                                    · exact e38 (h16.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e11 (h3.trans h8.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e20 (h8.trans h9.symm)
                                        · exact e26 (h9.trans h16.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e21 (h8.trans h11.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                            · exact e12 (h3.trans h13.symm)
                                            · exact e34 (h13.trans h14.symm)
                                          · exact e30 (h11.trans h22.symm)
                                      · exact e13 (h3.trans h22.symm)
                                  · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e38 (h16.trans h22.symm)
                                    · exact e24 (h8.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e26 (h9.trans h16.symm)
                                        · exact e20 (h8.trans h9.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e12 (h3.trans h13.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                            · exact e34 (h13.trans h14.symm)
                                          · exact e21 (h8.trans h11.symm)
                                          · exact e30 (h11.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                      · exact e13 (h3.trans h22.symm)
                                  · exact e22 (h8.trans h16.symm)
                                  · exact e36 (h14.trans h16.symm)
                                · exact e23 (h8.trans h17.symm)
                              · exact e32 (h12.trans h19.symm)
                            · exact e10 (h2.trans h20.symm)
                            · exact e40 (h17.trans h20.symm)
                        · exact e9 (h2.trans h18.symm)
                        · exact e31 (h12.trans h18.symm)
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · exact e40 (h17.trans h20.symm)
                          · exact e41 (h17.trans h21.symm)
                          · rcases fin3 (col 19) with h19 | h19 | h19
                            · exact e42 (h19.trans h20.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e22 (h8.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e24 (h8.trans h22.symm)
                                  · exact e38 (h16.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e20 (h8.trans h9.symm)
                                      · exact e26 (h9.trans h16.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e21 (h8.trans h11.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                          · exact e12 (h3.trans h13.symm)
                                          · exact e34 (h13.trans h14.symm)
                                        · exact e30 (h11.trans h22.symm)
                                    · exact e13 (h3.trans h22.symm)
                                · exact e36 (h14.trans h16.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h16.trans h22.symm)
                                  · exact e24 (h8.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e26 (h9.trans h16.symm)
                                      · exact e20 (h8.trans h9.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e12 (h3.trans h13.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                          · exact e34 (h13.trans h14.symm)
                                        · exact e21 (h8.trans h11.symm)
                                        · exact e30 (h11.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · exact e13 (h3.trans h22.symm)
                                · exact e22 (h8.trans h16.symm)
                                · exact e36 (h14.trans h16.symm)
                              · exact e23 (h8.trans h17.symm)
                            · exact e32 (h12.trans h19.symm)
                        · exact e16 (h5.trans h20.symm)
                        · exact e10 (h2.trans h20.symm)
                    · exact e33 (h12.trans h21.symm)
                  · exact e2 (h0.trans h7.symm)
                  · exact e18 (h7.trans h14.symm)
              · exact e3 (h0.trans h10.symm)
              · exact e27 (h10.trans h12.symm)
            · exact e1 (h0.trans h6.symm)
            · exact e17 (h6.trans h12.symm)
          · rcases fin3 (col 7) with h7 | h7 | h7
            · rcases fin3 (col 21) with h21 | h21 | h21
              · exact e19 (h7.trans h21.symm)
              · rcases fin3 (col 14) with h14 | h14 | h14
                · exact e18 (h7.trans h14.symm)
                · rcases fin3 (col 10) with h10 | h10 | h10
                  · rcases fin3 (col 19) with h19 | h19 | h19
                    · rcases fin3 (col 20) with h20 | h20 | h20
                      · exact e42 (h19.trans h20.symm)
                      · exact e16 (h5.trans h20.symm)
                      · rcases fin3 (col 2) with h2 | h2 | h2
                        · exact e7 (h2.trans h4.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · rcases fin3 (col 18) with h18 | h18 | h18
                            · exact e39 (h17.trans h18.symm)
                            · exact e9 (h2.trans h18.symm)
                            · exact e31 (h12.trans h18.symm)
                          · exact e41 (h17.trans h21.symm)
                          · exact e40 (h17.trans h20.symm)
                        · exact e10 (h2.trans h20.symm)
                    · exact e37 (h14.trans h19.symm)
                    · exact e32 (h12.trans h19.symm)
                  · exact e28 (h10.trans h14.symm)
                  · exact e3 (h0.trans h10.symm)
                · rcases fin3 (col 2) with h2 | h2 | h2
                  · exact e7 (h2.trans h4.symm)
                  · rcases fin3 (col 6) with h6 | h6 | h6
                    · rcases fin3 (col 18) with h18 | h18 | h18
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e39 (h17.trans h18.symm)
                        · exact e41 (h17.trans h21.symm)
                        · rcases fin3 (col 20) with h20 | h20 | h20
                          · rcases fin3 (col 19) with h19 | h19 | h19
                            · exact e42 (h19.trans h20.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e22 (h8.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e24 (h8.trans h22.symm)
                                  · exact e38 (h16.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e20 (h8.trans h9.symm)
                                      · exact e26 (h9.trans h16.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e21 (h8.trans h11.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                          · exact e12 (h3.trans h13.symm)
                                          · exact e34 (h13.trans h14.symm)
                                        · exact e30 (h11.trans h22.symm)
                                    · exact e13 (h3.trans h22.symm)
                                · exact e36 (h14.trans h16.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h16.trans h22.symm)
                                  · exact e24 (h8.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e26 (h9.trans h16.symm)
                                      · exact e20 (h8.trans h9.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e12 (h3.trans h13.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                          · exact e34 (h13.trans h14.symm)
                                        · exact e21 (h8.trans h11.symm)
                                        · exact e30 (h11.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · exact e13 (h3.trans h22.symm)
                                · exact e22 (h8.trans h16.symm)
                                · exact e36 (h14.trans h16.symm)
                              · exact e23 (h8.trans h17.symm)
                            · exact e32 (h12.trans h19.symm)
                          · exact e10 (h2.trans h20.symm)
                          · exact e40 (h17.trans h20.symm)
                      · exact e9 (h2.trans h18.symm)
                      · exact e31 (h12.trans h18.symm)
                    · exact e8 (h2.trans h6.symm)
                    · exact e1 (h0.trans h6.symm)
                  · rcases fin3 (col 20) with h20 | h20 | h20
                    · rcases fin3 (col 17) with h17 | h17 | h17
                      · exact e40 (h17.trans h20.symm)
                      · exact e41 (h17.trans h21.symm)
                      · rcases fin3 (col 19) with h19 | h19 | h19
                        · exact e42 (h19.trans h20.symm)
                        · rcases fin3 (col 8) with h8 | h8 | h8
                          · rcases fin3 (col 16) with h16 | h16 | h16
                            · exact e22 (h8.trans h16.symm)
                            · rcases fin3 (col 22) with h22 | h22 | h22
                              · exact e24 (h8.trans h22.symm)
                              · exact e38 (h16.trans h22.symm)
                              · rcases fin3 (col 3) with h3 | h3 | h3
                                · exact e11 (h3.trans h8.symm)
                                · rcases fin3 (col 9) with h9 | h9 | h9
                                  · exact e20 (h8.trans h9.symm)
                                  · exact e26 (h9.trans h16.symm)
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · exact e21 (h8.trans h11.symm)
                                    · rcases fin3 (col 13) with h13 | h13 | h13
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e35 (h13.trans h15.symm)
                                        · exact e29 (h11.trans h15.symm)
                                        · exact e25 (h9.trans h15.symm)
                                      · exact e12 (h3.trans h13.symm)
                                      · exact e34 (h13.trans h14.symm)
                                    · exact e30 (h11.trans h22.symm)
                                · exact e13 (h3.trans h22.symm)
                            · exact e36 (h14.trans h16.symm)
                          · rcases fin3 (col 16) with h16 | h16 | h16
                            · rcases fin3 (col 22) with h22 | h22 | h22
                              · exact e38 (h16.trans h22.symm)
                              · exact e24 (h8.trans h22.symm)
                              · rcases fin3 (col 3) with h3 | h3 | h3
                                · rcases fin3 (col 9) with h9 | h9 | h9
                                  · exact e26 (h9.trans h16.symm)
                                  · exact e20 (h8.trans h9.symm)
                                  · rcases fin3 (col 11) with h11 | h11 | h11
                                    · rcases fin3 (col 13) with h13 | h13 | h13
                                      · exact e12 (h3.trans h13.symm)
                                      · rcases fin3 (col 15) with h15 | h15 | h15
                                        · exact e29 (h11.trans h15.symm)
                                        · exact e35 (h13.trans h15.symm)
                                        · exact e25 (h9.trans h15.symm)
                                      · exact e34 (h13.trans h14.symm)
                                    · exact e21 (h8.trans h11.symm)
                                    · exact e30 (h11.trans h22.symm)
                                · exact e11 (h3.trans h8.symm)
                                · exact e13 (h3.trans h22.symm)
                            · exact e22 (h8.trans h16.symm)
                            · exact e36 (h14.trans h16.symm)
                          · exact e23 (h8.trans h17.symm)
                        · exact e32 (h12.trans h19.symm)
                    · exact e16 (h5.trans h20.symm)
                    · exact e10 (h2.trans h20.symm)
              · exact e33 (h12.trans h21.symm)
            · exact e5 (h1.trans h7.symm)
            · exact e2 (h0.trans h7.symm)
        · exact e15 (h5.trans h12.symm)
      · exact e4 (h1.trans h4.symm)
      · rcases fin3 (col 0) with h0 | h0 | h0
        · rcases fin3 (col 7) with h7 | h7 | h7
          · exact e2 (h0.trans h7.symm)
          · exact e5 (h1.trans h7.symm)
          · rcases fin3 (col 6) with h6 | h6 | h6
            · exact e1 (h0.trans h6.symm)
            · rcases fin3 (col 2) with h2 | h2 | h2
              · rcases fin3 (col 10) with h10 | h10 | h10
                · exact e3 (h0.trans h10.symm)
                · rcases fin3 (col 14) with h14 | h14 | h14
                  · rcases fin3 (col 18) with h18 | h18 | h18
                    · exact e9 (h2.trans h18.symm)
                    · rcases fin3 (col 19) with h19 | h19 | h19
                      · exact e37 (h14.trans h19.symm)
                      · rcases fin3 (col 20) with h20 | h20 | h20
                        · exact e10 (h2.trans h20.symm)
                        · exact e42 (h19.trans h20.symm)
                        · rcases fin3 (col 17) with h17 | h17 | h17
                          · rcases fin3 (col 21) with h21 | h21 | h21
                            · exact e41 (h17.trans h21.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · exact e23 (h8.trans h17.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e36 (h14.trans h16.symm)
                                · exact e22 (h8.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e13 (h3.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e30 (h11.trans h22.symm)
                                        · exact e21 (h8.trans h11.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e34 (h13.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                          · exact e12 (h3.trans h13.symm)
                                      · exact e20 (h8.trans h9.symm)
                                      · exact e26 (h9.trans h16.symm)
                                  · exact e24 (h8.trans h22.symm)
                                  · exact e38 (h16.trans h22.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e13 (h3.trans h22.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e30 (h11.trans h22.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e34 (h13.trans h14.symm)
                                          · exact e12 (h3.trans h13.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                        · exact e21 (h8.trans h11.symm)
                                      · exact e26 (h9.trans h16.symm)
                                      · exact e20 (h8.trans h9.symm)
                                    · exact e11 (h3.trans h8.symm)
                                  · exact e38 (h16.trans h22.symm)
                                  · exact e24 (h8.trans h22.symm)
                                · exact e22 (h8.trans h16.symm)
                            · exact e19 (h7.trans h21.symm)
                          · exact e39 (h17.trans h18.symm)
                          · exact e40 (h17.trans h20.symm)
                      · exact e32 (h12.trans h19.symm)
                    · exact e31 (h12.trans h18.symm)
                  · exact e28 (h10.trans h14.symm)
                  · exact e18 (h7.trans h14.symm)
                · exact e27 (h10.trans h12.symm)
              · exact e8 (h2.trans h6.symm)
              · exact e7 (h2.trans h4.symm)
            · exact e17 (h6.trans h12.symm)
        · rcases fin3 (col 6) with h6 | h6 | h6
          · rcases fin3 (col 2) with h2 | h2 | h2
            · exact e8 (h2.trans h6.symm)
            · rcases fin3 (col 10) with h10 | h10 | h10
              · rcases fin3 (col 18) with h18 | h18 | h18
                · rcases fin3 (col 14) with h14 | h14 | h14
                  · exact e28 (h10.trans h14.symm)
                  · rcases fin3 (col 19) with h19 | h19 | h19
                    · rcases fin3 (col 20) with h20 | h20 | h20
                      · exact e42 (h19.trans h20.symm)
                      · exact e10 (h2.trans h20.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e39 (h17.trans h18.symm)
                        · rcases fin3 (col 21) with h21 | h21 | h21
                          · rcases fin3 (col 7) with h7 | h7 | h7
                            · exact e19 (h7.trans h21.symm)
                            · exact e2 (h0.trans h7.symm)
                            · rcases fin3 (col 8) with h8 | h8 | h8
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · exact e22 (h8.trans h16.symm)
                                · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e24 (h8.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · exact e11 (h3.trans h8.symm)
                                    · exact e13 (h3.trans h22.symm)
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e20 (h8.trans h9.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · exact e21 (h8.trans h11.symm)
                                        · exact e30 (h11.trans h22.symm)
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e35 (h13.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e29 (h11.trans h15.symm)
                                          · exact e34 (h13.trans h14.symm)
                                          · exact e12 (h3.trans h13.symm)
                                      · exact e26 (h9.trans h16.symm)
                                  · exact e38 (h16.trans h22.symm)
                              · exact e23 (h8.trans h17.symm)
                              · rcases fin3 (col 16) with h16 | h16 | h16
                                · rcases fin3 (col 22) with h22 | h22 | h22
                                  · exact e38 (h16.trans h22.symm)
                                  · rcases fin3 (col 3) with h3 | h3 | h3
                                    · rcases fin3 (col 9) with h9 | h9 | h9
                                      · exact e26 (h9.trans h16.symm)
                                      · rcases fin3 (col 11) with h11 | h11 | h11
                                        · rcases fin3 (col 13) with h13 | h13 | h13
                                          · exact e12 (h3.trans h13.symm)
                                          · exact e34 (h13.trans h14.symm)
                                          · rcases fin3 (col 15) with h15 | h15 | h15
                                            · exact e29 (h11.trans h15.symm)
                                            · exact e25 (h9.trans h15.symm)
                                            · exact e35 (h13.trans h15.symm)
                                        · exact e30 (h11.trans h22.symm)
                                        · exact e21 (h8.trans h11.symm)
                                      · exact e20 (h8.trans h9.symm)
                                    · exact e13 (h3.trans h22.symm)
                                    · exact e11 (h3.trans h8.symm)
                                  · exact e24 (h8.trans h22.symm)
                                · exact e36 (h14.trans h16.symm)
                                · exact e22 (h8.trans h16.symm)
                          · exact e41 (h17.trans h21.symm)
                          · exact e33 (h12.trans h21.symm)
                        · exact e40 (h17.trans h20.symm)
                    · exact e37 (h14.trans h19.symm)
                    · exact e32 (h12.trans h19.symm)
                  · rcases fin3 (col 7) with h7 | h7 | h7
                    · rcases fin3 (col 21) with h21 | h21 | h21
                      · exact e19 (h7.trans h21.symm)
                      · rcases fin3 (col 17) with h17 | h17 | h17
                        · exact e39 (h17.trans h18.symm)
                        · exact e41 (h17.trans h21.symm)
                        · rcases fin3 (col 20) with h20 | h20 | h20
                          · rcases fin3 (col 5) with h5 | h5 | h5
                            · exact e16 (h5.trans h20.symm)
                            · rcases fin3 (col 19) with h19 | h19 | h19
                              · exact e42 (h19.trans h20.symm)
                              · rcases fin3 (col 8) with h8 | h8 | h8
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · exact e22 (h8.trans h16.symm)
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e24 (h8.trans h22.symm)
                                    · exact e38 (h16.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · exact e11 (h3.trans h8.symm)
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e20 (h8.trans h9.symm)
                                        · exact e26 (h9.trans h16.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · exact e21 (h8.trans h11.symm)
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                            · exact e12 (h3.trans h13.symm)
                                            · exact e34 (h13.trans h14.symm)
                                          · exact e30 (h11.trans h22.symm)
                                      · exact e13 (h3.trans h22.symm)
                                  · exact e36 (h14.trans h16.symm)
                                · rcases fin3 (col 16) with h16 | h16 | h16
                                  · rcases fin3 (col 22) with h22 | h22 | h22
                                    · exact e38 (h16.trans h22.symm)
                                    · exact e24 (h8.trans h22.symm)
                                    · rcases fin3 (col 3) with h3 | h3 | h3
                                      · rcases fin3 (col 9) with h9 | h9 | h9
                                        · exact e26 (h9.trans h16.symm)
                                        · exact e20 (h8.trans h9.symm)
                                        · rcases fin3 (col 11) with h11 | h11 | h11
                                          · rcases fin3 (col 13) with h13 | h13 | h13
                                            · exact e12 (h3.trans h13.symm)
                                            · rcases fin3 (col 15) with h15 | h15 | h15
                                              · exact e29 (h11.trans h15.symm)
                                              · exact e35 (h13.trans h15.symm)
                                              · exact e25 (h9.trans h15.symm)
                                            · exact e34 (h13.trans h14.symm)
                                          · exact e21 (h8.trans h11.symm)
                                          · exact e30 (h11.trans h22.symm)
                                      · exact e11 (h3.trans h8.symm)
                                      · exact e13 (h3.trans h22.symm)
                                  · exact e22 (h8.trans h16.symm)
                                  · exact e36 (h14.trans h16.symm)
                                · exact e23 (h8.trans h17.symm)
                              · exact e32 (h12.trans h19.symm)
                            · exact e14 (h4.trans h5.symm)
                          · exact e10 (h2.trans h20.symm)
                          · exact e40 (h17.trans h20.symm)
                      · exact e33 (h12.trans h21.symm)
                    · exact e2 (h0.trans h7.symm)
                    · exact e18 (h7.trans h14.symm)
                · exact e9 (h2.trans h18.symm)
                · exact e31 (h12.trans h18.symm)
              · exact e3 (h0.trans h10.symm)
              · exact e27 (h10.trans h12.symm)
            · exact e7 (h2.trans h4.symm)
          · exact e1 (h0.trans h6.symm)
          · exact e17 (h6.trans h12.symm)
        · exact e0 (h0.trans h4.symm)
    · exact e6 (h1.trans h12.symm)
