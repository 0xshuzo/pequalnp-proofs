import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27368_aux

set_option maxHeartbeats 0 in
theorem core (col : ℕ → Fin 3) (a b c : Fin 3) (hc : ∀ x : Fin 3, x = a ∨ x = b ∨ x = c)
    (e0 : col 0 ≠ col 4)
    (e1 : col 0 ≠ col 5)
    (e2 : col 0 ≠ col 15)
    (e3 : col 0 ≠ col 23)
    (e4 : col 1 ≠ col 6)
    (e5 : col 1 ≠ col 7)
    (e6 : col 1 ≠ col 20)
    (e7 : col 1 ≠ col 28)
    (e8 : col 2 ≠ col 6)
    (e9 : col 2 ≠ col 11)
    (e10 : col 2 ≠ col 25)
    (e11 : col 2 ≠ col 28)
    (e12 : col 3 ≠ col 9)
    (e13 : col 3 ≠ col 13)
    (e14 : col 3 ≠ col 19)
    (e15 : col 3 ≠ col 24)
    (e16 : col 4 ≠ col 10)
    (e17 : col 4 ≠ col 26)
    (e18 : col 5 ≠ col 10)
    (e19 : col 5 ≠ col 11)
    (e20 : col 5 ≠ col 21)
    (e21 : col 6 ≠ col 8)
    (e22 : col 6 ≠ col 27)
    (e23 : col 7 ≠ col 22)
    (e24 : col 7 ≠ col 26)
    (e25 : col 8 ≠ col 9)
    (e26 : col 8 ≠ col 19)
    (e27 : col 8 ≠ col 20)
    (e28 : col 9 ≠ col 26)
    (e29 : col 10 ≠ col 16)
    (e30 : col 10 ≠ col 18)
    (e31 : col 11 ≠ col 12)
    (e32 : col 11 ≠ col 14)
    (e33 : col 11 ≠ col 15)
    (e34 : col 11 ≠ col 27)
    (e35 : col 12 ≠ col 14)
    (e36 : col 13 ≠ col 25)
    (e37 : col 13 ≠ col 29)
    (e38 : col 13 ≠ col 30)
    (e39 : col 15 ≠ col 25)
    (e40 : col 15 ≠ col 29)
    (e41 : col 16 ≠ col 17)
    (e42 : col 16 ≠ col 21)
    (e43 : col 16 ≠ col 22)
    (e44 : col 17 ≠ col 25)
    (e45 : col 17 ≠ col 28)
    (e46 : col 17 ≠ col 30)
    (e47 : col 18 ≠ col 22)
    (e48 : col 18 ≠ col 26)
    (e49 : col 19 ≠ col 27)
    (e50 : col 19 ≠ col 30)
    (e51 : col 20 ≠ col 26)
    (e52 : col 21 ≠ col 27)
    (e53 : col 21 ≠ col 30)
    (e54 : col 22 ≠ col 28)
    (e55 : col 23 ≠ col 26)
    (e56 : col 23 ≠ col 29)
    (e57 : col 24 ≠ col 26)
    (e58 : col 24 ≠ col 29)
    (h17 : col 17 = a) (h30 : col 30 = b) : False := by
  rcases hc (col 13) with h13 | h13 | h13
  · rcases hc (col 3) with h3 | h3 | h3
    · exact e13 (h3.trans h13.symm)
    · rcases hc (col 16) with h16 | h16 | h16
      · exact e41 (h16.trans h17.symm)
      · rcases hc (col 10) with h10 | h10 | h10
        · rcases hc (col 5) with h5 | h5 | h5
          · exact e18 (h5.trans h10.symm)
          · rcases hc (col 11) with h11 | h11 | h11
            · rcases hc (col 0) with h0 | h0 | h0
              · rcases hc (col 2) with h2 | h2 | h2
                · exact e9 (h2.trans h11.symm)
                · rcases hc (col 25) with h25 | h25 | h25
                  · exact e36 (h13.trans h25.symm)
                  · exact e10 (h2.trans h25.symm)
                  · rcases hc (col 15) with h15 | h15 | h15
                    · exact e2 (h0.trans h15.symm)
                    · rcases hc (col 28) with h28 | h28 | h28
                      · exact e45 (h17.trans h28.symm)
                      · exact e11 (h2.trans h28.symm)
                      · rcases hc (col 22) with h22 | h22 | h22
                        · rcases hc (col 29) with h29 | h29 | h29
                          · exact e37 (h13.trans h29.symm)
                          · exact e40 (h15.trans h29.symm)
                          · rcases hc (col 23) with h23 | h23 | h23
                            · exact e3 (h0.trans h23.symm)
                            · rcases hc (col 24) with h24 | h24 | h24
                              · rcases hc (col 26) with h26 | h26 | h26
                                · exact e57 (h24.trans h26.symm)
                                · exact e55 (h23.trans h26.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · exact e0 (h0.trans h4.symm)
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · exact e23 (h7.trans h22.symm)
                                    · rcases hc (col 1) with h1 | h1 | h1
                                      · rcases hc (col 6) with h6 | h6 | h6
                                        · exact e4 (h1.trans h6.symm)
                                        · exact e8 (h2.trans h6.symm)
                                        · rcases hc (col 27) with h27 | h27 | h27
                                          · exact e34 (h11.trans h27.symm)
                                          · rcases hc (col 9) with h9 | h9 | h9
                                            · rcases hc (col 8) with h8 | h8 | h8
                                              · exact e25 (h8.trans h9.symm)
                                              · rcases hc (col 20) with h20 | h20 | h20
                                                · exact e6 (h1.trans h20.symm)
                                                · exact e27 (h8.trans h20.symm)
                                                · exact e51 (h20.trans h26.symm)
                                              · exact e21 (h6.trans h8.symm)
                                            · exact e12 (h3.trans h9.symm)
                                            · exact e28 (h9.trans h26.symm)
                                          · exact e22 (h6.trans h27.symm)
                                      · exact e5 (h1.trans h7.symm)
                                      · exact e7 (h1.trans h28.symm)
                                    · exact e24 (h7.trans h26.symm)
                                  · exact e17 (h4.trans h26.symm)
                              · exact e15 (h3.trans h24.symm)
                              · exact e58 (h24.trans h29.symm)
                            · exact e56 (h23.trans h29.symm)
                        · exact e43 (h16.trans h22.symm)
                        · exact e54 (h22.trans h28.symm)
                    · exact e39 (h15.trans h25.symm)
                · rcases hc (col 25) with h25 | h25 | h25
                  · exact e36 (h13.trans h25.symm)
                  · rcases hc (col 15) with h15 | h15 | h15
                    · exact e2 (h0.trans h15.symm)
                    · exact e39 (h15.trans h25.symm)
                    · rcases hc (col 28) with h28 | h28 | h28
                      · exact e45 (h17.trans h28.symm)
                      · rcases hc (col 29) with h29 | h29 | h29
                        · exact e37 (h13.trans h29.symm)
                        · rcases hc (col 23) with h23 | h23 | h23
                          · exact e3 (h0.trans h23.symm)
                          · exact e56 (h23.trans h29.symm)
                          · rcases hc (col 26) with h26 | h26 | h26
                            · rcases hc (col 9) with h9 | h9 | h9
                              · exact e28 (h9.trans h26.symm)
                              · exact e12 (h3.trans h9.symm)
                              · rcases hc (col 24) with h24 | h24 | h24
                                · exact e57 (h24.trans h26.symm)
                                · exact e15 (h3.trans h24.symm)
                                · rcases hc (col 1) with h1 | h1 | h1
                                  · rcases hc (col 6) with h6 | h6 | h6
                                    · exact e4 (h1.trans h6.symm)
                                    · rcases hc (col 8) with h8 | h8 | h8
                                      · rcases hc (col 19) with h19 | h19 | h19
                                        · exact e26 (h8.trans h19.symm)
                                        · exact e14 (h3.trans h19.symm)
                                        · rcases hc (col 27) with h27 | h27 | h27
                                          · exact e34 (h11.trans h27.symm)
                                          · exact e22 (h6.trans h27.symm)
                                          · exact e49 (h19.trans h27.symm)
                                      · exact e21 (h6.trans h8.symm)
                                      · exact e25 (h8.trans h9.symm)
                                    · exact e8 (h2.trans h6.symm)
                                  · exact e7 (h1.trans h28.symm)
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · exact e24 (h7.trans h26.symm)
                                    · rcases hc (col 20) with h20 | h20 | h20
                                      · exact e51 (h20.trans h26.symm)
                                      · rcases hc (col 8) with h8 | h8 | h8
                                        · rcases hc (col 6) with h6 | h6 | h6
                                          · exact e21 (h6.trans h8.symm)
                                          · rcases hc (col 19) with h19 | h19 | h19
                                            · exact e26 (h8.trans h19.symm)
                                            · exact e14 (h3.trans h19.symm)
                                            · rcases hc (col 27) with h27 | h27 | h27
                                              · exact e34 (h11.trans h27.symm)
                                              · exact e22 (h6.trans h27.symm)
                                              · exact e49 (h19.trans h27.symm)
                                          · exact e4 (h1.trans h6.symm)
                                        · exact e27 (h8.trans h20.symm)
                                        · exact e25 (h8.trans h9.symm)
                                      · exact e6 (h1.trans h20.symm)
                                    · exact e5 (h1.trans h7.symm)
                            · rcases hc (col 4) with h4 | h4 | h4
                              · exact e0 (h0.trans h4.symm)
                              · exact e17 (h4.trans h26.symm)
                              · rcases hc (col 18) with h18 | h18 | h18
                                · exact e30 (h10.trans h18.symm)
                                · exact e48 (h18.trans h26.symm)
                                · rcases hc (col 22) with h22 | h22 | h22
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · exact e23 (h7.trans h22.symm)
                                    · exact e24 (h7.trans h26.symm)
                                    · rcases hc (col 1) with h1 | h1 | h1
                                      · rcases hc (col 6) with h6 | h6 | h6
                                        · exact e4 (h1.trans h6.symm)
                                        · rcases hc (col 27) with h27 | h27 | h27
                                          · exact e34 (h11.trans h27.symm)
                                          · exact e22 (h6.trans h27.symm)
                                          · rcases hc (col 19) with h19 | h19 | h19
                                            · rcases hc (col 8) with h8 | h8 | h8
                                              · exact e26 (h8.trans h19.symm)
                                              · exact e21 (h6.trans h8.symm)
                                              · rcases hc (col 20) with h20 | h20 | h20
                                                · exact e6 (h1.trans h20.symm)
                                                · exact e51 (h20.trans h26.symm)
                                                · exact e27 (h8.trans h20.symm)
                                            · exact e14 (h3.trans h19.symm)
                                            · exact e49 (h19.trans h27.symm)
                                        · exact e8 (h2.trans h6.symm)
                                      · exact e7 (h1.trans h28.symm)
                                      · exact e5 (h1.trans h7.symm)
                                  · exact e43 (h16.trans h22.symm)
                                  · exact e47 (h18.trans h22.symm)
                            · exact e55 (h23.trans h26.symm)
                        · exact e40 (h15.trans h29.symm)
                      · exact e11 (h2.trans h28.symm)
                  · exact e10 (h2.trans h25.symm)
              · exact e1 (h0.trans h5.symm)
              · rcases hc (col 15) with h15 | h15 | h15
                · exact e33 (h11.trans h15.symm)
                · rcases hc (col 25) with h25 | h25 | h25
                  · exact e36 (h13.trans h25.symm)
                  · exact e39 (h15.trans h25.symm)
                  · rcases hc (col 2) with h2 | h2 | h2
                    · exact e9 (h2.trans h11.symm)
                    · rcases hc (col 28) with h28 | h28 | h28
                      · exact e45 (h17.trans h28.symm)
                      · exact e11 (h2.trans h28.symm)
                      · rcases hc (col 22) with h22 | h22 | h22
                        · rcases hc (col 29) with h29 | h29 | h29
                          · exact e37 (h13.trans h29.symm)
                          · exact e40 (h15.trans h29.symm)
                          · rcases hc (col 4) with h4 | h4 | h4
                            · exact e16 (h4.trans h10.symm)
                            · rcases hc (col 24) with h24 | h24 | h24
                              · rcases hc (col 26) with h26 | h26 | h26
                                · exact e57 (h24.trans h26.symm)
                                · exact e17 (h4.trans h26.symm)
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · exact e23 (h7.trans h22.symm)
                                  · rcases hc (col 1) with h1 | h1 | h1
                                    · rcases hc (col 6) with h6 | h6 | h6
                                      · exact e4 (h1.trans h6.symm)
                                      · exact e8 (h2.trans h6.symm)
                                      · rcases hc (col 27) with h27 | h27 | h27
                                        · exact e34 (h11.trans h27.symm)
                                        · rcases hc (col 9) with h9 | h9 | h9
                                          · rcases hc (col 8) with h8 | h8 | h8
                                            · exact e25 (h8.trans h9.symm)
                                            · rcases hc (col 20) with h20 | h20 | h20
                                              · exact e6 (h1.trans h20.symm)
                                              · exact e27 (h8.trans h20.symm)
                                              · exact e51 (h20.trans h26.symm)
                                            · exact e21 (h6.trans h8.symm)
                                          · exact e12 (h3.trans h9.symm)
                                          · exact e28 (h9.trans h26.symm)
                                        · exact e22 (h6.trans h27.symm)
                                    · exact e5 (h1.trans h7.symm)
                                    · exact e7 (h1.trans h28.symm)
                                  · exact e24 (h7.trans h26.symm)
                              · exact e15 (h3.trans h24.symm)
                              · exact e58 (h24.trans h29.symm)
                            · exact e0 (h0.trans h4.symm)
                        · exact e43 (h16.trans h22.symm)
                        · exact e54 (h22.trans h28.symm)
                    · exact e10 (h2.trans h25.symm)
                · exact e2 (h0.trans h15.symm)
            · exact e19 (h5.trans h11.symm)
            · rcases hc (col 0) with h0 | h0 | h0
              · rcases hc (col 15) with h15 | h15 | h15
                · exact e2 (h0.trans h15.symm)
                · rcases hc (col 25) with h25 | h25 | h25
                  · exact e36 (h13.trans h25.symm)
                  · exact e39 (h15.trans h25.symm)
                  · rcases hc (col 29) with h29 | h29 | h29
                    · exact e37 (h13.trans h29.symm)
                    · exact e40 (h15.trans h29.symm)
                    · rcases hc (col 23) with h23 | h23 | h23
                      · exact e3 (h0.trans h23.symm)
                      · rcases hc (col 24) with h24 | h24 | h24
                        · rcases hc (col 26) with h26 | h26 | h26
                          · exact e57 (h24.trans h26.symm)
                          · exact e55 (h23.trans h26.symm)
                          · rcases hc (col 4) with h4 | h4 | h4
                            · exact e0 (h0.trans h4.symm)
                            · rcases hc (col 9) with h9 | h9 | h9
                              · rcases hc (col 18) with h18 | h18 | h18
                                · exact e30 (h10.trans h18.symm)
                                · rcases hc (col 2) with h2 | h2 | h2
                                  · rcases hc (col 6) with h6 | h6 | h6
                                    · exact e8 (h2.trans h6.symm)
                                    · rcases hc (col 8) with h8 | h8 | h8
                                      · exact e25 (h8.trans h9.symm)
                                      · exact e21 (h6.trans h8.symm)
                                      · rcases hc (col 19) with h19 | h19 | h19
                                        · rcases hc (col 27) with h27 | h27 | h27
                                          · exact e49 (h19.trans h27.symm)
                                          · exact e22 (h6.trans h27.symm)
                                          · exact e34 (h11.trans h27.symm)
                                        · exact e14 (h3.trans h19.symm)
                                        · exact e26 (h8.trans h19.symm)
                                    · rcases hc (col 8) with h8 | h8 | h8
                                      · exact e25 (h8.trans h9.symm)
                                      · rcases hc (col 20) with h20 | h20 | h20
                                        · rcases hc (col 1) with h1 | h1 | h1
                                          · exact e6 (h1.trans h20.symm)
                                          · rcases hc (col 28) with h28 | h28 | h28
                                            · exact e11 (h2.trans h28.symm)
                                            · exact e7 (h1.trans h28.symm)
                                            · rcases hc (col 22) with h22 | h22 | h22
                                              · rcases hc (col 7) with h7 | h7 | h7
                                                · exact e23 (h7.trans h22.symm)
                                                · exact e5 (h1.trans h7.symm)
                                                · exact e24 (h7.trans h26.symm)
                                              · exact e43 (h16.trans h22.symm)
                                              · exact e54 (h22.trans h28.symm)
                                          · exact e4 (h1.trans h6.symm)
                                        · exact e27 (h8.trans h20.symm)
                                        · exact e51 (h20.trans h26.symm)
                                      · exact e21 (h6.trans h8.symm)
                                  · rcases hc (col 28) with h28 | h28 | h28
                                    · exact e45 (h17.trans h28.symm)
                                    · exact e11 (h2.trans h28.symm)
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · rcases hc (col 7) with h7 | h7 | h7
                                        · exact e23 (h7.trans h22.symm)
                                        · rcases hc (col 1) with h1 | h1 | h1
                                          · rcases hc (col 6) with h6 | h6 | h6
                                            · exact e4 (h1.trans h6.symm)
                                            · exact e8 (h2.trans h6.symm)
                                            · rcases hc (col 8) with h8 | h8 | h8
                                              · exact e25 (h8.trans h9.symm)
                                              · rcases hc (col 20) with h20 | h20 | h20
                                                · exact e6 (h1.trans h20.symm)
                                                · exact e27 (h8.trans h20.symm)
                                                · exact e51 (h20.trans h26.symm)
                                              · exact e21 (h6.trans h8.symm)
                                          · exact e5 (h1.trans h7.symm)
                                          · exact e7 (h1.trans h28.symm)
                                        · exact e24 (h7.trans h26.symm)
                                      · exact e43 (h16.trans h22.symm)
                                      · exact e54 (h22.trans h28.symm)
                                  · exact e9 (h2.trans h11.symm)
                                · exact e48 (h18.trans h26.symm)
                              · exact e12 (h3.trans h9.symm)
                              · exact e28 (h9.trans h26.symm)
                            · exact e17 (h4.trans h26.symm)
                        · exact e15 (h3.trans h24.symm)
                        · exact e58 (h24.trans h29.symm)
                      · exact e56 (h23.trans h29.symm)
                · exact e33 (h11.trans h15.symm)
              · exact e1 (h0.trans h5.symm)
              · rcases hc (col 4) with h4 | h4 | h4
                · exact e16 (h4.trans h10.symm)
                · rcases hc (col 26) with h26 | h26 | h26
                  · rcases hc (col 9) with h9 | h9 | h9
                    · exact e28 (h9.trans h26.symm)
                    · exact e12 (h3.trans h9.symm)
                    · rcases hc (col 23) with h23 | h23 | h23
                      · exact e55 (h23.trans h26.symm)
                      · rcases hc (col 29) with h29 | h29 | h29
                        · exact e37 (h13.trans h29.symm)
                        · exact e56 (h23.trans h29.symm)
                        · rcases hc (col 24) with h24 | h24 | h24
                          · exact e57 (h24.trans h26.symm)
                          · exact e15 (h3.trans h24.symm)
                          · exact e58 (h24.trans h29.symm)
                      · exact e3 (h0.trans h23.symm)
                  · exact e17 (h4.trans h26.symm)
                  · rcases hc (col 9) with h9 | h9 | h9
                    · rcases hc (col 18) with h18 | h18 | h18
                      · exact e30 (h10.trans h18.symm)
                      · rcases hc (col 24) with h24 | h24 | h24
                        · rcases hc (col 2) with h2 | h2 | h2
                          · rcases hc (col 6) with h6 | h6 | h6
                            · exact e8 (h2.trans h6.symm)
                            · rcases hc (col 8) with h8 | h8 | h8
                              · exact e25 (h8.trans h9.symm)
                              · exact e21 (h6.trans h8.symm)
                              · rcases hc (col 19) with h19 | h19 | h19
                                · rcases hc (col 27) with h27 | h27 | h27
                                  · exact e49 (h19.trans h27.symm)
                                  · exact e22 (h6.trans h27.symm)
                                  · exact e34 (h11.trans h27.symm)
                                · exact e14 (h3.trans h19.symm)
                                · exact e26 (h8.trans h19.symm)
                            · rcases hc (col 8) with h8 | h8 | h8
                              · exact e25 (h8.trans h9.symm)
                              · rcases hc (col 20) with h20 | h20 | h20
                                · rcases hc (col 1) with h1 | h1 | h1
                                  · exact e6 (h1.trans h20.symm)
                                  · rcases hc (col 28) with h28 | h28 | h28
                                    · exact e11 (h2.trans h28.symm)
                                    · exact e7 (h1.trans h28.symm)
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · rcases hc (col 7) with h7 | h7 | h7
                                        · exact e23 (h7.trans h22.symm)
                                        · exact e5 (h1.trans h7.symm)
                                        · exact e24 (h7.trans h26.symm)
                                      · exact e43 (h16.trans h22.symm)
                                      · exact e54 (h22.trans h28.symm)
                                  · exact e4 (h1.trans h6.symm)
                                · exact e27 (h8.trans h20.symm)
                                · exact e51 (h20.trans h26.symm)
                              · exact e21 (h6.trans h8.symm)
                          · rcases hc (col 25) with h25 | h25 | h25
                            · exact e36 (h13.trans h25.symm)
                            · exact e10 (h2.trans h25.symm)
                            · rcases hc (col 28) with h28 | h28 | h28
                              · exact e45 (h17.trans h28.symm)
                              · exact e11 (h2.trans h28.symm)
                              · rcases hc (col 22) with h22 | h22 | h22
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · exact e23 (h7.trans h22.symm)
                                  · rcases hc (col 1) with h1 | h1 | h1
                                    · rcases hc (col 6) with h6 | h6 | h6
                                      · exact e4 (h1.trans h6.symm)
                                      · exact e8 (h2.trans h6.symm)
                                      · rcases hc (col 8) with h8 | h8 | h8
                                        · exact e25 (h8.trans h9.symm)
                                        · rcases hc (col 20) with h20 | h20 | h20
                                          · exact e6 (h1.trans h20.symm)
                                          · exact e27 (h8.trans h20.symm)
                                          · exact e51 (h20.trans h26.symm)
                                        · exact e21 (h6.trans h8.symm)
                                    · exact e5 (h1.trans h7.symm)
                                    · exact e7 (h1.trans h28.symm)
                                  · exact e24 (h7.trans h26.symm)
                                · exact e43 (h16.trans h22.symm)
                                · exact e54 (h22.trans h28.symm)
                          · exact e9 (h2.trans h11.symm)
                        · exact e15 (h3.trans h24.symm)
                        · exact e57 (h24.trans h26.symm)
                      · exact e48 (h18.trans h26.symm)
                    · exact e12 (h3.trans h9.symm)
                    · exact e28 (h9.trans h26.symm)
                · exact e0 (h0.trans h4.symm)
          · rcases hc (col 21) with h21 | h21 | h21
            · rcases hc (col 11) with h11 | h11 | h11
              · rcases hc (col 0) with h0 | h0 | h0
                · rcases hc (col 2) with h2 | h2 | h2
                  · exact e9 (h2.trans h11.symm)
                  · rcases hc (col 25) with h25 | h25 | h25
                    · exact e36 (h13.trans h25.symm)
                    · exact e10 (h2.trans h25.symm)
                    · rcases hc (col 15) with h15 | h15 | h15
                      · exact e2 (h0.trans h15.symm)
                      · rcases hc (col 28) with h28 | h28 | h28
                        · exact e45 (h17.trans h28.symm)
                        · exact e11 (h2.trans h28.symm)
                        · rcases hc (col 22) with h22 | h22 | h22
                          · rcases hc (col 29) with h29 | h29 | h29
                            · exact e37 (h13.trans h29.symm)
                            · exact e40 (h15.trans h29.symm)
                            · rcases hc (col 23) with h23 | h23 | h23
                              · exact e3 (h0.trans h23.symm)
                              · rcases hc (col 24) with h24 | h24 | h24
                                · rcases hc (col 26) with h26 | h26 | h26
                                  · exact e57 (h24.trans h26.symm)
                                  · exact e55 (h23.trans h26.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · exact e0 (h0.trans h4.symm)
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · exact e23 (h7.trans h22.symm)
                                      · rcases hc (col 1) with h1 | h1 | h1
                                        · rcases hc (col 6) with h6 | h6 | h6
                                          · exact e4 (h1.trans h6.symm)
                                          · exact e8 (h2.trans h6.symm)
                                          · rcases hc (col 27) with h27 | h27 | h27
                                            · exact e34 (h11.trans h27.symm)
                                            · rcases hc (col 9) with h9 | h9 | h9
                                              · rcases hc (col 8) with h8 | h8 | h8
                                                · exact e25 (h8.trans h9.symm)
                                                · rcases hc (col 20) with h20 | h20 | h20
                                                  · exact e6 (h1.trans h20.symm)
                                                  · exact e27 (h8.trans h20.symm)
                                                  · exact e51 (h20.trans h26.symm)
                                                · exact e21 (h6.trans h8.symm)
                                              · exact e12 (h3.trans h9.symm)
                                              · exact e28 (h9.trans h26.symm)
                                            · exact e22 (h6.trans h27.symm)
                                        · exact e5 (h1.trans h7.symm)
                                        · exact e7 (h1.trans h28.symm)
                                      · exact e24 (h7.trans h26.symm)
                                    · exact e17 (h4.trans h26.symm)
                                · exact e15 (h3.trans h24.symm)
                                · exact e58 (h24.trans h29.symm)
                              · exact e56 (h23.trans h29.symm)
                          · exact e43 (h16.trans h22.symm)
                          · exact e54 (h22.trans h28.symm)
                      · exact e39 (h15.trans h25.symm)
                  · rcases hc (col 25) with h25 | h25 | h25
                    · exact e36 (h13.trans h25.symm)
                    · rcases hc (col 15) with h15 | h15 | h15
                      · exact e2 (h0.trans h15.symm)
                      · exact e39 (h15.trans h25.symm)
                      · rcases hc (col 28) with h28 | h28 | h28
                        · exact e45 (h17.trans h28.symm)
                        · rcases hc (col 29) with h29 | h29 | h29
                          · exact e37 (h13.trans h29.symm)
                          · rcases hc (col 23) with h23 | h23 | h23
                            · exact e3 (h0.trans h23.symm)
                            · exact e56 (h23.trans h29.symm)
                            · rcases hc (col 26) with h26 | h26 | h26
                              · rcases hc (col 9) with h9 | h9 | h9
                                · exact e28 (h9.trans h26.symm)
                                · exact e12 (h3.trans h9.symm)
                                · rcases hc (col 24) with h24 | h24 | h24
                                  · exact e57 (h24.trans h26.symm)
                                  · exact e15 (h3.trans h24.symm)
                                  · rcases hc (col 1) with h1 | h1 | h1
                                    · rcases hc (col 6) with h6 | h6 | h6
                                      · exact e4 (h1.trans h6.symm)
                                      · rcases hc (col 8) with h8 | h8 | h8
                                        · rcases hc (col 19) with h19 | h19 | h19
                                          · exact e26 (h8.trans h19.symm)
                                          · exact e14 (h3.trans h19.symm)
                                          · rcases hc (col 27) with h27 | h27 | h27
                                            · exact e34 (h11.trans h27.symm)
                                            · exact e22 (h6.trans h27.symm)
                                            · exact e49 (h19.trans h27.symm)
                                        · exact e21 (h6.trans h8.symm)
                                        · exact e25 (h8.trans h9.symm)
                                      · exact e8 (h2.trans h6.symm)
                                    · exact e7 (h1.trans h28.symm)
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · exact e24 (h7.trans h26.symm)
                                      · rcases hc (col 20) with h20 | h20 | h20
                                        · exact e51 (h20.trans h26.symm)
                                        · rcases hc (col 8) with h8 | h8 | h8
                                          · rcases hc (col 6) with h6 | h6 | h6
                                            · exact e21 (h6.trans h8.symm)
                                            · rcases hc (col 19) with h19 | h19 | h19
                                              · exact e26 (h8.trans h19.symm)
                                              · exact e14 (h3.trans h19.symm)
                                              · rcases hc (col 27) with h27 | h27 | h27
                                                · exact e34 (h11.trans h27.symm)
                                                · exact e22 (h6.trans h27.symm)
                                                · exact e49 (h19.trans h27.symm)
                                            · exact e4 (h1.trans h6.symm)
                                          · exact e27 (h8.trans h20.symm)
                                          · exact e25 (h8.trans h9.symm)
                                        · exact e6 (h1.trans h20.symm)
                                      · exact e5 (h1.trans h7.symm)
                              · rcases hc (col 4) with h4 | h4 | h4
                                · exact e0 (h0.trans h4.symm)
                                · exact e17 (h4.trans h26.symm)
                                · rcases hc (col 18) with h18 | h18 | h18
                                  · exact e30 (h10.trans h18.symm)
                                  · exact e48 (h18.trans h26.symm)
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · exact e23 (h7.trans h22.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · rcases hc (col 1) with h1 | h1 | h1
                                        · rcases hc (col 6) with h6 | h6 | h6
                                          · exact e4 (h1.trans h6.symm)
                                          · rcases hc (col 27) with h27 | h27 | h27
                                            · exact e34 (h11.trans h27.symm)
                                            · exact e22 (h6.trans h27.symm)
                                            · rcases hc (col 19) with h19 | h19 | h19
                                              · rcases hc (col 8) with h8 | h8 | h8
                                                · exact e26 (h8.trans h19.symm)
                                                · exact e21 (h6.trans h8.symm)
                                                · rcases hc (col 20) with h20 | h20 | h20
                                                  · exact e6 (h1.trans h20.symm)
                                                  · exact e51 (h20.trans h26.symm)
                                                  · exact e27 (h8.trans h20.symm)
                                              · exact e14 (h3.trans h19.symm)
                                              · exact e49 (h19.trans h27.symm)
                                          · exact e8 (h2.trans h6.symm)
                                        · exact e7 (h1.trans h28.symm)
                                        · exact e5 (h1.trans h7.symm)
                                    · exact e43 (h16.trans h22.symm)
                                    · exact e47 (h18.trans h22.symm)
                              · exact e55 (h23.trans h26.symm)
                          · exact e40 (h15.trans h29.symm)
                        · exact e11 (h2.trans h28.symm)
                    · exact e10 (h2.trans h25.symm)
                · rcases hc (col 15) with h15 | h15 | h15
                  · exact e33 (h11.trans h15.symm)
                  · exact e2 (h0.trans h15.symm)
                  · rcases hc (col 25) with h25 | h25 | h25
                    · exact e36 (h13.trans h25.symm)
                    · rcases hc (col 2) with h2 | h2 | h2
                      · exact e9 (h2.trans h11.symm)
                      · exact e10 (h2.trans h25.symm)
                      · rcases hc (col 28) with h28 | h28 | h28
                        · exact e45 (h17.trans h28.symm)
                        · rcases hc (col 29) with h29 | h29 | h29
                          · exact e37 (h13.trans h29.symm)
                          · rcases hc (col 4) with h4 | h4 | h4
                            · exact e16 (h4.trans h10.symm)
                            · exact e0 (h0.trans h4.symm)
                            · rcases hc (col 26) with h26 | h26 | h26
                              · rcases hc (col 9) with h9 | h9 | h9
                                · exact e28 (h9.trans h26.symm)
                                · exact e12 (h3.trans h9.symm)
                                · rcases hc (col 23) with h23 | h23 | h23
                                  · exact e55 (h23.trans h26.symm)
                                  · exact e3 (h0.trans h23.symm)
                                  · rcases hc (col 24) with h24 | h24 | h24
                                    · exact e57 (h24.trans h26.symm)
                                    · exact e15 (h3.trans h24.symm)
                                    · rcases hc (col 1) with h1 | h1 | h1
                                      · rcases hc (col 6) with h6 | h6 | h6
                                        · exact e4 (h1.trans h6.symm)
                                        · rcases hc (col 8) with h8 | h8 | h8
                                          · rcases hc (col 19) with h19 | h19 | h19
                                            · exact e26 (h8.trans h19.symm)
                                            · exact e14 (h3.trans h19.symm)
                                            · rcases hc (col 27) with h27 | h27 | h27
                                              · exact e34 (h11.trans h27.symm)
                                              · exact e22 (h6.trans h27.symm)
                                              · exact e49 (h19.trans h27.symm)
                                          · exact e21 (h6.trans h8.symm)
                                          · exact e25 (h8.trans h9.symm)
                                        · exact e8 (h2.trans h6.symm)
                                      · exact e7 (h1.trans h28.symm)
                                      · rcases hc (col 7) with h7 | h7 | h7
                                        · exact e24 (h7.trans h26.symm)
                                        · rcases hc (col 20) with h20 | h20 | h20
                                          · exact e51 (h20.trans h26.symm)
                                          · rcases hc (col 8) with h8 | h8 | h8
                                            · rcases hc (col 6) with h6 | h6 | h6
                                              · exact e21 (h6.trans h8.symm)
                                              · rcases hc (col 19) with h19 | h19 | h19
                                                · exact e26 (h8.trans h19.symm)
                                                · exact e14 (h3.trans h19.symm)
                                                · rcases hc (col 27) with h27 | h27 | h27
                                                  · exact e34 (h11.trans h27.symm)
                                                  · exact e22 (h6.trans h27.symm)
                                                  · exact e49 (h19.trans h27.symm)
                                              · exact e4 (h1.trans h6.symm)
                                            · exact e27 (h8.trans h20.symm)
                                            · exact e25 (h8.trans h9.symm)
                                          · exact e6 (h1.trans h20.symm)
                                        · exact e5 (h1.trans h7.symm)
                              · rcases hc (col 18) with h18 | h18 | h18
                                · exact e30 (h10.trans h18.symm)
                                · exact e48 (h18.trans h26.symm)
                                · rcases hc (col 22) with h22 | h22 | h22
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · exact e23 (h7.trans h22.symm)
                                    · exact e24 (h7.trans h26.symm)
                                    · rcases hc (col 1) with h1 | h1 | h1
                                      · rcases hc (col 6) with h6 | h6 | h6
                                        · exact e4 (h1.trans h6.symm)
                                        · rcases hc (col 27) with h27 | h27 | h27
                                          · exact e34 (h11.trans h27.symm)
                                          · exact e22 (h6.trans h27.symm)
                                          · rcases hc (col 19) with h19 | h19 | h19
                                            · rcases hc (col 8) with h8 | h8 | h8
                                              · exact e26 (h8.trans h19.symm)
                                              · exact e21 (h6.trans h8.symm)
                                              · rcases hc (col 20) with h20 | h20 | h20
                                                · exact e6 (h1.trans h20.symm)
                                                · exact e51 (h20.trans h26.symm)
                                                · exact e27 (h8.trans h20.symm)
                                            · exact e14 (h3.trans h19.symm)
                                            · exact e49 (h19.trans h27.symm)
                                        · exact e8 (h2.trans h6.symm)
                                      · exact e7 (h1.trans h28.symm)
                                      · exact e5 (h1.trans h7.symm)
                                  · exact e43 (h16.trans h22.symm)
                                  · exact e47 (h18.trans h22.symm)
                              · exact e17 (h4.trans h26.symm)
                          · exact e40 (h15.trans h29.symm)
                        · exact e11 (h2.trans h28.symm)
                    · exact e39 (h15.trans h25.symm)
                · exact e1 (h0.trans h5.symm)
              · rcases hc (col 27) with h27 | h27 | h27
                · exact e52 (h21.trans h27.symm)
                · exact e34 (h11.trans h27.symm)
                · rcases hc (col 19) with h19 | h19 | h19
                  · rcases hc (col 0) with h0 | h0 | h0
                    · rcases hc (col 15) with h15 | h15 | h15
                      · exact e2 (h0.trans h15.symm)
                      · exact e33 (h11.trans h15.symm)
                      · rcases hc (col 25) with h25 | h25 | h25
                        · exact e36 (h13.trans h25.symm)
                        · rcases hc (col 29) with h29 | h29 | h29
                          · exact e37 (h13.trans h29.symm)
                          · rcases hc (col 23) with h23 | h23 | h23
                            · exact e3 (h0.trans h23.symm)
                            · exact e56 (h23.trans h29.symm)
                            · rcases hc (col 26) with h26 | h26 | h26
                              · rcases hc (col 9) with h9 | h9 | h9
                                · exact e28 (h9.trans h26.symm)
                                · exact e12 (h3.trans h9.symm)
                                · rcases hc (col 8) with h8 | h8 | h8
                                  · exact e26 (h8.trans h19.symm)
                                  · rcases hc (col 6) with h6 | h6 | h6
                                    · rcases hc (col 2) with h2 | h2 | h2
                                      · exact e8 (h2.trans h6.symm)
                                      · exact e9 (h2.trans h11.symm)
                                      · rcases hc (col 28) with h28 | h28 | h28
                                        · exact e45 (h17.trans h28.symm)
                                        · rcases hc (col 1) with h1 | h1 | h1
                                          · exact e4 (h1.trans h6.symm)
                                          · exact e7 (h1.trans h28.symm)
                                          · rcases hc (col 20) with h20 | h20 | h20
                                            · exact e51 (h20.trans h26.symm)
                                            · exact e27 (h8.trans h20.symm)
                                            · exact e6 (h1.trans h20.symm)
                                        · exact e11 (h2.trans h28.symm)
                                    · exact e21 (h6.trans h8.symm)
                                    · exact e22 (h6.trans h27.symm)
                                  · exact e25 (h8.trans h9.symm)
                              · rcases hc (col 4) with h4 | h4 | h4
                                · exact e0 (h0.trans h4.symm)
                                · exact e17 (h4.trans h26.symm)
                                · rcases hc (col 18) with h18 | h18 | h18
                                  · exact e30 (h10.trans h18.symm)
                                  · exact e48 (h18.trans h26.symm)
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · exact e23 (h7.trans h22.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · rcases hc (col 1) with h1 | h1 | h1
                                        · rcases hc (col 6) with h6 | h6 | h6
                                          · exact e4 (h1.trans h6.symm)
                                          · rcases hc (col 8) with h8 | h8 | h8
                                            · exact e26 (h8.trans h19.symm)
                                            · exact e21 (h6.trans h8.symm)
                                            · rcases hc (col 20) with h20 | h20 | h20
                                              · exact e6 (h1.trans h20.symm)
                                              · exact e51 (h20.trans h26.symm)
                                              · exact e27 (h8.trans h20.symm)
                                          · exact e22 (h6.trans h27.symm)
                                        · rcases hc (col 6) with h6 | h6 | h6
                                          · rcases hc (col 2) with h2 | h2 | h2
                                            · exact e8 (h2.trans h6.symm)
                                            · exact e9 (h2.trans h11.symm)
                                            · rcases hc (col 28) with h28 | h28 | h28
                                              · exact e45 (h17.trans h28.symm)
                                              · exact e7 (h1.trans h28.symm)
                                              · exact e11 (h2.trans h28.symm)
                                          · exact e4 (h1.trans h6.symm)
                                          · exact e22 (h6.trans h27.symm)
                                        · exact e5 (h1.trans h7.symm)
                                    · exact e43 (h16.trans h22.symm)
                                    · exact e47 (h18.trans h22.symm)
                              · exact e55 (h23.trans h26.symm)
                          · exact e40 (h15.trans h29.symm)
                        · exact e39 (h15.trans h25.symm)
                    · rcases hc (col 4) with h4 | h4 | h4
                      · exact e16 (h4.trans h10.symm)
                      · exact e0 (h0.trans h4.symm)
                      · rcases hc (col 26) with h26 | h26 | h26
                        · rcases hc (col 9) with h9 | h9 | h9
                          · exact e28 (h9.trans h26.symm)
                          · exact e12 (h3.trans h9.symm)
                          · rcases hc (col 8) with h8 | h8 | h8
                            · exact e26 (h8.trans h19.symm)
                            · rcases hc (col 6) with h6 | h6 | h6
                              · rcases hc (col 2) with h2 | h2 | h2
                                · exact e8 (h2.trans h6.symm)
                                · exact e9 (h2.trans h11.symm)
                                · rcases hc (col 25) with h25 | h25 | h25
                                  · exact e36 (h13.trans h25.symm)
                                  · rcases hc (col 28) with h28 | h28 | h28
                                    · exact e45 (h17.trans h28.symm)
                                    · rcases hc (col 1) with h1 | h1 | h1
                                      · exact e4 (h1.trans h6.symm)
                                      · exact e7 (h1.trans h28.symm)
                                      · rcases hc (col 20) with h20 | h20 | h20
                                        · exact e51 (h20.trans h26.symm)
                                        · exact e27 (h8.trans h20.symm)
                                        · exact e6 (h1.trans h20.symm)
                                    · exact e11 (h2.trans h28.symm)
                                  · exact e10 (h2.trans h25.symm)
                              · exact e21 (h6.trans h8.symm)
                              · exact e22 (h6.trans h27.symm)
                            · exact e25 (h8.trans h9.symm)
                        · rcases hc (col 18) with h18 | h18 | h18
                          · exact e30 (h10.trans h18.symm)
                          · exact e48 (h18.trans h26.symm)
                          · rcases hc (col 22) with h22 | h22 | h22
                            · rcases hc (col 7) with h7 | h7 | h7
                              · exact e23 (h7.trans h22.symm)
                              · exact e24 (h7.trans h26.symm)
                              · rcases hc (col 1) with h1 | h1 | h1
                                · rcases hc (col 6) with h6 | h6 | h6
                                  · exact e4 (h1.trans h6.symm)
                                  · rcases hc (col 8) with h8 | h8 | h8
                                    · exact e26 (h8.trans h19.symm)
                                    · exact e21 (h6.trans h8.symm)
                                    · rcases hc (col 20) with h20 | h20 | h20
                                      · exact e6 (h1.trans h20.symm)
                                      · exact e51 (h20.trans h26.symm)
                                      · exact e27 (h8.trans h20.symm)
                                  · exact e22 (h6.trans h27.symm)
                                · rcases hc (col 6) with h6 | h6 | h6
                                  · rcases hc (col 2) with h2 | h2 | h2
                                    · exact e8 (h2.trans h6.symm)
                                    · exact e9 (h2.trans h11.symm)
                                    · rcases hc (col 28) with h28 | h28 | h28
                                      · exact e45 (h17.trans h28.symm)
                                      · exact e7 (h1.trans h28.symm)
                                      · exact e11 (h2.trans h28.symm)
                                  · exact e4 (h1.trans h6.symm)
                                  · exact e22 (h6.trans h27.symm)
                                · exact e5 (h1.trans h7.symm)
                            · exact e43 (h16.trans h22.symm)
                            · exact e47 (h18.trans h22.symm)
                        · exact e17 (h4.trans h26.symm)
                    · exact e1 (h0.trans h5.symm)
                  · exact e14 (h3.trans h19.symm)
                  · exact e49 (h19.trans h27.symm)
              · exact e19 (h5.trans h11.symm)
            · exact e42 (h16.trans h21.symm)
            · exact e20 (h5.trans h21.symm)
        · exact e29 (h10.trans h16.symm)
        · rcases hc (col 5) with h5 | h5 | h5
          · rcases hc (col 21) with h21 | h21 | h21
            · exact e20 (h5.trans h21.symm)
            · exact e42 (h16.trans h21.symm)
            · rcases hc (col 11) with h11 | h11 | h11
              · exact e19 (h5.trans h11.symm)
              · rcases hc (col 27) with h27 | h27 | h27
                · rcases hc (col 19) with h19 | h19 | h19
                  · exact e49 (h19.trans h27.symm)
                  · exact e14 (h3.trans h19.symm)
                  · rcases hc (col 0) with h0 | h0 | h0
                    · exact e1 (h0.trans h5.symm)
                    · rcases hc (col 4) with h4 | h4 | h4
                      · rcases hc (col 26) with h26 | h26 | h26
                        · exact e17 (h4.trans h26.symm)
                        · rcases hc (col 18) with h18 | h18 | h18
                          · rcases hc (col 22) with h22 | h22 | h22
                            · exact e47 (h18.trans h22.symm)
                            · exact e43 (h16.trans h22.symm)
                            · rcases hc (col 28) with h28 | h28 | h28
                              · exact e45 (h17.trans h28.symm)
                              · rcases hc (col 7) with h7 | h7 | h7
                                · rcases hc (col 1) with h1 | h1 | h1
                                  · exact e5 (h1.trans h7.symm)
                                  · exact e7 (h1.trans h28.symm)
                                  · rcases hc (col 6) with h6 | h6 | h6
                                    · exact e22 (h6.trans h27.symm)
                                    · rcases hc (col 8) with h8 | h8 | h8
                                      · rcases hc (col 20) with h20 | h20 | h20
                                        · exact e27 (h8.trans h20.symm)
                                        · exact e51 (h20.trans h26.symm)
                                        · exact e6 (h1.trans h20.symm)
                                      · exact e21 (h6.trans h8.symm)
                                      · exact e26 (h8.trans h19.symm)
                                    · exact e4 (h1.trans h6.symm)
                                · exact e24 (h7.trans h26.symm)
                                · exact e23 (h7.trans h22.symm)
                              · exact e54 (h22.trans h28.symm)
                          · exact e48 (h18.trans h26.symm)
                          · exact e30 (h10.trans h18.symm)
                        · rcases hc (col 9) with h9 | h9 | h9
                          · rcases hc (col 8) with h8 | h8 | h8
                            · exact e25 (h8.trans h9.symm)
                            · rcases hc (col 6) with h6 | h6 | h6
                              · exact e22 (h6.trans h27.symm)
                              · exact e21 (h6.trans h8.symm)
                              · rcases hc (col 2) with h2 | h2 | h2
                                · rcases hc (col 20) with h20 | h20 | h20
                                  · rcases hc (col 1) with h1 | h1 | h1
                                    · exact e6 (h1.trans h20.symm)
                                    · rcases hc (col 28) with h28 | h28 | h28
                                      · exact e11 (h2.trans h28.symm)
                                      · exact e7 (h1.trans h28.symm)
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · rcases hc (col 7) with h7 | h7 | h7
                                          · exact e23 (h7.trans h22.symm)
                                          · exact e5 (h1.trans h7.symm)
                                          · exact e24 (h7.trans h26.symm)
                                        · exact e43 (h16.trans h22.symm)
                                        · exact e54 (h22.trans h28.symm)
                                    · exact e4 (h1.trans h6.symm)
                                  · exact e27 (h8.trans h20.symm)
                                  · exact e51 (h20.trans h26.symm)
                                · exact e9 (h2.trans h11.symm)
                                · exact e8 (h2.trans h6.symm)
                            · exact e26 (h8.trans h19.symm)
                          · exact e12 (h3.trans h9.symm)
                          · exact e28 (h9.trans h26.symm)
                      · exact e0 (h0.trans h4.symm)
                      · exact e16 (h4.trans h10.symm)
                    · rcases hc (col 15) with h15 | h15 | h15
                      · rcases hc (col 2) with h2 | h2 | h2
                        · rcases hc (col 6) with h6 | h6 | h6
                          · exact e8 (h2.trans h6.symm)
                          · rcases hc (col 8) with h8 | h8 | h8
                            · rcases hc (col 9) with h9 | h9 | h9
                              · exact e25 (h8.trans h9.symm)
                              · exact e12 (h3.trans h9.symm)
                              · rcases hc (col 26) with h26 | h26 | h26
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · exact e17 (h4.trans h26.symm)
                                  · rcases hc (col 18) with h18 | h18 | h18
                                    · exact e48 (h18.trans h26.symm)
                                    · rcases hc (col 23) with h23 | h23 | h23
                                      · exact e55 (h23.trans h26.symm)
                                      · rcases hc (col 29) with h29 | h29 | h29
                                        · exact e37 (h13.trans h29.symm)
                                        · exact e56 (h23.trans h29.symm)
                                        · rcases hc (col 24) with h24 | h24 | h24
                                          · exact e57 (h24.trans h26.symm)
                                          · exact e15 (h3.trans h24.symm)
                                          · exact e58 (h24.trans h29.symm)
                                      · exact e3 (h0.trans h23.symm)
                                    · exact e30 (h10.trans h18.symm)
                                  · exact e0 (h0.trans h4.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · rcases hc (col 18) with h18 | h18 | h18
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · exact e47 (h18.trans h22.symm)
                                      · exact e43 (h16.trans h22.symm)
                                      · rcases hc (col 28) with h28 | h28 | h28
                                        · exact e11 (h2.trans h28.symm)
                                        · rcases hc (col 7) with h7 | h7 | h7
                                          · rcases hc (col 1) with h1 | h1 | h1
                                            · exact e5 (h1.trans h7.symm)
                                            · exact e4 (h1.trans h6.symm)
                                            · rcases hc (col 20) with h20 | h20 | h20
                                              · exact e27 (h8.trans h20.symm)
                                              · exact e51 (h20.trans h26.symm)
                                              · exact e6 (h1.trans h20.symm)
                                          · exact e24 (h7.trans h26.symm)
                                          · exact e23 (h7.trans h22.symm)
                                        · exact e54 (h22.trans h28.symm)
                                    · exact e48 (h18.trans h26.symm)
                                    · exact e30 (h10.trans h18.symm)
                                  · exact e17 (h4.trans h26.symm)
                                  · exact e0 (h0.trans h4.symm)
                                · exact e28 (h9.trans h26.symm)
                            · exact e21 (h6.trans h8.symm)
                            · exact e26 (h8.trans h19.symm)
                          · rcases hc (col 1) with h1 | h1 | h1
                            · rcases hc (col 8) with h8 | h8 | h8
                              · rcases hc (col 9) with h9 | h9 | h9
                                · exact e25 (h8.trans h9.symm)
                                · exact e12 (h3.trans h9.symm)
                                · rcases hc (col 26) with h26 | h26 | h26
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · exact e17 (h4.trans h26.symm)
                                    · rcases hc (col 18) with h18 | h18 | h18
                                      · exact e48 (h18.trans h26.symm)
                                      · rcases hc (col 23) with h23 | h23 | h23
                                        · exact e55 (h23.trans h26.symm)
                                        · rcases hc (col 29) with h29 | h29 | h29
                                          · exact e37 (h13.trans h29.symm)
                                          · exact e56 (h23.trans h29.symm)
                                          · rcases hc (col 24) with h24 | h24 | h24
                                            · exact e57 (h24.trans h26.symm)
                                            · exact e15 (h3.trans h24.symm)
                                            · exact e58 (h24.trans h29.symm)
                                        · exact e3 (h0.trans h23.symm)
                                      · exact e30 (h10.trans h18.symm)
                                    · exact e0 (h0.trans h4.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · exact e5 (h1.trans h7.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e47 (h18.trans h22.symm)
                                          · exact e48 (h18.trans h26.symm)
                                          · exact e30 (h10.trans h18.symm)
                                        · exact e43 (h16.trans h22.symm)
                                        · exact e23 (h7.trans h22.symm)
                                    · exact e17 (h4.trans h26.symm)
                                    · exact e0 (h0.trans h4.symm)
                                  · exact e28 (h9.trans h26.symm)
                              · rcases hc (col 20) with h20 | h20 | h20
                                · exact e6 (h1.trans h20.symm)
                                · exact e27 (h8.trans h20.symm)
                                · rcases hc (col 26) with h26 | h26 | h26
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · exact e17 (h4.trans h26.symm)
                                    · rcases hc (col 9) with h9 | h9 | h9
                                      · exact e28 (h9.trans h26.symm)
                                      · exact e12 (h3.trans h9.symm)
                                      · rcases hc (col 18) with h18 | h18 | h18
                                        · exact e48 (h18.trans h26.symm)
                                        · rcases hc (col 23) with h23 | h23 | h23
                                          · exact e55 (h23.trans h26.symm)
                                          · rcases hc (col 29) with h29 | h29 | h29
                                            · exact e37 (h13.trans h29.symm)
                                            · exact e56 (h23.trans h29.symm)
                                            · rcases hc (col 24) with h24 | h24 | h24
                                              · exact e57 (h24.trans h26.symm)
                                              · exact e15 (h3.trans h24.symm)
                                              · exact e58 (h24.trans h29.symm)
                                          · exact e3 (h0.trans h23.symm)
                                        · exact e30 (h10.trans h18.symm)
                                    · exact e0 (h0.trans h4.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · exact e5 (h1.trans h7.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e47 (h18.trans h22.symm)
                                          · exact e48 (h18.trans h26.symm)
                                          · exact e30 (h10.trans h18.symm)
                                        · exact e43 (h16.trans h22.symm)
                                        · exact e23 (h7.trans h22.symm)
                                    · exact e17 (h4.trans h26.symm)
                                    · exact e0 (h0.trans h4.symm)
                                  · exact e51 (h20.trans h26.symm)
                              · exact e21 (h6.trans h8.symm)
                            · rcases hc (col 28) with h28 | h28 | h28
                              · exact e11 (h2.trans h28.symm)
                              · exact e7 (h1.trans h28.symm)
                              · rcases hc (col 22) with h22 | h22 | h22
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · exact e23 (h7.trans h22.symm)
                                  · exact e5 (h1.trans h7.symm)
                                  · rcases hc (col 18) with h18 | h18 | h18
                                    · exact e47 (h18.trans h22.symm)
                                    · rcases hc (col 26) with h26 | h26 | h26
                                      · rcases hc (col 4) with h4 | h4 | h4
                                        · exact e17 (h4.trans h26.symm)
                                        · rcases hc (col 9) with h9 | h9 | h9
                                          · exact e28 (h9.trans h26.symm)
                                          · exact e12 (h3.trans h9.symm)
                                          · rcases hc (col 20) with h20 | h20 | h20
                                            · exact e51 (h20.trans h26.symm)
                                            · exact e6 (h1.trans h20.symm)
                                            · rcases hc (col 23) with h23 | h23 | h23
                                              · exact e55 (h23.trans h26.symm)
                                              · rcases hc (col 29) with h29 | h29 | h29
                                                · exact e37 (h13.trans h29.symm)
                                                · exact e56 (h23.trans h29.symm)
                                                · rcases hc (col 24) with h24 | h24 | h24
                                                  · exact e57 (h24.trans h26.symm)
                                                  · exact e15 (h3.trans h24.symm)
                                                  · exact e58 (h24.trans h29.symm)
                                              · exact e3 (h0.trans h23.symm)
                                        · exact e0 (h0.trans h4.symm)
                                      · exact e48 (h18.trans h26.symm)
                                      · exact e24 (h7.trans h26.symm)
                                    · exact e30 (h10.trans h18.symm)
                                · exact e43 (h16.trans h22.symm)
                                · exact e54 (h22.trans h28.symm)
                            · exact e4 (h1.trans h6.symm)
                        · exact e9 (h2.trans h11.symm)
                        · rcases hc (col 6) with h6 | h6 | h6
                          · exact e22 (h6.trans h27.symm)
                          · rcases hc (col 8) with h8 | h8 | h8
                            · rcases hc (col 25) with h25 | h25 | h25
                              · exact e36 (h13.trans h25.symm)
                              · rcases hc (col 28) with h28 | h28 | h28
                                · exact e45 (h17.trans h28.symm)
                                · rcases hc (col 9) with h9 | h9 | h9
                                  · exact e25 (h8.trans h9.symm)
                                  · exact e12 (h3.trans h9.symm)
                                  · rcases hc (col 26) with h26 | h26 | h26
                                    · rcases hc (col 4) with h4 | h4 | h4
                                      · exact e17 (h4.trans h26.symm)
                                      · rcases hc (col 18) with h18 | h18 | h18
                                        · exact e48 (h18.trans h26.symm)
                                        · rcases hc (col 23) with h23 | h23 | h23
                                          · exact e55 (h23.trans h26.symm)
                                          · rcases hc (col 29) with h29 | h29 | h29
                                            · exact e37 (h13.trans h29.symm)
                                            · exact e56 (h23.trans h29.symm)
                                            · rcases hc (col 24) with h24 | h24 | h24
                                              · exact e57 (h24.trans h26.symm)
                                              · exact e15 (h3.trans h24.symm)
                                              · exact e58 (h24.trans h29.symm)
                                          · exact e3 (h0.trans h23.symm)
                                        · exact e30 (h10.trans h18.symm)
                                      · exact e0 (h0.trans h4.symm)
                                    · rcases hc (col 4) with h4 | h4 | h4
                                      · rcases hc (col 18) with h18 | h18 | h18
                                        · rcases hc (col 22) with h22 | h22 | h22
                                          · exact e47 (h18.trans h22.symm)
                                          · exact e43 (h16.trans h22.symm)
                                          · rcases hc (col 7) with h7 | h7 | h7
                                            · rcases hc (col 1) with h1 | h1 | h1
                                              · exact e5 (h1.trans h7.symm)
                                              · exact e4 (h1.trans h6.symm)
                                              · rcases hc (col 20) with h20 | h20 | h20
                                                · exact e27 (h8.trans h20.symm)
                                                · exact e51 (h20.trans h26.symm)
                                                · exact e6 (h1.trans h20.symm)
                                            · exact e24 (h7.trans h26.symm)
                                            · exact e23 (h7.trans h22.symm)
                                        · exact e48 (h18.trans h26.symm)
                                        · exact e30 (h10.trans h18.symm)
                                      · exact e17 (h4.trans h26.symm)
                                      · exact e0 (h0.trans h4.symm)
                                    · exact e28 (h9.trans h26.symm)
                                · exact e11 (h2.trans h28.symm)
                              · exact e10 (h2.trans h25.symm)
                            · exact e21 (h6.trans h8.symm)
                            · exact e26 (h8.trans h19.symm)
                          · exact e8 (h2.trans h6.symm)
                      · exact e33 (h11.trans h15.symm)
                      · exact e2 (h0.trans h15.symm)
                · exact e34 (h11.trans h27.symm)
                · exact e52 (h21.trans h27.symm)
              · rcases hc (col 0) with h0 | h0 | h0
                · exact e1 (h0.trans h5.symm)
                · rcases hc (col 15) with h15 | h15 | h15
                  · rcases hc (col 4) with h4 | h4 | h4
                    · rcases hc (col 26) with h26 | h26 | h26
                      · exact e17 (h4.trans h26.symm)
                      · rcases hc (col 18) with h18 | h18 | h18
                        · rcases hc (col 22) with h22 | h22 | h22
                          · exact e47 (h18.trans h22.symm)
                          · exact e43 (h16.trans h22.symm)
                          · rcases hc (col 28) with h28 | h28 | h28
                            · exact e45 (h17.trans h28.symm)
                            · rcases hc (col 2) with h2 | h2 | h2
                              · rcases hc (col 7) with h7 | h7 | h7
                                · rcases hc (col 1) with h1 | h1 | h1
                                  · exact e5 (h1.trans h7.symm)
                                  · exact e7 (h1.trans h28.symm)
                                  · rcases hc (col 6) with h6 | h6 | h6
                                    · exact e8 (h2.trans h6.symm)
                                    · rcases hc (col 27) with h27 | h27 | h27
                                      · rcases hc (col 19) with h19 | h19 | h19
                                        · exact e49 (h19.trans h27.symm)
                                        · exact e14 (h3.trans h19.symm)
                                        · rcases hc (col 8) with h8 | h8 | h8
                                          · rcases hc (col 20) with h20 | h20 | h20
                                            · exact e27 (h8.trans h20.symm)
                                            · exact e51 (h20.trans h26.symm)
                                            · exact e6 (h1.trans h20.symm)
                                          · exact e21 (h6.trans h8.symm)
                                          · exact e26 (h8.trans h19.symm)
                                      · exact e22 (h6.trans h27.symm)
                                      · exact e34 (h11.trans h27.symm)
                                    · exact e4 (h1.trans h6.symm)
                                · exact e24 (h7.trans h26.symm)
                                · exact e23 (h7.trans h22.symm)
                              · exact e11 (h2.trans h28.symm)
                              · exact e9 (h2.trans h11.symm)
                            · exact e54 (h22.trans h28.symm)
                        · exact e48 (h18.trans h26.symm)
                        · exact e30 (h10.trans h18.symm)
                      · rcases hc (col 9) with h9 | h9 | h9
                        · rcases hc (col 23) with h23 | h23 | h23
                          · rcases hc (col 24) with h24 | h24 | h24
                            · rcases hc (col 2) with h2 | h2 | h2
                              · rcases hc (col 6) with h6 | h6 | h6
                                · exact e8 (h2.trans h6.symm)
                                · rcases hc (col 8) with h8 | h8 | h8
                                  · exact e25 (h8.trans h9.symm)
                                  · exact e21 (h6.trans h8.symm)
                                  · rcases hc (col 19) with h19 | h19 | h19
                                    · rcases hc (col 27) with h27 | h27 | h27
                                      · exact e49 (h19.trans h27.symm)
                                      · exact e22 (h6.trans h27.symm)
                                      · exact e34 (h11.trans h27.symm)
                                    · exact e14 (h3.trans h19.symm)
                                    · exact e26 (h8.trans h19.symm)
                                · rcases hc (col 8) with h8 | h8 | h8
                                  · exact e25 (h8.trans h9.symm)
                                  · rcases hc (col 20) with h20 | h20 | h20
                                    · rcases hc (col 1) with h1 | h1 | h1
                                      · exact e6 (h1.trans h20.symm)
                                      · rcases hc (col 28) with h28 | h28 | h28
                                        · exact e11 (h2.trans h28.symm)
                                        · exact e7 (h1.trans h28.symm)
                                        · rcases hc (col 22) with h22 | h22 | h22
                                          · rcases hc (col 7) with h7 | h7 | h7
                                            · exact e23 (h7.trans h22.symm)
                                            · exact e5 (h1.trans h7.symm)
                                            · exact e24 (h7.trans h26.symm)
                                          · exact e43 (h16.trans h22.symm)
                                          · exact e54 (h22.trans h28.symm)
                                      · exact e4 (h1.trans h6.symm)
                                    · exact e27 (h8.trans h20.symm)
                                    · exact e51 (h20.trans h26.symm)
                                  · exact e21 (h6.trans h8.symm)
                              · rcases hc (col 25) with h25 | h25 | h25
                                · exact e36 (h13.trans h25.symm)
                                · exact e10 (h2.trans h25.symm)
                                · rcases hc (col 28) with h28 | h28 | h28
                                  · exact e45 (h17.trans h28.symm)
                                  · exact e11 (h2.trans h28.symm)
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · exact e23 (h7.trans h22.symm)
                                      · rcases hc (col 1) with h1 | h1 | h1
                                        · rcases hc (col 6) with h6 | h6 | h6
                                          · exact e4 (h1.trans h6.symm)
                                          · exact e8 (h2.trans h6.symm)
                                          · rcases hc (col 8) with h8 | h8 | h8
                                            · exact e25 (h8.trans h9.symm)
                                            · rcases hc (col 20) with h20 | h20 | h20
                                              · exact e6 (h1.trans h20.symm)
                                              · exact e27 (h8.trans h20.symm)
                                              · exact e51 (h20.trans h26.symm)
                                            · exact e21 (h6.trans h8.symm)
                                        · exact e5 (h1.trans h7.symm)
                                        · exact e7 (h1.trans h28.symm)
                                      · exact e24 (h7.trans h26.symm)
                                    · exact e43 (h16.trans h22.symm)
                                    · exact e54 (h22.trans h28.symm)
                              · exact e9 (h2.trans h11.symm)
                            · exact e15 (h3.trans h24.symm)
                            · exact e57 (h24.trans h26.symm)
                          · exact e3 (h0.trans h23.symm)
                          · exact e55 (h23.trans h26.symm)
                        · exact e12 (h3.trans h9.symm)
                        · exact e28 (h9.trans h26.symm)
                    · exact e0 (h0.trans h4.symm)
                    · exact e16 (h4.trans h10.symm)
                  · exact e2 (h0.trans h15.symm)
                  · exact e33 (h11.trans h15.symm)
                · rcases hc (col 2) with h2 | h2 | h2
                  · rcases hc (col 6) with h6 | h6 | h6
                    · exact e8 (h2.trans h6.symm)
                    · rcases hc (col 27) with h27 | h27 | h27
                      · rcases hc (col 19) with h19 | h19 | h19
                        · exact e49 (h19.trans h27.symm)
                        · exact e14 (h3.trans h19.symm)
                        · rcases hc (col 8) with h8 | h8 | h8
                          · rcases hc (col 9) with h9 | h9 | h9
                            · exact e25 (h8.trans h9.symm)
                            · exact e12 (h3.trans h9.symm)
                            · rcases hc (col 26) with h26 | h26 | h26
                              · rcases hc (col 4) with h4 | h4 | h4
                                · exact e17 (h4.trans h26.symm)
                                · rcases hc (col 18) with h18 | h18 | h18
                                  · exact e48 (h18.trans h26.symm)
                                  · rcases hc (col 23) with h23 | h23 | h23
                                    · exact e55 (h23.trans h26.symm)
                                    · rcases hc (col 29) with h29 | h29 | h29
                                      · exact e37 (h13.trans h29.symm)
                                      · exact e56 (h23.trans h29.symm)
                                      · rcases hc (col 24) with h24 | h24 | h24
                                        · exact e57 (h24.trans h26.symm)
                                        · exact e15 (h3.trans h24.symm)
                                        · exact e58 (h24.trans h29.symm)
                                    · exact e3 (h0.trans h23.symm)
                                  · exact e30 (h10.trans h18.symm)
                                · exact e0 (h0.trans h4.symm)
                              · rcases hc (col 4) with h4 | h4 | h4
                                · rcases hc (col 18) with h18 | h18 | h18
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · exact e47 (h18.trans h22.symm)
                                    · exact e43 (h16.trans h22.symm)
                                    · rcases hc (col 28) with h28 | h28 | h28
                                      · exact e11 (h2.trans h28.symm)
                                      · rcases hc (col 7) with h7 | h7 | h7
                                        · rcases hc (col 1) with h1 | h1 | h1
                                          · exact e5 (h1.trans h7.symm)
                                          · exact e4 (h1.trans h6.symm)
                                          · rcases hc (col 20) with h20 | h20 | h20
                                            · exact e27 (h8.trans h20.symm)
                                            · exact e51 (h20.trans h26.symm)
                                            · exact e6 (h1.trans h20.symm)
                                        · exact e24 (h7.trans h26.symm)
                                        · exact e23 (h7.trans h22.symm)
                                      · exact e54 (h22.trans h28.symm)
                                  · exact e48 (h18.trans h26.symm)
                                  · exact e30 (h10.trans h18.symm)
                                · exact e17 (h4.trans h26.symm)
                                · exact e0 (h0.trans h4.symm)
                              · exact e28 (h9.trans h26.symm)
                          · exact e21 (h6.trans h8.symm)
                          · exact e26 (h8.trans h19.symm)
                      · exact e22 (h6.trans h27.symm)
                      · exact e34 (h11.trans h27.symm)
                    · rcases hc (col 1) with h1 | h1 | h1
                      · rcases hc (col 8) with h8 | h8 | h8
                        · rcases hc (col 19) with h19 | h19 | h19
                          · exact e26 (h8.trans h19.symm)
                          · exact e14 (h3.trans h19.symm)
                          · rcases hc (col 9) with h9 | h9 | h9
                            · exact e25 (h8.trans h9.symm)
                            · exact e12 (h3.trans h9.symm)
                            · rcases hc (col 26) with h26 | h26 | h26
                              · rcases hc (col 4) with h4 | h4 | h4
                                · exact e17 (h4.trans h26.symm)
                                · rcases hc (col 18) with h18 | h18 | h18
                                  · exact e48 (h18.trans h26.symm)
                                  · rcases hc (col 23) with h23 | h23 | h23
                                    · exact e55 (h23.trans h26.symm)
                                    · rcases hc (col 29) with h29 | h29 | h29
                                      · exact e37 (h13.trans h29.symm)
                                      · exact e56 (h23.trans h29.symm)
                                      · rcases hc (col 24) with h24 | h24 | h24
                                        · exact e57 (h24.trans h26.symm)
                                        · exact e15 (h3.trans h24.symm)
                                        · exact e58 (h24.trans h29.symm)
                                    · exact e3 (h0.trans h23.symm)
                                  · exact e30 (h10.trans h18.symm)
                                · exact e0 (h0.trans h4.symm)
                              · rcases hc (col 4) with h4 | h4 | h4
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · exact e5 (h1.trans h7.symm)
                                  · exact e24 (h7.trans h26.symm)
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · rcases hc (col 18) with h18 | h18 | h18
                                      · exact e47 (h18.trans h22.symm)
                                      · exact e48 (h18.trans h26.symm)
                                      · exact e30 (h10.trans h18.symm)
                                    · exact e43 (h16.trans h22.symm)
                                    · exact e23 (h7.trans h22.symm)
                                · exact e17 (h4.trans h26.symm)
                                · exact e0 (h0.trans h4.symm)
                              · exact e28 (h9.trans h26.symm)
                        · rcases hc (col 20) with h20 | h20 | h20
                          · exact e6 (h1.trans h20.symm)
                          · exact e27 (h8.trans h20.symm)
                          · rcases hc (col 26) with h26 | h26 | h26
                            · rcases hc (col 4) with h4 | h4 | h4
                              · exact e17 (h4.trans h26.symm)
                              · rcases hc (col 9) with h9 | h9 | h9
                                · exact e28 (h9.trans h26.symm)
                                · exact e12 (h3.trans h9.symm)
                                · rcases hc (col 18) with h18 | h18 | h18
                                  · exact e48 (h18.trans h26.symm)
                                  · rcases hc (col 23) with h23 | h23 | h23
                                    · exact e55 (h23.trans h26.symm)
                                    · rcases hc (col 29) with h29 | h29 | h29
                                      · exact e37 (h13.trans h29.symm)
                                      · exact e56 (h23.trans h29.symm)
                                      · rcases hc (col 24) with h24 | h24 | h24
                                        · exact e57 (h24.trans h26.symm)
                                        · exact e15 (h3.trans h24.symm)
                                        · exact e58 (h24.trans h29.symm)
                                    · exact e3 (h0.trans h23.symm)
                                  · exact e30 (h10.trans h18.symm)
                              · exact e0 (h0.trans h4.symm)
                            · rcases hc (col 4) with h4 | h4 | h4
                              · rcases hc (col 7) with h7 | h7 | h7
                                · exact e5 (h1.trans h7.symm)
                                · exact e24 (h7.trans h26.symm)
                                · rcases hc (col 22) with h22 | h22 | h22
                                  · rcases hc (col 18) with h18 | h18 | h18
                                    · exact e47 (h18.trans h22.symm)
                                    · exact e48 (h18.trans h26.symm)
                                    · exact e30 (h10.trans h18.symm)
                                  · exact e43 (h16.trans h22.symm)
                                  · exact e23 (h7.trans h22.symm)
                              · exact e17 (h4.trans h26.symm)
                              · exact e0 (h0.trans h4.symm)
                            · exact e51 (h20.trans h26.symm)
                        · exact e21 (h6.trans h8.symm)
                      · rcases hc (col 28) with h28 | h28 | h28
                        · exact e11 (h2.trans h28.symm)
                        · exact e7 (h1.trans h28.symm)
                        · rcases hc (col 22) with h22 | h22 | h22
                          · rcases hc (col 7) with h7 | h7 | h7
                            · exact e23 (h7.trans h22.symm)
                            · exact e5 (h1.trans h7.symm)
                            · rcases hc (col 18) with h18 | h18 | h18
                              · exact e47 (h18.trans h22.symm)
                              · rcases hc (col 26) with h26 | h26 | h26
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · exact e17 (h4.trans h26.symm)
                                  · rcases hc (col 9) with h9 | h9 | h9
                                    · exact e28 (h9.trans h26.symm)
                                    · exact e12 (h3.trans h9.symm)
                                    · rcases hc (col 20) with h20 | h20 | h20
                                      · exact e51 (h20.trans h26.symm)
                                      · exact e6 (h1.trans h20.symm)
                                      · rcases hc (col 23) with h23 | h23 | h23
                                        · exact e55 (h23.trans h26.symm)
                                        · rcases hc (col 29) with h29 | h29 | h29
                                          · exact e37 (h13.trans h29.symm)
                                          · exact e56 (h23.trans h29.symm)
                                          · rcases hc (col 24) with h24 | h24 | h24
                                            · exact e57 (h24.trans h26.symm)
                                            · exact e15 (h3.trans h24.symm)
                                            · exact e58 (h24.trans h29.symm)
                                        · exact e3 (h0.trans h23.symm)
                                  · exact e0 (h0.trans h4.symm)
                                · exact e48 (h18.trans h26.symm)
                                · exact e24 (h7.trans h26.symm)
                              · exact e30 (h10.trans h18.symm)
                          · exact e43 (h16.trans h22.symm)
                          · exact e54 (h22.trans h28.symm)
                      · exact e4 (h1.trans h6.symm)
                  · rcases hc (col 25) with h25 | h25 | h25
                    · exact e36 (h13.trans h25.symm)
                    · exact e10 (h2.trans h25.symm)
                    · rcases hc (col 28) with h28 | h28 | h28
                      · exact e45 (h17.trans h28.symm)
                      · exact e11 (h2.trans h28.symm)
                      · rcases hc (col 22) with h22 | h22 | h22
                        · rcases hc (col 18) with h18 | h18 | h18
                          · exact e47 (h18.trans h22.symm)
                          · rcases hc (col 26) with h26 | h26 | h26
                            · rcases hc (col 4) with h4 | h4 | h4
                              · exact e17 (h4.trans h26.symm)
                              · rcases hc (col 9) with h9 | h9 | h9
                                · exact e28 (h9.trans h26.symm)
                                · exact e12 (h3.trans h9.symm)
                                · rcases hc (col 23) with h23 | h23 | h23
                                  · exact e55 (h23.trans h26.symm)
                                  · rcases hc (col 29) with h29 | h29 | h29
                                    · exact e37 (h13.trans h29.symm)
                                    · exact e56 (h23.trans h29.symm)
                                    · rcases hc (col 24) with h24 | h24 | h24
                                      · exact e57 (h24.trans h26.symm)
                                      · exact e15 (h3.trans h24.symm)
                                      · exact e58 (h24.trans h29.symm)
                                  · exact e3 (h0.trans h23.symm)
                              · exact e0 (h0.trans h4.symm)
                            · exact e48 (h18.trans h26.symm)
                            · rcases hc (col 7) with h7 | h7 | h7
                              · exact e23 (h7.trans h22.symm)
                              · rcases hc (col 1) with h1 | h1 | h1
                                · rcases hc (col 6) with h6 | h6 | h6
                                  · exact e4 (h1.trans h6.symm)
                                  · exact e8 (h2.trans h6.symm)
                                  · rcases hc (col 9) with h9 | h9 | h9
                                    · rcases hc (col 8) with h8 | h8 | h8
                                      · exact e25 (h8.trans h9.symm)
                                      · rcases hc (col 20) with h20 | h20 | h20
                                        · exact e6 (h1.trans h20.symm)
                                        · exact e27 (h8.trans h20.symm)
                                        · exact e51 (h20.trans h26.symm)
                                      · exact e21 (h6.trans h8.symm)
                                    · exact e12 (h3.trans h9.symm)
                                    · exact e28 (h9.trans h26.symm)
                                · exact e5 (h1.trans h7.symm)
                                · exact e7 (h1.trans h28.symm)
                              · exact e24 (h7.trans h26.symm)
                          · exact e30 (h10.trans h18.symm)
                        · exact e43 (h16.trans h22.symm)
                        · exact e54 (h22.trans h28.symm)
                  · exact e9 (h2.trans h11.symm)
          · rcases hc (col 11) with h11 | h11 | h11
            · rcases hc (col 0) with h0 | h0 | h0
              · rcases hc (col 4) with h4 | h4 | h4
                · exact e0 (h0.trans h4.symm)
                · rcases hc (col 26) with h26 | h26 | h26
                  · rcases hc (col 9) with h9 | h9 | h9
                    · exact e28 (h9.trans h26.symm)
                    · exact e12 (h3.trans h9.symm)
                    · rcases hc (col 18) with h18 | h18 | h18
                      · exact e48 (h18.trans h26.symm)
                      · rcases hc (col 24) with h24 | h24 | h24
                        · exact e57 (h24.trans h26.symm)
                        · exact e15 (h3.trans h24.symm)
                        · rcases hc (col 29) with h29 | h29 | h29
                          · exact e37 (h13.trans h29.symm)
                          · rcases hc (col 15) with h15 | h15 | h15
                            · exact e2 (h0.trans h15.symm)
                            · exact e40 (h15.trans h29.symm)
                            · rcases hc (col 25) with h25 | h25 | h25
                              · exact e36 (h13.trans h25.symm)
                              · rcases hc (col 2) with h2 | h2 | h2
                                · exact e9 (h2.trans h11.symm)
                                · exact e10 (h2.trans h25.symm)
                                · rcases hc (col 28) with h28 | h28 | h28
                                  · exact e45 (h17.trans h28.symm)
                                  · rcases hc (col 23) with h23 | h23 | h23
                                    · exact e3 (h0.trans h23.symm)
                                    · exact e56 (h23.trans h29.symm)
                                    · rcases hc (col 1) with h1 | h1 | h1
                                      · rcases hc (col 6) with h6 | h6 | h6
                                        · exact e4 (h1.trans h6.symm)
                                        · rcases hc (col 8) with h8 | h8 | h8
                                          · rcases hc (col 19) with h19 | h19 | h19
                                            · exact e26 (h8.trans h19.symm)
                                            · exact e14 (h3.trans h19.symm)
                                            · rcases hc (col 27) with h27 | h27 | h27
                                              · exact e34 (h11.trans h27.symm)
                                              · exact e22 (h6.trans h27.symm)
                                              · exact e49 (h19.trans h27.symm)
                                          · exact e21 (h6.trans h8.symm)
                                          · exact e25 (h8.trans h9.symm)
                                        · exact e8 (h2.trans h6.symm)
                                      · exact e7 (h1.trans h28.symm)
                                      · rcases hc (col 7) with h7 | h7 | h7
                                        · exact e24 (h7.trans h26.symm)
                                        · rcases hc (col 20) with h20 | h20 | h20
                                          · exact e51 (h20.trans h26.symm)
                                          · rcases hc (col 8) with h8 | h8 | h8
                                            · rcases hc (col 6) with h6 | h6 | h6
                                              · exact e21 (h6.trans h8.symm)
                                              · rcases hc (col 19) with h19 | h19 | h19
                                                · exact e26 (h8.trans h19.symm)
                                                · exact e14 (h3.trans h19.symm)
                                                · rcases hc (col 27) with h27 | h27 | h27
                                                  · exact e34 (h11.trans h27.symm)
                                                  · exact e22 (h6.trans h27.symm)
                                                  · exact e49 (h19.trans h27.symm)
                                              · exact e4 (h1.trans h6.symm)
                                            · exact e27 (h8.trans h20.symm)
                                            · exact e25 (h8.trans h9.symm)
                                          · exact e6 (h1.trans h20.symm)
                                        · exact e5 (h1.trans h7.symm)
                                  · exact e11 (h2.trans h28.symm)
                              · exact e39 (h15.trans h25.symm)
                          · exact e58 (h24.trans h29.symm)
                      · exact e30 (h10.trans h18.symm)
                  · exact e17 (h4.trans h26.symm)
                  · rcases hc (col 9) with h9 | h9 | h9
                    · rcases hc (col 23) with h23 | h23 | h23
                      · exact e3 (h0.trans h23.symm)
                      · rcases hc (col 29) with h29 | h29 | h29
                        · exact e37 (h13.trans h29.symm)
                        · exact e56 (h23.trans h29.symm)
                        · rcases hc (col 15) with h15 | h15 | h15
                          · exact e2 (h0.trans h15.symm)
                          · rcases hc (col 25) with h25 | h25 | h25
                            · exact e36 (h13.trans h25.symm)
                            · exact e39 (h15.trans h25.symm)
                            · rcases hc (col 2) with h2 | h2 | h2
                              · exact e9 (h2.trans h11.symm)
                              · rcases hc (col 28) with h28 | h28 | h28
                                · exact e45 (h17.trans h28.symm)
                                · exact e11 (h2.trans h28.symm)
                                · rcases hc (col 22) with h22 | h22 | h22
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · exact e23 (h7.trans h22.symm)
                                    · rcases hc (col 1) with h1 | h1 | h1
                                      · rcases hc (col 6) with h6 | h6 | h6
                                        · exact e4 (h1.trans h6.symm)
                                        · exact e8 (h2.trans h6.symm)
                                        · rcases hc (col 8) with h8 | h8 | h8
                                          · exact e25 (h8.trans h9.symm)
                                          · rcases hc (col 20) with h20 | h20 | h20
                                            · exact e6 (h1.trans h20.symm)
                                            · exact e27 (h8.trans h20.symm)
                                            · exact e51 (h20.trans h26.symm)
                                          · exact e21 (h6.trans h8.symm)
                                      · exact e5 (h1.trans h7.symm)
                                      · exact e7 (h1.trans h28.symm)
                                    · exact e24 (h7.trans h26.symm)
                                  · exact e43 (h16.trans h22.symm)
                                  · exact e54 (h22.trans h28.symm)
                              · exact e10 (h2.trans h25.symm)
                          · exact e40 (h15.trans h29.symm)
                      · exact e55 (h23.trans h26.symm)
                    · exact e12 (h3.trans h9.symm)
                    · exact e28 (h9.trans h26.symm)
                · exact e16 (h4.trans h10.symm)
              · exact e1 (h0.trans h5.symm)
              · rcases hc (col 15) with h15 | h15 | h15
                · exact e33 (h11.trans h15.symm)
                · rcases hc (col 25) with h25 | h25 | h25
                  · exact e36 (h13.trans h25.symm)
                  · exact e39 (h15.trans h25.symm)
                  · rcases hc (col 2) with h2 | h2 | h2
                    · exact e9 (h2.trans h11.symm)
                    · rcases hc (col 28) with h28 | h28 | h28
                      · exact e45 (h17.trans h28.symm)
                      · exact e11 (h2.trans h28.symm)
                      · rcases hc (col 22) with h22 | h22 | h22
                        · rcases hc (col 29) with h29 | h29 | h29
                          · exact e37 (h13.trans h29.symm)
                          · exact e40 (h15.trans h29.symm)
                          · rcases hc (col 18) with h18 | h18 | h18
                            · exact e47 (h18.trans h22.symm)
                            · rcases hc (col 24) with h24 | h24 | h24
                              · rcases hc (col 26) with h26 | h26 | h26
                                · exact e57 (h24.trans h26.symm)
                                · exact e48 (h18.trans h26.symm)
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · exact e23 (h7.trans h22.symm)
                                  · rcases hc (col 1) with h1 | h1 | h1
                                    · rcases hc (col 6) with h6 | h6 | h6
                                      · exact e4 (h1.trans h6.symm)
                                      · exact e8 (h2.trans h6.symm)
                                      · rcases hc (col 27) with h27 | h27 | h27
                                        · exact e34 (h11.trans h27.symm)
                                        · rcases hc (col 9) with h9 | h9 | h9
                                          · rcases hc (col 8) with h8 | h8 | h8
                                            · exact e25 (h8.trans h9.symm)
                                            · rcases hc (col 20) with h20 | h20 | h20
                                              · exact e6 (h1.trans h20.symm)
                                              · exact e27 (h8.trans h20.symm)
                                              · exact e51 (h20.trans h26.symm)
                                            · exact e21 (h6.trans h8.symm)
                                          · exact e12 (h3.trans h9.symm)
                                          · exact e28 (h9.trans h26.symm)
                                        · exact e22 (h6.trans h27.symm)
                                    · exact e5 (h1.trans h7.symm)
                                    · exact e7 (h1.trans h28.symm)
                                  · exact e24 (h7.trans h26.symm)
                              · exact e15 (h3.trans h24.symm)
                              · exact e58 (h24.trans h29.symm)
                            · exact e30 (h10.trans h18.symm)
                        · exact e43 (h16.trans h22.symm)
                        · exact e54 (h22.trans h28.symm)
                    · exact e10 (h2.trans h25.symm)
                · exact e2 (h0.trans h15.symm)
            · exact e19 (h5.trans h11.symm)
            · rcases hc (col 0) with h0 | h0 | h0
              · rcases hc (col 15) with h15 | h15 | h15
                · exact e2 (h0.trans h15.symm)
                · rcases hc (col 25) with h25 | h25 | h25
                  · exact e36 (h13.trans h25.symm)
                  · exact e39 (h15.trans h25.symm)
                  · rcases hc (col 29) with h29 | h29 | h29
                    · exact e37 (h13.trans h29.symm)
                    · exact e40 (h15.trans h29.symm)
                    · rcases hc (col 4) with h4 | h4 | h4
                      · exact e0 (h0.trans h4.symm)
                      · rcases hc (col 23) with h23 | h23 | h23
                        · exact e3 (h0.trans h23.symm)
                        · rcases hc (col 24) with h24 | h24 | h24
                          · rcases hc (col 26) with h26 | h26 | h26
                            · exact e57 (h24.trans h26.symm)
                            · exact e17 (h4.trans h26.symm)
                            · rcases hc (col 9) with h9 | h9 | h9
                              · rcases hc (col 2) with h2 | h2 | h2
                                · rcases hc (col 6) with h6 | h6 | h6
                                  · exact e8 (h2.trans h6.symm)
                                  · rcases hc (col 8) with h8 | h8 | h8
                                    · exact e25 (h8.trans h9.symm)
                                    · exact e21 (h6.trans h8.symm)
                                    · rcases hc (col 19) with h19 | h19 | h19
                                      · rcases hc (col 27) with h27 | h27 | h27
                                        · exact e49 (h19.trans h27.symm)
                                        · exact e22 (h6.trans h27.symm)
                                        · exact e34 (h11.trans h27.symm)
                                      · exact e14 (h3.trans h19.symm)
                                      · exact e26 (h8.trans h19.symm)
                                  · rcases hc (col 8) with h8 | h8 | h8
                                    · exact e25 (h8.trans h9.symm)
                                    · rcases hc (col 20) with h20 | h20 | h20
                                      · rcases hc (col 1) with h1 | h1 | h1
                                        · exact e6 (h1.trans h20.symm)
                                        · rcases hc (col 28) with h28 | h28 | h28
                                          · exact e11 (h2.trans h28.symm)
                                          · exact e7 (h1.trans h28.symm)
                                          · rcases hc (col 22) with h22 | h22 | h22
                                            · rcases hc (col 7) with h7 | h7 | h7
                                              · exact e23 (h7.trans h22.symm)
                                              · exact e5 (h1.trans h7.symm)
                                              · exact e24 (h7.trans h26.symm)
                                            · exact e43 (h16.trans h22.symm)
                                            · exact e54 (h22.trans h28.symm)
                                        · exact e4 (h1.trans h6.symm)
                                      · exact e27 (h8.trans h20.symm)
                                      · exact e51 (h20.trans h26.symm)
                                    · exact e21 (h6.trans h8.symm)
                                · rcases hc (col 28) with h28 | h28 | h28
                                  · exact e45 (h17.trans h28.symm)
                                  · exact e11 (h2.trans h28.symm)
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · exact e23 (h7.trans h22.symm)
                                      · rcases hc (col 1) with h1 | h1 | h1
                                        · rcases hc (col 6) with h6 | h6 | h6
                                          · exact e4 (h1.trans h6.symm)
                                          · exact e8 (h2.trans h6.symm)
                                          · rcases hc (col 8) with h8 | h8 | h8
                                            · exact e25 (h8.trans h9.symm)
                                            · rcases hc (col 20) with h20 | h20 | h20
                                              · exact e6 (h1.trans h20.symm)
                                              · exact e27 (h8.trans h20.symm)
                                              · exact e51 (h20.trans h26.symm)
                                            · exact e21 (h6.trans h8.symm)
                                        · exact e5 (h1.trans h7.symm)
                                        · exact e7 (h1.trans h28.symm)
                                      · exact e24 (h7.trans h26.symm)
                                    · exact e43 (h16.trans h22.symm)
                                    · exact e54 (h22.trans h28.symm)
                                · exact e9 (h2.trans h11.symm)
                              · exact e12 (h3.trans h9.symm)
                              · exact e28 (h9.trans h26.symm)
                          · exact e15 (h3.trans h24.symm)
                          · exact e58 (h24.trans h29.symm)
                        · exact e56 (h23.trans h29.symm)
                      · exact e16 (h4.trans h10.symm)
                · exact e33 (h11.trans h15.symm)
              · exact e1 (h0.trans h5.symm)
              · rcases hc (col 2) with h2 | h2 | h2
                · rcases hc (col 6) with h6 | h6 | h6
                  · exact e8 (h2.trans h6.symm)
                  · rcases hc (col 27) with h27 | h27 | h27
                    · rcases hc (col 19) with h19 | h19 | h19
                      · exact e49 (h19.trans h27.symm)
                      · exact e14 (h3.trans h19.symm)
                      · rcases hc (col 8) with h8 | h8 | h8
                        · rcases hc (col 21) with h21 | h21 | h21
                          · exact e52 (h21.trans h27.symm)
                          · exact e20 (h5.trans h21.symm)
                          · rcases hc (col 9) with h9 | h9 | h9
                            · exact e25 (h8.trans h9.symm)
                            · exact e12 (h3.trans h9.symm)
                            · rcases hc (col 26) with h26 | h26 | h26
                              · rcases hc (col 4) with h4 | h4 | h4
                                · exact e17 (h4.trans h26.symm)
                                · rcases hc (col 18) with h18 | h18 | h18
                                  · exact e48 (h18.trans h26.symm)
                                  · rcases hc (col 23) with h23 | h23 | h23
                                    · exact e55 (h23.trans h26.symm)
                                    · rcases hc (col 29) with h29 | h29 | h29
                                      · exact e37 (h13.trans h29.symm)
                                      · exact e56 (h23.trans h29.symm)
                                      · rcases hc (col 24) with h24 | h24 | h24
                                        · exact e57 (h24.trans h26.symm)
                                        · exact e15 (h3.trans h24.symm)
                                        · exact e58 (h24.trans h29.symm)
                                    · exact e3 (h0.trans h23.symm)
                                  · exact e30 (h10.trans h18.symm)
                                · exact e0 (h0.trans h4.symm)
                              · rcases hc (col 4) with h4 | h4 | h4
                                · rcases hc (col 18) with h18 | h18 | h18
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · exact e47 (h18.trans h22.symm)
                                    · exact e43 (h16.trans h22.symm)
                                    · rcases hc (col 28) with h28 | h28 | h28
                                      · exact e11 (h2.trans h28.symm)
                                      · rcases hc (col 7) with h7 | h7 | h7
                                        · rcases hc (col 1) with h1 | h1 | h1
                                          · exact e5 (h1.trans h7.symm)
                                          · exact e4 (h1.trans h6.symm)
                                          · rcases hc (col 20) with h20 | h20 | h20
                                            · exact e27 (h8.trans h20.symm)
                                            · exact e51 (h20.trans h26.symm)
                                            · exact e6 (h1.trans h20.symm)
                                        · exact e24 (h7.trans h26.symm)
                                        · exact e23 (h7.trans h22.symm)
                                      · exact e54 (h22.trans h28.symm)
                                  · exact e48 (h18.trans h26.symm)
                                  · exact e30 (h10.trans h18.symm)
                                · exact e17 (h4.trans h26.symm)
                                · exact e0 (h0.trans h4.symm)
                              · exact e28 (h9.trans h26.symm)
                        · exact e21 (h6.trans h8.symm)
                        · exact e26 (h8.trans h19.symm)
                    · exact e22 (h6.trans h27.symm)
                    · exact e34 (h11.trans h27.symm)
                  · rcases hc (col 1) with h1 | h1 | h1
                    · rcases hc (col 8) with h8 | h8 | h8
                      · rcases hc (col 19) with h19 | h19 | h19
                        · exact e26 (h8.trans h19.symm)
                        · exact e14 (h3.trans h19.symm)
                        · rcases hc (col 9) with h9 | h9 | h9
                          · exact e25 (h8.trans h9.symm)
                          · exact e12 (h3.trans h9.symm)
                          · rcases hc (col 26) with h26 | h26 | h26
                            · rcases hc (col 4) with h4 | h4 | h4
                              · exact e17 (h4.trans h26.symm)
                              · rcases hc (col 18) with h18 | h18 | h18
                                · exact e48 (h18.trans h26.symm)
                                · rcases hc (col 23) with h23 | h23 | h23
                                  · exact e55 (h23.trans h26.symm)
                                  · rcases hc (col 29) with h29 | h29 | h29
                                    · exact e37 (h13.trans h29.symm)
                                    · exact e56 (h23.trans h29.symm)
                                    · rcases hc (col 24) with h24 | h24 | h24
                                      · exact e57 (h24.trans h26.symm)
                                      · exact e15 (h3.trans h24.symm)
                                      · exact e58 (h24.trans h29.symm)
                                  · exact e3 (h0.trans h23.symm)
                                · exact e30 (h10.trans h18.symm)
                              · exact e0 (h0.trans h4.symm)
                            · rcases hc (col 4) with h4 | h4 | h4
                              · rcases hc (col 7) with h7 | h7 | h7
                                · exact e5 (h1.trans h7.symm)
                                · exact e24 (h7.trans h26.symm)
                                · rcases hc (col 22) with h22 | h22 | h22
                                  · rcases hc (col 18) with h18 | h18 | h18
                                    · exact e47 (h18.trans h22.symm)
                                    · exact e48 (h18.trans h26.symm)
                                    · exact e30 (h10.trans h18.symm)
                                  · exact e43 (h16.trans h22.symm)
                                  · exact e23 (h7.trans h22.symm)
                              · exact e17 (h4.trans h26.symm)
                              · exact e0 (h0.trans h4.symm)
                            · exact e28 (h9.trans h26.symm)
                      · rcases hc (col 20) with h20 | h20 | h20
                        · exact e6 (h1.trans h20.symm)
                        · exact e27 (h8.trans h20.symm)
                        · rcases hc (col 26) with h26 | h26 | h26
                          · rcases hc (col 4) with h4 | h4 | h4
                            · exact e17 (h4.trans h26.symm)
                            · rcases hc (col 9) with h9 | h9 | h9
                              · exact e28 (h9.trans h26.symm)
                              · exact e12 (h3.trans h9.symm)
                              · rcases hc (col 18) with h18 | h18 | h18
                                · exact e48 (h18.trans h26.symm)
                                · rcases hc (col 23) with h23 | h23 | h23
                                  · exact e55 (h23.trans h26.symm)
                                  · rcases hc (col 29) with h29 | h29 | h29
                                    · exact e37 (h13.trans h29.symm)
                                    · exact e56 (h23.trans h29.symm)
                                    · rcases hc (col 24) with h24 | h24 | h24
                                      · exact e57 (h24.trans h26.symm)
                                      · exact e15 (h3.trans h24.symm)
                                      · exact e58 (h24.trans h29.symm)
                                  · exact e3 (h0.trans h23.symm)
                                · exact e30 (h10.trans h18.symm)
                            · exact e0 (h0.trans h4.symm)
                          · rcases hc (col 4) with h4 | h4 | h4
                            · rcases hc (col 7) with h7 | h7 | h7
                              · exact e5 (h1.trans h7.symm)
                              · exact e24 (h7.trans h26.symm)
                              · rcases hc (col 22) with h22 | h22 | h22
                                · rcases hc (col 18) with h18 | h18 | h18
                                  · exact e47 (h18.trans h22.symm)
                                  · exact e48 (h18.trans h26.symm)
                                  · exact e30 (h10.trans h18.symm)
                                · exact e43 (h16.trans h22.symm)
                                · exact e23 (h7.trans h22.symm)
                            · exact e17 (h4.trans h26.symm)
                            · exact e0 (h0.trans h4.symm)
                          · exact e51 (h20.trans h26.symm)
                      · exact e21 (h6.trans h8.symm)
                    · rcases hc (col 28) with h28 | h28 | h28
                      · exact e11 (h2.trans h28.symm)
                      · exact e7 (h1.trans h28.symm)
                      · rcases hc (col 22) with h22 | h22 | h22
                        · rcases hc (col 7) with h7 | h7 | h7
                          · exact e23 (h7.trans h22.symm)
                          · exact e5 (h1.trans h7.symm)
                          · rcases hc (col 18) with h18 | h18 | h18
                            · exact e47 (h18.trans h22.symm)
                            · rcases hc (col 26) with h26 | h26 | h26
                              · rcases hc (col 4) with h4 | h4 | h4
                                · exact e17 (h4.trans h26.symm)
                                · rcases hc (col 9) with h9 | h9 | h9
                                  · exact e28 (h9.trans h26.symm)
                                  · exact e12 (h3.trans h9.symm)
                                  · rcases hc (col 20) with h20 | h20 | h20
                                    · exact e51 (h20.trans h26.symm)
                                    · exact e6 (h1.trans h20.symm)
                                    · rcases hc (col 23) with h23 | h23 | h23
                                      · exact e55 (h23.trans h26.symm)
                                      · rcases hc (col 29) with h29 | h29 | h29
                                        · exact e37 (h13.trans h29.symm)
                                        · exact e56 (h23.trans h29.symm)
                                        · rcases hc (col 24) with h24 | h24 | h24
                                          · exact e57 (h24.trans h26.symm)
                                          · exact e15 (h3.trans h24.symm)
                                          · exact e58 (h24.trans h29.symm)
                                      · exact e3 (h0.trans h23.symm)
                                · exact e0 (h0.trans h4.symm)
                              · exact e48 (h18.trans h26.symm)
                              · exact e24 (h7.trans h26.symm)
                            · exact e30 (h10.trans h18.symm)
                        · exact e43 (h16.trans h22.symm)
                        · exact e54 (h22.trans h28.symm)
                    · exact e4 (h1.trans h6.symm)
                · rcases hc (col 25) with h25 | h25 | h25
                  · exact e36 (h13.trans h25.symm)
                  · exact e10 (h2.trans h25.symm)
                  · rcases hc (col 28) with h28 | h28 | h28
                    · exact e45 (h17.trans h28.symm)
                    · exact e11 (h2.trans h28.symm)
                    · rcases hc (col 22) with h22 | h22 | h22
                      · rcases hc (col 18) with h18 | h18 | h18
                        · exact e47 (h18.trans h22.symm)
                        · rcases hc (col 26) with h26 | h26 | h26
                          · rcases hc (col 4) with h4 | h4 | h4
                            · exact e17 (h4.trans h26.symm)
                            · rcases hc (col 9) with h9 | h9 | h9
                              · exact e28 (h9.trans h26.symm)
                              · exact e12 (h3.trans h9.symm)
                              · rcases hc (col 23) with h23 | h23 | h23
                                · exact e55 (h23.trans h26.symm)
                                · rcases hc (col 29) with h29 | h29 | h29
                                  · exact e37 (h13.trans h29.symm)
                                  · exact e56 (h23.trans h29.symm)
                                  · rcases hc (col 24) with h24 | h24 | h24
                                    · exact e57 (h24.trans h26.symm)
                                    · exact e15 (h3.trans h24.symm)
                                    · exact e58 (h24.trans h29.symm)
                                · exact e3 (h0.trans h23.symm)
                            · exact e0 (h0.trans h4.symm)
                          · exact e48 (h18.trans h26.symm)
                          · rcases hc (col 7) with h7 | h7 | h7
                            · exact e23 (h7.trans h22.symm)
                            · rcases hc (col 1) with h1 | h1 | h1
                              · rcases hc (col 6) with h6 | h6 | h6
                                · exact e4 (h1.trans h6.symm)
                                · exact e8 (h2.trans h6.symm)
                                · rcases hc (col 9) with h9 | h9 | h9
                                  · rcases hc (col 8) with h8 | h8 | h8
                                    · exact e25 (h8.trans h9.symm)
                                    · rcases hc (col 20) with h20 | h20 | h20
                                      · exact e6 (h1.trans h20.symm)
                                      · exact e27 (h8.trans h20.symm)
                                      · exact e51 (h20.trans h26.symm)
                                    · exact e21 (h6.trans h8.symm)
                                  · exact e12 (h3.trans h9.symm)
                                  · exact e28 (h9.trans h26.symm)
                              · exact e5 (h1.trans h7.symm)
                              · exact e7 (h1.trans h28.symm)
                            · exact e24 (h7.trans h26.symm)
                        · exact e30 (h10.trans h18.symm)
                      · exact e43 (h16.trans h22.symm)
                      · exact e54 (h22.trans h28.symm)
                · exact e9 (h2.trans h11.symm)
          · exact e18 (h5.trans h10.symm)
      · rcases hc (col 21) with h21 | h21 | h21
        · rcases hc (col 5) with h5 | h5 | h5
          · exact e20 (h5.trans h21.symm)
          · rcases hc (col 10) with h10 | h10 | h10
            · rcases hc (col 11) with h11 | h11 | h11
              · rcases hc (col 0) with h0 | h0 | h0
                · rcases hc (col 2) with h2 | h2 | h2
                  · exact e9 (h2.trans h11.symm)
                  · rcases hc (col 25) with h25 | h25 | h25
                    · exact e36 (h13.trans h25.symm)
                    · exact e10 (h2.trans h25.symm)
                    · rcases hc (col 15) with h15 | h15 | h15
                      · exact e2 (h0.trans h15.symm)
                      · rcases hc (col 28) with h28 | h28 | h28
                        · exact e45 (h17.trans h28.symm)
                        · exact e11 (h2.trans h28.symm)
                        · rcases hc (col 29) with h29 | h29 | h29
                          · exact e37 (h13.trans h29.symm)
                          · exact e40 (h15.trans h29.symm)
                          · rcases hc (col 23) with h23 | h23 | h23
                            · exact e3 (h0.trans h23.symm)
                            · rcases hc (col 24) with h24 | h24 | h24
                              · rcases hc (col 26) with h26 | h26 | h26
                                · exact e57 (h24.trans h26.symm)
                                · exact e55 (h23.trans h26.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · exact e0 (h0.trans h4.symm)
                                  · rcases hc (col 9) with h9 | h9 | h9
                                    · rcases hc (col 18) with h18 | h18 | h18
                                      · exact e30 (h10.trans h18.symm)
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · rcases hc (col 7) with h7 | h7 | h7
                                          · exact e23 (h7.trans h22.symm)
                                          · rcases hc (col 1) with h1 | h1 | h1
                                            · rcases hc (col 6) with h6 | h6 | h6
                                              · exact e4 (h1.trans h6.symm)
                                              · exact e8 (h2.trans h6.symm)
                                              · rcases hc (col 8) with h8 | h8 | h8
                                                · exact e25 (h8.trans h9.symm)
                                                · rcases hc (col 20) with h20 | h20 | h20
                                                  · exact e6 (h1.trans h20.symm)
                                                  · exact e27 (h8.trans h20.symm)
                                                  · exact e51 (h20.trans h26.symm)
                                                · exact e21 (h6.trans h8.symm)
                                            · exact e5 (h1.trans h7.symm)
                                            · exact e7 (h1.trans h28.symm)
                                          · exact e24 (h7.trans h26.symm)
                                        · exact e47 (h18.trans h22.symm)
                                        · exact e43 (h16.trans h22.symm)
                                      · exact e48 (h18.trans h26.symm)
                                    · exact e12 (h3.trans h9.symm)
                                    · exact e28 (h9.trans h26.symm)
                                  · exact e17 (h4.trans h26.symm)
                              · exact e15 (h3.trans h24.symm)
                              · exact e58 (h24.trans h29.symm)
                            · exact e56 (h23.trans h29.symm)
                      · exact e39 (h15.trans h25.symm)
                  · rcases hc (col 25) with h25 | h25 | h25
                    · exact e36 (h13.trans h25.symm)
                    · rcases hc (col 15) with h15 | h15 | h15
                      · exact e2 (h0.trans h15.symm)
                      · exact e39 (h15.trans h25.symm)
                      · rcases hc (col 28) with h28 | h28 | h28
                        · exact e45 (h17.trans h28.symm)
                        · rcases hc (col 22) with h22 | h22 | h22
                          · rcases hc (col 29) with h29 | h29 | h29
                            · exact e37 (h13.trans h29.symm)
                            · rcases hc (col 23) with h23 | h23 | h23
                              · exact e3 (h0.trans h23.symm)
                              · exact e56 (h23.trans h29.symm)
                              · rcases hc (col 26) with h26 | h26 | h26
                                · rcases hc (col 9) with h9 | h9 | h9
                                  · exact e28 (h9.trans h26.symm)
                                  · exact e12 (h3.trans h9.symm)
                                  · rcases hc (col 24) with h24 | h24 | h24
                                    · exact e57 (h24.trans h26.symm)
                                    · exact e15 (h3.trans h24.symm)
                                    · rcases hc (col 1) with h1 | h1 | h1
                                      · rcases hc (col 6) with h6 | h6 | h6
                                        · exact e4 (h1.trans h6.symm)
                                        · rcases hc (col 8) with h8 | h8 | h8
                                          · rcases hc (col 19) with h19 | h19 | h19
                                            · exact e26 (h8.trans h19.symm)
                                            · exact e14 (h3.trans h19.symm)
                                            · rcases hc (col 27) with h27 | h27 | h27
                                              · exact e34 (h11.trans h27.symm)
                                              · exact e22 (h6.trans h27.symm)
                                              · exact e49 (h19.trans h27.symm)
                                          · exact e21 (h6.trans h8.symm)
                                          · exact e25 (h8.trans h9.symm)
                                        · exact e8 (h2.trans h6.symm)
                                      · exact e7 (h1.trans h28.symm)
                                      · rcases hc (col 7) with h7 | h7 | h7
                                        · exact e23 (h7.trans h22.symm)
                                        · rcases hc (col 20) with h20 | h20 | h20
                                          · exact e51 (h20.trans h26.symm)
                                          · rcases hc (col 8) with h8 | h8 | h8
                                            · rcases hc (col 6) with h6 | h6 | h6
                                              · exact e21 (h6.trans h8.symm)
                                              · rcases hc (col 19) with h19 | h19 | h19
                                                · exact e26 (h8.trans h19.symm)
                                                · exact e14 (h3.trans h19.symm)
                                                · rcases hc (col 27) with h27 | h27 | h27
                                                  · exact e34 (h11.trans h27.symm)
                                                  · exact e22 (h6.trans h27.symm)
                                                  · exact e49 (h19.trans h27.symm)
                                              · exact e4 (h1.trans h6.symm)
                                            · exact e27 (h8.trans h20.symm)
                                            · exact e25 (h8.trans h9.symm)
                                          · exact e6 (h1.trans h20.symm)
                                        · exact e5 (h1.trans h7.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · exact e0 (h0.trans h4.symm)
                                  · exact e17 (h4.trans h26.symm)
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · exact e23 (h7.trans h22.symm)
                                    · exact e24 (h7.trans h26.symm)
                                    · rcases hc (col 1) with h1 | h1 | h1
                                      · rcases hc (col 6) with h6 | h6 | h6
                                        · exact e4 (h1.trans h6.symm)
                                        · rcases hc (col 27) with h27 | h27 | h27
                                          · exact e34 (h11.trans h27.symm)
                                          · exact e22 (h6.trans h27.symm)
                                          · rcases hc (col 19) with h19 | h19 | h19
                                            · rcases hc (col 8) with h8 | h8 | h8
                                              · exact e26 (h8.trans h19.symm)
                                              · exact e21 (h6.trans h8.symm)
                                              · rcases hc (col 20) with h20 | h20 | h20
                                                · exact e6 (h1.trans h20.symm)
                                                · exact e51 (h20.trans h26.symm)
                                                · exact e27 (h8.trans h20.symm)
                                            · exact e14 (h3.trans h19.symm)
                                            · exact e49 (h19.trans h27.symm)
                                        · exact e8 (h2.trans h6.symm)
                                      · exact e7 (h1.trans h28.symm)
                                      · exact e5 (h1.trans h7.symm)
                                · exact e55 (h23.trans h26.symm)
                            · exact e40 (h15.trans h29.symm)
                          · exact e54 (h22.trans h28.symm)
                          · exact e43 (h16.trans h22.symm)
                        · exact e11 (h2.trans h28.symm)
                    · exact e10 (h2.trans h25.symm)
                · exact e1 (h0.trans h5.symm)
                · rcases hc (col 15) with h15 | h15 | h15
                  · exact e33 (h11.trans h15.symm)
                  · rcases hc (col 25) with h25 | h25 | h25
                    · exact e36 (h13.trans h25.symm)
                    · exact e39 (h15.trans h25.symm)
                    · rcases hc (col 2) with h2 | h2 | h2
                      · exact e9 (h2.trans h11.symm)
                      · rcases hc (col 28) with h28 | h28 | h28
                        · exact e45 (h17.trans h28.symm)
                        · exact e11 (h2.trans h28.symm)
                        · rcases hc (col 29) with h29 | h29 | h29
                          · exact e37 (h13.trans h29.symm)
                          · exact e40 (h15.trans h29.symm)
                          · rcases hc (col 4) with h4 | h4 | h4
                            · exact e16 (h4.trans h10.symm)
                            · rcases hc (col 24) with h24 | h24 | h24
                              · rcases hc (col 26) with h26 | h26 | h26
                                · exact e57 (h24.trans h26.symm)
                                · exact e17 (h4.trans h26.symm)
                                · rcases hc (col 9) with h9 | h9 | h9
                                  · rcases hc (col 18) with h18 | h18 | h18
                                    · exact e30 (h10.trans h18.symm)
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · rcases hc (col 7) with h7 | h7 | h7
                                        · exact e23 (h7.trans h22.symm)
                                        · rcases hc (col 1) with h1 | h1 | h1
                                          · rcases hc (col 6) with h6 | h6 | h6
                                            · exact e4 (h1.trans h6.symm)
                                            · exact e8 (h2.trans h6.symm)
                                            · rcases hc (col 8) with h8 | h8 | h8
                                              · exact e25 (h8.trans h9.symm)
                                              · rcases hc (col 20) with h20 | h20 | h20
                                                · exact e6 (h1.trans h20.symm)
                                                · exact e27 (h8.trans h20.symm)
                                                · exact e51 (h20.trans h26.symm)
                                              · exact e21 (h6.trans h8.symm)
                                          · exact e5 (h1.trans h7.symm)
                                          · exact e7 (h1.trans h28.symm)
                                        · exact e24 (h7.trans h26.symm)
                                      · exact e47 (h18.trans h22.symm)
                                      · exact e43 (h16.trans h22.symm)
                                    · exact e48 (h18.trans h26.symm)
                                  · exact e12 (h3.trans h9.symm)
                                  · exact e28 (h9.trans h26.symm)
                              · exact e15 (h3.trans h24.symm)
                              · exact e58 (h24.trans h29.symm)
                            · exact e0 (h0.trans h4.symm)
                      · exact e10 (h2.trans h25.symm)
                  · exact e2 (h0.trans h15.symm)
              · exact e19 (h5.trans h11.symm)
              · rcases hc (col 27) with h27 | h27 | h27
                · exact e52 (h21.trans h27.symm)
                · rcases hc (col 0) with h0 | h0 | h0
                  · rcases hc (col 15) with h15 | h15 | h15
                    · exact e2 (h0.trans h15.symm)
                    · rcases hc (col 25) with h25 | h25 | h25
                      · exact e36 (h13.trans h25.symm)
                      · exact e39 (h15.trans h25.symm)
                      · rcases hc (col 29) with h29 | h29 | h29
                        · exact e37 (h13.trans h29.symm)
                        · exact e40 (h15.trans h29.symm)
                        · rcases hc (col 23) with h23 | h23 | h23
                          · exact e3 (h0.trans h23.symm)
                          · rcases hc (col 24) with h24 | h24 | h24
                            · rcases hc (col 26) with h26 | h26 | h26
                              · exact e57 (h24.trans h26.symm)
                              · exact e55 (h23.trans h26.symm)
                              · rcases hc (col 4) with h4 | h4 | h4
                                · exact e0 (h0.trans h4.symm)
                                · rcases hc (col 9) with h9 | h9 | h9
                                  · rcases hc (col 18) with h18 | h18 | h18
                                    · exact e30 (h10.trans h18.symm)
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · rcases hc (col 7) with h7 | h7 | h7
                                        · exact e23 (h7.trans h22.symm)
                                        · rcases hc (col 1) with h1 | h1 | h1
                                          · rcases hc (col 6) with h6 | h6 | h6
                                            · exact e4 (h1.trans h6.symm)
                                            · exact e22 (h6.trans h27.symm)
                                            · rcases hc (col 8) with h8 | h8 | h8
                                              · exact e25 (h8.trans h9.symm)
                                              · rcases hc (col 20) with h20 | h20 | h20
                                                · exact e6 (h1.trans h20.symm)
                                                · exact e27 (h8.trans h20.symm)
                                                · exact e51 (h20.trans h26.symm)
                                              · exact e21 (h6.trans h8.symm)
                                          · exact e5 (h1.trans h7.symm)
                                          · rcases hc (col 6) with h6 | h6 | h6
                                            · rcases hc (col 2) with h2 | h2 | h2
                                              · exact e8 (h2.trans h6.symm)
                                              · rcases hc (col 28) with h28 | h28 | h28
                                                · exact e45 (h17.trans h28.symm)
                                                · exact e11 (h2.trans h28.symm)
                                                · exact e7 (h1.trans h28.symm)
                                              · exact e9 (h2.trans h11.symm)
                                            · exact e22 (h6.trans h27.symm)
                                            · exact e4 (h1.trans h6.symm)
                                        · exact e24 (h7.trans h26.symm)
                                      · exact e47 (h18.trans h22.symm)
                                      · exact e43 (h16.trans h22.symm)
                                    · exact e48 (h18.trans h26.symm)
                                  · exact e12 (h3.trans h9.symm)
                                  · exact e28 (h9.trans h26.symm)
                                · exact e17 (h4.trans h26.symm)
                            · exact e15 (h3.trans h24.symm)
                            · exact e58 (h24.trans h29.symm)
                          · exact e56 (h23.trans h29.symm)
                    · exact e33 (h11.trans h15.symm)
                  · exact e1 (h0.trans h5.symm)
                  · rcases hc (col 4) with h4 | h4 | h4
                    · exact e16 (h4.trans h10.symm)
                    · rcases hc (col 26) with h26 | h26 | h26
                      · rcases hc (col 9) with h9 | h9 | h9
                        · exact e28 (h9.trans h26.symm)
                        · exact e12 (h3.trans h9.symm)
                        · rcases hc (col 23) with h23 | h23 | h23
                          · exact e55 (h23.trans h26.symm)
                          · rcases hc (col 29) with h29 | h29 | h29
                            · exact e37 (h13.trans h29.symm)
                            · exact e56 (h23.trans h29.symm)
                            · rcases hc (col 24) with h24 | h24 | h24
                              · exact e57 (h24.trans h26.symm)
                              · exact e15 (h3.trans h24.symm)
                              · exact e58 (h24.trans h29.symm)
                          · exact e3 (h0.trans h23.symm)
                      · exact e17 (h4.trans h26.symm)
                      · rcases hc (col 9) with h9 | h9 | h9
                        · rcases hc (col 18) with h18 | h18 | h18
                          · exact e30 (h10.trans h18.symm)
                          · rcases hc (col 22) with h22 | h22 | h22
                            · rcases hc (col 7) with h7 | h7 | h7
                              · exact e23 (h7.trans h22.symm)
                              · rcases hc (col 24) with h24 | h24 | h24
                                · rcases hc (col 1) with h1 | h1 | h1
                                  · rcases hc (col 6) with h6 | h6 | h6
                                    · exact e4 (h1.trans h6.symm)
                                    · exact e22 (h6.trans h27.symm)
                                    · rcases hc (col 8) with h8 | h8 | h8
                                      · exact e25 (h8.trans h9.symm)
                                      · rcases hc (col 20) with h20 | h20 | h20
                                        · exact e6 (h1.trans h20.symm)
                                        · exact e27 (h8.trans h20.symm)
                                        · exact e51 (h20.trans h26.symm)
                                      · exact e21 (h6.trans h8.symm)
                                  · exact e5 (h1.trans h7.symm)
                                  · rcases hc (col 6) with h6 | h6 | h6
                                    · rcases hc (col 2) with h2 | h2 | h2
                                      · exact e8 (h2.trans h6.symm)
                                      · rcases hc (col 28) with h28 | h28 | h28
                                        · exact e45 (h17.trans h28.symm)
                                        · exact e11 (h2.trans h28.symm)
                                        · exact e7 (h1.trans h28.symm)
                                      · exact e9 (h2.trans h11.symm)
                                    · exact e22 (h6.trans h27.symm)
                                    · exact e4 (h1.trans h6.symm)
                                · exact e15 (h3.trans h24.symm)
                                · exact e57 (h24.trans h26.symm)
                              · exact e24 (h7.trans h26.symm)
                            · exact e47 (h18.trans h22.symm)
                            · exact e43 (h16.trans h22.symm)
                          · exact e48 (h18.trans h26.symm)
                        · exact e12 (h3.trans h9.symm)
                        · exact e28 (h9.trans h26.symm)
                    · exact e0 (h0.trans h4.symm)
                · exact e34 (h11.trans h27.symm)
            · exact e18 (h5.trans h10.symm)
            · exact e29 (h10.trans h16.symm)
          · rcases hc (col 11) with h11 | h11 | h11
            · rcases hc (col 0) with h0 | h0 | h0
              · rcases hc (col 2) with h2 | h2 | h2
                · exact e9 (h2.trans h11.symm)
                · rcases hc (col 25) with h25 | h25 | h25
                  · exact e36 (h13.trans h25.symm)
                  · exact e10 (h2.trans h25.symm)
                  · rcases hc (col 15) with h15 | h15 | h15
                    · exact e2 (h0.trans h15.symm)
                    · rcases hc (col 28) with h28 | h28 | h28
                      · exact e45 (h17.trans h28.symm)
                      · exact e11 (h2.trans h28.symm)
                      · rcases hc (col 29) with h29 | h29 | h29
                        · exact e37 (h13.trans h29.symm)
                        · exact e40 (h15.trans h29.symm)
                        · rcases hc (col 23) with h23 | h23 | h23
                          · exact e3 (h0.trans h23.symm)
                          · rcases hc (col 24) with h24 | h24 | h24
                            · rcases hc (col 26) with h26 | h26 | h26
                              · exact e57 (h24.trans h26.symm)
                              · exact e55 (h23.trans h26.symm)
                              · rcases hc (col 4) with h4 | h4 | h4
                                · exact e0 (h0.trans h4.symm)
                                · rcases hc (col 10) with h10 | h10 | h10
                                  · rcases hc (col 9) with h9 | h9 | h9
                                    · rcases hc (col 18) with h18 | h18 | h18
                                      · exact e30 (h10.trans h18.symm)
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · rcases hc (col 7) with h7 | h7 | h7
                                          · exact e23 (h7.trans h22.symm)
                                          · rcases hc (col 1) with h1 | h1 | h1
                                            · rcases hc (col 6) with h6 | h6 | h6
                                              · exact e4 (h1.trans h6.symm)
                                              · exact e8 (h2.trans h6.symm)
                                              · rcases hc (col 8) with h8 | h8 | h8
                                                · exact e25 (h8.trans h9.symm)
                                                · rcases hc (col 20) with h20 | h20 | h20
                                                  · exact e6 (h1.trans h20.symm)
                                                  · exact e27 (h8.trans h20.symm)
                                                  · exact e51 (h20.trans h26.symm)
                                                · exact e21 (h6.trans h8.symm)
                                            · exact e5 (h1.trans h7.symm)
                                            · exact e7 (h1.trans h28.symm)
                                          · exact e24 (h7.trans h26.symm)
                                        · exact e47 (h18.trans h22.symm)
                                        · exact e43 (h16.trans h22.symm)
                                      · exact e48 (h18.trans h26.symm)
                                    · exact e12 (h3.trans h9.symm)
                                    · exact e28 (h9.trans h26.symm)
                                  · exact e16 (h4.trans h10.symm)
                                  · exact e18 (h5.trans h10.symm)
                                · exact e17 (h4.trans h26.symm)
                            · exact e15 (h3.trans h24.symm)
                            · exact e58 (h24.trans h29.symm)
                          · exact e56 (h23.trans h29.symm)
                    · exact e39 (h15.trans h25.symm)
                · rcases hc (col 25) with h25 | h25 | h25
                  · exact e36 (h13.trans h25.symm)
                  · rcases hc (col 15) with h15 | h15 | h15
                    · exact e2 (h0.trans h15.symm)
                    · exact e39 (h15.trans h25.symm)
                    · rcases hc (col 28) with h28 | h28 | h28
                      · exact e45 (h17.trans h28.symm)
                      · rcases hc (col 22) with h22 | h22 | h22
                        · rcases hc (col 29) with h29 | h29 | h29
                          · exact e37 (h13.trans h29.symm)
                          · rcases hc (col 23) with h23 | h23 | h23
                            · exact e3 (h0.trans h23.symm)
                            · exact e56 (h23.trans h29.symm)
                            · rcases hc (col 26) with h26 | h26 | h26
                              · rcases hc (col 9) with h9 | h9 | h9
                                · exact e28 (h9.trans h26.symm)
                                · exact e12 (h3.trans h9.symm)
                                · rcases hc (col 24) with h24 | h24 | h24
                                  · exact e57 (h24.trans h26.symm)
                                  · exact e15 (h3.trans h24.symm)
                                  · rcases hc (col 1) with h1 | h1 | h1
                                    · rcases hc (col 6) with h6 | h6 | h6
                                      · exact e4 (h1.trans h6.symm)
                                      · rcases hc (col 8) with h8 | h8 | h8
                                        · rcases hc (col 19) with h19 | h19 | h19
                                          · exact e26 (h8.trans h19.symm)
                                          · exact e14 (h3.trans h19.symm)
                                          · rcases hc (col 27) with h27 | h27 | h27
                                            · exact e34 (h11.trans h27.symm)
                                            · exact e22 (h6.trans h27.symm)
                                            · exact e49 (h19.trans h27.symm)
                                        · exact e21 (h6.trans h8.symm)
                                        · exact e25 (h8.trans h9.symm)
                                      · exact e8 (h2.trans h6.symm)
                                    · exact e7 (h1.trans h28.symm)
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · exact e23 (h7.trans h22.symm)
                                      · rcases hc (col 20) with h20 | h20 | h20
                                        · exact e51 (h20.trans h26.symm)
                                        · rcases hc (col 8) with h8 | h8 | h8
                                          · rcases hc (col 6) with h6 | h6 | h6
                                            · exact e21 (h6.trans h8.symm)
                                            · rcases hc (col 19) with h19 | h19 | h19
                                              · exact e26 (h8.trans h19.symm)
                                              · exact e14 (h3.trans h19.symm)
                                              · rcases hc (col 27) with h27 | h27 | h27
                                                · exact e34 (h11.trans h27.symm)
                                                · exact e22 (h6.trans h27.symm)
                                                · exact e49 (h19.trans h27.symm)
                                            · exact e4 (h1.trans h6.symm)
                                          · exact e27 (h8.trans h20.symm)
                                          · exact e25 (h8.trans h9.symm)
                                        · exact e6 (h1.trans h20.symm)
                                      · exact e5 (h1.trans h7.symm)
                              · rcases hc (col 4) with h4 | h4 | h4
                                · exact e0 (h0.trans h4.symm)
                                · exact e17 (h4.trans h26.symm)
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · exact e23 (h7.trans h22.symm)
                                  · exact e24 (h7.trans h26.symm)
                                  · rcases hc (col 1) with h1 | h1 | h1
                                    · rcases hc (col 6) with h6 | h6 | h6
                                      · exact e4 (h1.trans h6.symm)
                                      · rcases hc (col 27) with h27 | h27 | h27
                                        · exact e34 (h11.trans h27.symm)
                                        · exact e22 (h6.trans h27.symm)
                                        · rcases hc (col 19) with h19 | h19 | h19
                                          · rcases hc (col 8) with h8 | h8 | h8
                                            · exact e26 (h8.trans h19.symm)
                                            · exact e21 (h6.trans h8.symm)
                                            · rcases hc (col 20) with h20 | h20 | h20
                                              · exact e6 (h1.trans h20.symm)
                                              · exact e51 (h20.trans h26.symm)
                                              · exact e27 (h8.trans h20.symm)
                                          · exact e14 (h3.trans h19.symm)
                                          · exact e49 (h19.trans h27.symm)
                                      · exact e8 (h2.trans h6.symm)
                                    · exact e7 (h1.trans h28.symm)
                                    · exact e5 (h1.trans h7.symm)
                              · exact e55 (h23.trans h26.symm)
                          · exact e40 (h15.trans h29.symm)
                        · exact e54 (h22.trans h28.symm)
                        · exact e43 (h16.trans h22.symm)
                      · exact e11 (h2.trans h28.symm)
                  · exact e10 (h2.trans h25.symm)
              · rcases hc (col 15) with h15 | h15 | h15
                · exact e33 (h11.trans h15.symm)
                · exact e2 (h0.trans h15.symm)
                · rcases hc (col 25) with h25 | h25 | h25
                  · exact e36 (h13.trans h25.symm)
                  · rcases hc (col 2) with h2 | h2 | h2
                    · exact e9 (h2.trans h11.symm)
                    · exact e10 (h2.trans h25.symm)
                    · rcases hc (col 28) with h28 | h28 | h28
                      · exact e45 (h17.trans h28.symm)
                      · rcases hc (col 22) with h22 | h22 | h22
                        · rcases hc (col 29) with h29 | h29 | h29
                          · exact e37 (h13.trans h29.symm)
                          · rcases hc (col 1) with h1 | h1 | h1
                            · rcases hc (col 6) with h6 | h6 | h6
                              · exact e4 (h1.trans h6.symm)
                              · rcases hc (col 27) with h27 | h27 | h27
                                · exact e34 (h11.trans h27.symm)
                                · exact e22 (h6.trans h27.symm)
                                · rcases hc (col 19) with h19 | h19 | h19
                                  · rcases hc (col 8) with h8 | h8 | h8
                                    · exact e26 (h8.trans h19.symm)
                                    · exact e21 (h6.trans h8.symm)
                                    · rcases hc (col 9) with h9 | h9 | h9
                                      · rcases hc (col 20) with h20 | h20 | h20
                                        · exact e6 (h1.trans h20.symm)
                                        · rcases hc (col 26) with h26 | h26 | h26
                                          · exact e28 (h9.trans h26.symm)
                                          · exact e51 (h20.trans h26.symm)
                                          · rcases hc (col 4) with h4 | h4 | h4
                                            · rcases hc (col 10) with h10 | h10 | h10
                                              · exact e16 (h4.trans h10.symm)
                                              · rcases hc (col 18) with h18 | h18 | h18
                                                · exact e47 (h18.trans h22.symm)
                                                · exact e30 (h10.trans h18.symm)
                                                · exact e48 (h18.trans h26.symm)
                                              · exact e18 (h5.trans h10.symm)
                                            · exact e0 (h0.trans h4.symm)
                                            · exact e17 (h4.trans h26.symm)
                                        · exact e27 (h8.trans h20.symm)
                                      · exact e12 (h3.trans h9.symm)
                                      · exact e25 (h8.trans h9.symm)
                                  · exact e14 (h3.trans h19.symm)
                                  · exact e49 (h19.trans h27.symm)
                              · exact e8 (h2.trans h6.symm)
                            · exact e7 (h1.trans h28.symm)
                            · rcases hc (col 7) with h7 | h7 | h7
                              · exact e23 (h7.trans h22.symm)
                              · rcases hc (col 26) with h26 | h26 | h26
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · exact e17 (h4.trans h26.symm)
                                  · exact e0 (h0.trans h4.symm)
                                  · rcases hc (col 9) with h9 | h9 | h9
                                    · exact e28 (h9.trans h26.symm)
                                    · exact e12 (h3.trans h9.symm)
                                    · rcases hc (col 20) with h20 | h20 | h20
                                      · exact e51 (h20.trans h26.symm)
                                      · rcases hc (col 8) with h8 | h8 | h8
                                        · rcases hc (col 6) with h6 | h6 | h6
                                          · exact e21 (h6.trans h8.symm)
                                          · rcases hc (col 19) with h19 | h19 | h19
                                            · exact e26 (h8.trans h19.symm)
                                            · exact e14 (h3.trans h19.symm)
                                            · rcases hc (col 27) with h27 | h27 | h27
                                              · exact e34 (h11.trans h27.symm)
                                              · exact e22 (h6.trans h27.symm)
                                              · exact e49 (h19.trans h27.symm)
                                          · exact e4 (h1.trans h6.symm)
                                        · exact e27 (h8.trans h20.symm)
                                        · exact e25 (h8.trans h9.symm)
                                      · exact e6 (h1.trans h20.symm)
                                · exact e24 (h7.trans h26.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · rcases hc (col 10) with h10 | h10 | h10
                                    · exact e16 (h4.trans h10.symm)
                                    · rcases hc (col 18) with h18 | h18 | h18
                                      · exact e47 (h18.trans h22.symm)
                                      · exact e30 (h10.trans h18.symm)
                                      · exact e48 (h18.trans h26.symm)
                                    · exact e18 (h5.trans h10.symm)
                                  · exact e0 (h0.trans h4.symm)
                                  · exact e17 (h4.trans h26.symm)
                              · exact e5 (h1.trans h7.symm)
                          · exact e40 (h15.trans h29.symm)
                        · exact e54 (h22.trans h28.symm)
                        · exact e43 (h16.trans h22.symm)
                      · exact e11 (h2.trans h28.symm)
                  · exact e39 (h15.trans h25.symm)
              · exact e1 (h0.trans h5.symm)
            · rcases hc (col 27) with h27 | h27 | h27
              · exact e52 (h21.trans h27.symm)
              · exact e34 (h11.trans h27.symm)
              · rcases hc (col 19) with h19 | h19 | h19
                · rcases hc (col 0) with h0 | h0 | h0
                  · rcases hc (col 15) with h15 | h15 | h15
                    · exact e2 (h0.trans h15.symm)
                    · exact e33 (h11.trans h15.symm)
                    · rcases hc (col 25) with h25 | h25 | h25
                      · exact e36 (h13.trans h25.symm)
                      · rcases hc (col 29) with h29 | h29 | h29
                        · exact e37 (h13.trans h29.symm)
                        · rcases hc (col 23) with h23 | h23 | h23
                          · exact e3 (h0.trans h23.symm)
                          · exact e56 (h23.trans h29.symm)
                          · rcases hc (col 26) with h26 | h26 | h26
                            · rcases hc (col 9) with h9 | h9 | h9
                              · exact e28 (h9.trans h26.symm)
                              · exact e12 (h3.trans h9.symm)
                              · rcases hc (col 8) with h8 | h8 | h8
                                · exact e26 (h8.trans h19.symm)
                                · rcases hc (col 6) with h6 | h6 | h6
                                  · rcases hc (col 2) with h2 | h2 | h2
                                    · exact e8 (h2.trans h6.symm)
                                    · exact e9 (h2.trans h11.symm)
                                    · rcases hc (col 28) with h28 | h28 | h28
                                      · exact e45 (h17.trans h28.symm)
                                      · rcases hc (col 1) with h1 | h1 | h1
                                        · exact e4 (h1.trans h6.symm)
                                        · exact e7 (h1.trans h28.symm)
                                        · rcases hc (col 20) with h20 | h20 | h20
                                          · exact e51 (h20.trans h26.symm)
                                          · exact e27 (h8.trans h20.symm)
                                          · exact e6 (h1.trans h20.symm)
                                      · exact e11 (h2.trans h28.symm)
                                  · exact e21 (h6.trans h8.symm)
                                  · exact e22 (h6.trans h27.symm)
                                · exact e25 (h8.trans h9.symm)
                            · rcases hc (col 4) with h4 | h4 | h4
                              · exact e0 (h0.trans h4.symm)
                              · exact e17 (h4.trans h26.symm)
                              · rcases hc (col 2) with h2 | h2 | h2
                                · rcases hc (col 6) with h6 | h6 | h6
                                  · exact e8 (h2.trans h6.symm)
                                  · rcases hc (col 8) with h8 | h8 | h8
                                    · exact e26 (h8.trans h19.symm)
                                    · exact e21 (h6.trans h8.symm)
                                    · rcases hc (col 9) with h9 | h9 | h9
                                      · rcases hc (col 20) with h20 | h20 | h20
                                        · rcases hc (col 1) with h1 | h1 | h1
                                          · exact e6 (h1.trans h20.symm)
                                          · exact e4 (h1.trans h6.symm)
                                          · rcases hc (col 28) with h28 | h28 | h28
                                            · exact e11 (h2.trans h28.symm)
                                            · rcases hc (col 22) with h22 | h22 | h22
                                              · rcases hc (col 7) with h7 | h7 | h7
                                                · exact e23 (h7.trans h22.symm)
                                                · exact e24 (h7.trans h26.symm)
                                                · exact e5 (h1.trans h7.symm)
                                              · exact e54 (h22.trans h28.symm)
                                              · exact e43 (h16.trans h22.symm)
                                            · exact e7 (h1.trans h28.symm)
                                        · exact e51 (h20.trans h26.symm)
                                        · exact e27 (h8.trans h20.symm)
                                      · exact e12 (h3.trans h9.symm)
                                      · exact e25 (h8.trans h9.symm)
                                  · exact e22 (h6.trans h27.symm)
                                · exact e9 (h2.trans h11.symm)
                                · rcases hc (col 28) with h28 | h28 | h28
                                  · exact e45 (h17.trans h28.symm)
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · exact e23 (h7.trans h22.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · rcases hc (col 1) with h1 | h1 | h1
                                        · rcases hc (col 6) with h6 | h6 | h6
                                          · exact e4 (h1.trans h6.symm)
                                          · rcases hc (col 8) with h8 | h8 | h8
                                            · exact e26 (h8.trans h19.symm)
                                            · exact e21 (h6.trans h8.symm)
                                            · rcases hc (col 20) with h20 | h20 | h20
                                              · exact e6 (h1.trans h20.symm)
                                              · exact e51 (h20.trans h26.symm)
                                              · exact e27 (h8.trans h20.symm)
                                          · exact e8 (h2.trans h6.symm)
                                        · exact e7 (h1.trans h28.symm)
                                        · exact e5 (h1.trans h7.symm)
                                    · exact e54 (h22.trans h28.symm)
                                    · exact e43 (h16.trans h22.symm)
                                  · exact e11 (h2.trans h28.symm)
                            · exact e55 (h23.trans h26.symm)
                        · exact e40 (h15.trans h29.symm)
                      · exact e39 (h15.trans h25.symm)
                  · rcases hc (col 2) with h2 | h2 | h2
                    · rcases hc (col 6) with h6 | h6 | h6
                      · exact e8 (h2.trans h6.symm)
                      · rcases hc (col 8) with h8 | h8 | h8
                        · exact e26 (h8.trans h19.symm)
                        · exact e21 (h6.trans h8.symm)
                        · rcases hc (col 9) with h9 | h9 | h9
                          · rcases hc (col 26) with h26 | h26 | h26
                            · exact e28 (h9.trans h26.symm)
                            · rcases hc (col 20) with h20 | h20 | h20
                              · rcases hc (col 1) with h1 | h1 | h1
                                · exact e6 (h1.trans h20.symm)
                                · exact e4 (h1.trans h6.symm)
                                · rcases hc (col 28) with h28 | h28 | h28
                                  · exact e11 (h2.trans h28.symm)
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · exact e23 (h7.trans h22.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · exact e5 (h1.trans h7.symm)
                                    · exact e54 (h22.trans h28.symm)
                                    · exact e43 (h16.trans h22.symm)
                                  · exact e7 (h1.trans h28.symm)
                              · exact e51 (h20.trans h26.symm)
                              · exact e27 (h8.trans h20.symm)
                            · rcases hc (col 4) with h4 | h4 | h4
                              · rcases hc (col 10) with h10 | h10 | h10
                                · exact e16 (h4.trans h10.symm)
                                · rcases hc (col 18) with h18 | h18 | h18
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · exact e47 (h18.trans h22.symm)
                                    · rcases hc (col 28) with h28 | h28 | h28
                                      · exact e11 (h2.trans h28.symm)
                                      · exact e54 (h22.trans h28.symm)
                                      · rcases hc (col 1) with h1 | h1 | h1
                                        · rcases hc (col 7) with h7 | h7 | h7
                                          · exact e5 (h1.trans h7.symm)
                                          · exact e23 (h7.trans h22.symm)
                                          · exact e24 (h7.trans h26.symm)
                                        · exact e4 (h1.trans h6.symm)
                                        · exact e7 (h1.trans h28.symm)
                                    · exact e43 (h16.trans h22.symm)
                                  · exact e30 (h10.trans h18.symm)
                                  · exact e48 (h18.trans h26.symm)
                                · exact e18 (h5.trans h10.symm)
                              · exact e0 (h0.trans h4.symm)
                              · exact e17 (h4.trans h26.symm)
                          · exact e12 (h3.trans h9.symm)
                          · exact e25 (h8.trans h9.symm)
                      · exact e22 (h6.trans h27.symm)
                    · exact e9 (h2.trans h11.symm)
                    · rcases hc (col 25) with h25 | h25 | h25
                      · exact e36 (h13.trans h25.symm)
                      · rcases hc (col 28) with h28 | h28 | h28
                        · exact e45 (h17.trans h28.symm)
                        · rcases hc (col 22) with h22 | h22 | h22
                          · rcases hc (col 1) with h1 | h1 | h1
                            · rcases hc (col 6) with h6 | h6 | h6
                              · exact e4 (h1.trans h6.symm)
                              · rcases hc (col 8) with h8 | h8 | h8
                                · exact e26 (h8.trans h19.symm)
                                · exact e21 (h6.trans h8.symm)
                                · rcases hc (col 9) with h9 | h9 | h9
                                  · rcases hc (col 20) with h20 | h20 | h20
                                    · exact e6 (h1.trans h20.symm)
                                    · rcases hc (col 26) with h26 | h26 | h26
                                      · exact e28 (h9.trans h26.symm)
                                      · exact e51 (h20.trans h26.symm)
                                      · rcases hc (col 4) with h4 | h4 | h4
                                        · rcases hc (col 10) with h10 | h10 | h10
                                          · exact e16 (h4.trans h10.symm)
                                          · rcases hc (col 18) with h18 | h18 | h18
                                            · exact e47 (h18.trans h22.symm)
                                            · exact e30 (h10.trans h18.symm)
                                            · exact e48 (h18.trans h26.symm)
                                          · exact e18 (h5.trans h10.symm)
                                        · exact e0 (h0.trans h4.symm)
                                        · exact e17 (h4.trans h26.symm)
                                    · exact e27 (h8.trans h20.symm)
                                  · exact e12 (h3.trans h9.symm)
                                  · exact e25 (h8.trans h9.symm)
                              · exact e8 (h2.trans h6.symm)
                            · exact e7 (h1.trans h28.symm)
                            · rcases hc (col 7) with h7 | h7 | h7
                              · exact e23 (h7.trans h22.symm)
                              · rcases hc (col 26) with h26 | h26 | h26
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · exact e17 (h4.trans h26.symm)
                                  · exact e0 (h0.trans h4.symm)
                                  · rcases hc (col 9) with h9 | h9 | h9
                                    · exact e28 (h9.trans h26.symm)
                                    · exact e12 (h3.trans h9.symm)
                                    · rcases hc (col 8) with h8 | h8 | h8
                                      · exact e26 (h8.trans h19.symm)
                                      · rcases hc (col 20) with h20 | h20 | h20
                                        · exact e51 (h20.trans h26.symm)
                                        · exact e27 (h8.trans h20.symm)
                                        · exact e6 (h1.trans h20.symm)
                                      · exact e25 (h8.trans h9.symm)
                                · exact e24 (h7.trans h26.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · rcases hc (col 10) with h10 | h10 | h10
                                    · exact e16 (h4.trans h10.symm)
                                    · rcases hc (col 18) with h18 | h18 | h18
                                      · exact e47 (h18.trans h22.symm)
                                      · exact e30 (h10.trans h18.symm)
                                      · exact e48 (h18.trans h26.symm)
                                    · exact e18 (h5.trans h10.symm)
                                  · exact e0 (h0.trans h4.symm)
                                  · exact e17 (h4.trans h26.symm)
                              · exact e5 (h1.trans h7.symm)
                          · exact e54 (h22.trans h28.symm)
                          · exact e43 (h16.trans h22.symm)
                        · exact e11 (h2.trans h28.symm)
                      · exact e10 (h2.trans h25.symm)
                  · exact e1 (h0.trans h5.symm)
                · exact e14 (h3.trans h19.symm)
                · exact e49 (h19.trans h27.symm)
            · exact e19 (h5.trans h11.symm)
        · exact e53 (h21.trans h30.symm)
        · exact e42 (h16.trans h21.symm)
    · rcases hc (col 19) with h19 | h19 | h19
      · rcases hc (col 8) with h8 | h8 | h8
        · exact e26 (h8.trans h19.symm)
        · rcases hc (col 9) with h9 | h9 | h9
          · rcases hc (col 26) with h26 | h26 | h26
            · exact e28 (h9.trans h26.symm)
            · rcases hc (col 24) with h24 | h24 | h24
              · rcases hc (col 6) with h6 | h6 | h6
                · rcases hc (col 1) with h1 | h1 | h1
                  · exact e4 (h1.trans h6.symm)
                  · rcases hc (col 28) with h28 | h28 | h28
                    · exact e45 (h17.trans h28.symm)
                    · exact e7 (h1.trans h28.symm)
                    · rcases hc (col 2) with h2 | h2 | h2
                      · exact e8 (h2.trans h6.symm)
                      · rcases hc (col 25) with h25 | h25 | h25
                        · exact e36 (h13.trans h25.symm)
                        · exact e10 (h2.trans h25.symm)
                        · rcases hc (col 11) with h11 | h11 | h11
                          · rcases hc (col 15) with h15 | h15 | h15
                            · exact e33 (h11.trans h15.symm)
                            · rcases hc (col 29) with h29 | h29 | h29
                              · exact e37 (h13.trans h29.symm)
                              · exact e40 (h15.trans h29.symm)
                              · rcases hc (col 23) with h23 | h23 | h23
                                · rcases hc (col 0) with h0 | h0 | h0
                                  · exact e3 (h0.trans h23.symm)
                                  · exact e2 (h0.trans h15.symm)
                                  · rcases hc (col 5) with h5 | h5 | h5
                                    · exact e19 (h5.trans h11.symm)
                                    · rcases hc (col 4) with h4 | h4 | h4
                                      · rcases hc (col 10) with h10 | h10 | h10
                                        · exact e16 (h4.trans h10.symm)
                                        · exact e18 (h5.trans h10.symm)
                                        · rcases hc (col 16) with h16 | h16 | h16
                                          · exact e41 (h16.trans h17.symm)
                                          · rcases hc (col 22) with h22 | h22 | h22
                                            · rcases hc (col 18) with h18 | h18 | h18
                                              · exact e47 (h18.trans h22.symm)
                                              · exact e48 (h18.trans h26.symm)
                                              · exact e30 (h10.trans h18.symm)
                                            · exact e43 (h16.trans h22.symm)
                                            · exact e54 (h22.trans h28.symm)
                                          · exact e29 (h10.trans h16.symm)
                                      · exact e17 (h4.trans h26.symm)
                                      · exact e0 (h0.trans h4.symm)
                                    · exact e1 (h0.trans h5.symm)
                                · exact e55 (h23.trans h26.symm)
                                · exact e56 (h23.trans h29.symm)
                            · exact e39 (h15.trans h25.symm)
                          · exact e9 (h2.trans h11.symm)
                          · rcases hc (col 27) with h27 | h27 | h27
                            · exact e22 (h6.trans h27.symm)
                            · rcases hc (col 5) with h5 | h5 | h5
                              · rcases hc (col 21) with h21 | h21 | h21
                                · exact e20 (h5.trans h21.symm)
                                · exact e52 (h21.trans h27.symm)
                                · rcases hc (col 16) with h16 | h16 | h16
                                  · exact e41 (h16.trans h17.symm)
                                  · rcases hc (col 10) with h10 | h10 | h10
                                    · exact e18 (h5.trans h10.symm)
                                    · exact e29 (h10.trans h16.symm)
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · rcases hc (col 18) with h18 | h18 | h18
                                        · exact e47 (h18.trans h22.symm)
                                        · exact e48 (h18.trans h26.symm)
                                        · exact e30 (h10.trans h18.symm)
                                      · exact e43 (h16.trans h22.symm)
                                      · exact e54 (h22.trans h28.symm)
                                  · exact e42 (h16.trans h21.symm)
                              · rcases hc (col 0) with h0 | h0 | h0
                                · rcases hc (col 15) with h15 | h15 | h15
                                  · exact e2 (h0.trans h15.symm)
                                  · rcases hc (col 29) with h29 | h29 | h29
                                    · exact e37 (h13.trans h29.symm)
                                    · exact e40 (h15.trans h29.symm)
                                    · rcases hc (col 23) with h23 | h23 | h23
                                      · exact e3 (h0.trans h23.symm)
                                      · exact e55 (h23.trans h26.symm)
                                      · exact e56 (h23.trans h29.symm)
                                  · exact e33 (h11.trans h15.symm)
                                · exact e1 (h0.trans h5.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · rcases hc (col 10) with h10 | h10 | h10
                                    · exact e16 (h4.trans h10.symm)
                                    · exact e18 (h5.trans h10.symm)
                                    · rcases hc (col 16) with h16 | h16 | h16
                                      · exact e41 (h16.trans h17.symm)
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e47 (h18.trans h22.symm)
                                          · exact e48 (h18.trans h26.symm)
                                          · exact e30 (h10.trans h18.symm)
                                        · exact e43 (h16.trans h22.symm)
                                        · exact e54 (h22.trans h28.symm)
                                      · exact e29 (h10.trans h16.symm)
                                  · exact e17 (h4.trans h26.symm)
                                  · exact e0 (h0.trans h4.symm)
                              · exact e19 (h5.trans h11.symm)
                            · exact e34 (h11.trans h27.symm)
                      · exact e11 (h2.trans h28.symm)
                  · rcases hc (col 28) with h28 | h28 | h28
                    · exact e45 (h17.trans h28.symm)
                    · rcases hc (col 2) with h2 | h2 | h2
                      · exact e8 (h2.trans h6.symm)
                      · exact e11 (h2.trans h28.symm)
                      · rcases hc (col 25) with h25 | h25 | h25
                        · exact e36 (h13.trans h25.symm)
                        · rcases hc (col 7) with h7 | h7 | h7
                          · rcases hc (col 22) with h22 | h22 | h22
                            · exact e23 (h7.trans h22.symm)
                            · exact e54 (h22.trans h28.symm)
                            · rcases hc (col 16) with h16 | h16 | h16
                              · exact e41 (h16.trans h17.symm)
                              · rcases hc (col 18) with h18 | h18 | h18
                                · rcases hc (col 10) with h10 | h10 | h10
                                  · exact e30 (h10.trans h18.symm)
                                  · exact e29 (h10.trans h16.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · rcases hc (col 20) with h20 | h20 | h20
                                      · rcases hc (col 11) with h11 | h11 | h11
                                        · rcases hc (col 5) with h5 | h5 | h5
                                          · exact e19 (h5.trans h11.symm)
                                          · rcases hc (col 0) with h0 | h0 | h0
                                            · exact e0 (h0.trans h4.symm)
                                            · exact e1 (h0.trans h5.symm)
                                            · rcases hc (col 15) with h15 | h15 | h15
                                              · exact e33 (h11.trans h15.symm)
                                              · exact e39 (h15.trans h25.symm)
                                              · exact e2 (h0.trans h15.symm)
                                          · exact e18 (h5.trans h10.symm)
                                        · rcases hc (col 5) with h5 | h5 | h5
                                          · rcases hc (col 21) with h21 | h21 | h21
                                            · exact e20 (h5.trans h21.symm)
                                            · exact e42 (h16.trans h21.symm)
                                            · rcases hc (col 27) with h27 | h27 | h27
                                              · exact e22 (h6.trans h27.symm)
                                              · exact e34 (h11.trans h27.symm)
                                              · exact e52 (h21.trans h27.symm)
                                          · exact e19 (h5.trans h11.symm)
                                          · exact e18 (h5.trans h10.symm)
                                        · exact e9 (h2.trans h11.symm)
                                      · exact e27 (h8.trans h20.symm)
                                      · exact e6 (h1.trans h20.symm)
                                    · exact e17 (h4.trans h26.symm)
                                    · exact e16 (h4.trans h10.symm)
                                · exact e48 (h18.trans h26.symm)
                                · exact e47 (h18.trans h22.symm)
                              · exact e43 (h16.trans h22.symm)
                          · exact e24 (h7.trans h26.symm)
                          · exact e5 (h1.trans h7.symm)
                        · exact e10 (h2.trans h25.symm)
                    · exact e7 (h1.trans h28.symm)
                · exact e21 (h6.trans h8.symm)
                · rcases hc (col 27) with h27 | h27 | h27
                  · exact e49 (h19.trans h27.symm)
                  · rcases hc (col 11) with h11 | h11 | h11
                    · rcases hc (col 2) with h2 | h2 | h2
                      · exact e9 (h2.trans h11.symm)
                      · rcases hc (col 25) with h25 | h25 | h25
                        · exact e36 (h13.trans h25.symm)
                        · exact e10 (h2.trans h25.symm)
                        · rcases hc (col 15) with h15 | h15 | h15
                          · exact e33 (h11.trans h15.symm)
                          · rcases hc (col 28) with h28 | h28 | h28
                            · exact e45 (h17.trans h28.symm)
                            · exact e11 (h2.trans h28.symm)
                            · rcases hc (col 29) with h29 | h29 | h29
                              · exact e37 (h13.trans h29.symm)
                              · exact e40 (h15.trans h29.symm)
                              · rcases hc (col 23) with h23 | h23 | h23
                                · rcases hc (col 0) with h0 | h0 | h0
                                  · exact e3 (h0.trans h23.symm)
                                  · exact e2 (h0.trans h15.symm)
                                  · rcases hc (col 5) with h5 | h5 | h5
                                    · exact e19 (h5.trans h11.symm)
                                    · rcases hc (col 4) with h4 | h4 | h4
                                      · rcases hc (col 10) with h10 | h10 | h10
                                        · exact e16 (h4.trans h10.symm)
                                        · exact e18 (h5.trans h10.symm)
                                        · rcases hc (col 16) with h16 | h16 | h16
                                          · exact e41 (h16.trans h17.symm)
                                          · rcases hc (col 22) with h22 | h22 | h22
                                            · rcases hc (col 18) with h18 | h18 | h18
                                              · exact e47 (h18.trans h22.symm)
                                              · exact e48 (h18.trans h26.symm)
                                              · exact e30 (h10.trans h18.symm)
                                            · exact e43 (h16.trans h22.symm)
                                            · exact e54 (h22.trans h28.symm)
                                          · exact e29 (h10.trans h16.symm)
                                      · exact e17 (h4.trans h26.symm)
                                      · exact e0 (h0.trans h4.symm)
                                    · exact e1 (h0.trans h5.symm)
                                · exact e55 (h23.trans h26.symm)
                                · exact e56 (h23.trans h29.symm)
                          · exact e39 (h15.trans h25.symm)
                      · exact e8 (h2.trans h6.symm)
                    · exact e34 (h11.trans h27.symm)
                    · rcases hc (col 1) with h1 | h1 | h1
                      · rcases hc (col 7) with h7 | h7 | h7
                        · exact e5 (h1.trans h7.symm)
                        · exact e24 (h7.trans h26.symm)
                        · rcases hc (col 20) with h20 | h20 | h20
                          · exact e6 (h1.trans h20.symm)
                          · exact e27 (h8.trans h20.symm)
                          · rcases hc (col 2) with h2 | h2 | h2
                            · rcases hc (col 5) with h5 | h5 | h5
                              · rcases hc (col 21) with h21 | h21 | h21
                                · exact e20 (h5.trans h21.symm)
                                · exact e52 (h21.trans h27.symm)
                                · rcases hc (col 16) with h16 | h16 | h16
                                  · exact e41 (h16.trans h17.symm)
                                  · rcases hc (col 10) with h10 | h10 | h10
                                    · exact e18 (h5.trans h10.symm)
                                    · exact e29 (h10.trans h16.symm)
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · rcases hc (col 18) with h18 | h18 | h18
                                        · exact e47 (h18.trans h22.symm)
                                        · exact e48 (h18.trans h26.symm)
                                        · exact e30 (h10.trans h18.symm)
                                      · exact e43 (h16.trans h22.symm)
                                      · exact e23 (h7.trans h22.symm)
                                  · exact e42 (h16.trans h21.symm)
                              · rcases hc (col 0) with h0 | h0 | h0
                                · rcases hc (col 15) with h15 | h15 | h15
                                  · exact e2 (h0.trans h15.symm)
                                  · rcases hc (col 25) with h25 | h25 | h25
                                    · exact e10 (h2.trans h25.symm)
                                    · exact e39 (h15.trans h25.symm)
                                    · rcases hc (col 29) with h29 | h29 | h29
                                      · exact e37 (h13.trans h29.symm)
                                      · exact e40 (h15.trans h29.symm)
                                      · rcases hc (col 23) with h23 | h23 | h23
                                        · exact e3 (h0.trans h23.symm)
                                        · exact e55 (h23.trans h26.symm)
                                        · exact e56 (h23.trans h29.symm)
                                  · exact e33 (h11.trans h15.symm)
                                · exact e1 (h0.trans h5.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · rcases hc (col 10) with h10 | h10 | h10
                                    · exact e16 (h4.trans h10.symm)
                                    · exact e18 (h5.trans h10.symm)
                                    · rcases hc (col 16) with h16 | h16 | h16
                                      · exact e41 (h16.trans h17.symm)
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e47 (h18.trans h22.symm)
                                          · exact e48 (h18.trans h26.symm)
                                          · exact e30 (h10.trans h18.symm)
                                        · exact e43 (h16.trans h22.symm)
                                        · exact e23 (h7.trans h22.symm)
                                      · exact e29 (h10.trans h16.symm)
                                  · exact e17 (h4.trans h26.symm)
                                  · exact e0 (h0.trans h4.symm)
                              · exact e19 (h5.trans h11.symm)
                            · rcases hc (col 25) with h25 | h25 | h25
                              · exact e36 (h13.trans h25.symm)
                              · exact e10 (h2.trans h25.symm)
                              · rcases hc (col 28) with h28 | h28 | h28
                                · exact e7 (h1.trans h28.symm)
                                · exact e11 (h2.trans h28.symm)
                                · rcases hc (col 5) with h5 | h5 | h5
                                  · rcases hc (col 21) with h21 | h21 | h21
                                    · exact e20 (h5.trans h21.symm)
                                    · exact e52 (h21.trans h27.symm)
                                    · rcases hc (col 16) with h16 | h16 | h16
                                      · exact e41 (h16.trans h17.symm)
                                      · rcases hc (col 10) with h10 | h10 | h10
                                        · exact e18 (h5.trans h10.symm)
                                        · exact e29 (h10.trans h16.symm)
                                        · rcases hc (col 22) with h22 | h22 | h22
                                          · rcases hc (col 18) with h18 | h18 | h18
                                            · exact e47 (h18.trans h22.symm)
                                            · exact e48 (h18.trans h26.symm)
                                            · exact e30 (h10.trans h18.symm)
                                          · exact e43 (h16.trans h22.symm)
                                          · exact e23 (h7.trans h22.symm)
                                      · exact e42 (h16.trans h21.symm)
                                  · rcases hc (col 0) with h0 | h0 | h0
                                    · rcases hc (col 15) with h15 | h15 | h15
                                      · exact e2 (h0.trans h15.symm)
                                      · rcases hc (col 29) with h29 | h29 | h29
                                        · exact e37 (h13.trans h29.symm)
                                        · exact e40 (h15.trans h29.symm)
                                        · rcases hc (col 23) with h23 | h23 | h23
                                          · exact e3 (h0.trans h23.symm)
                                          · exact e55 (h23.trans h26.symm)
                                          · exact e56 (h23.trans h29.symm)
                                      · exact e33 (h11.trans h15.symm)
                                    · exact e1 (h0.trans h5.symm)
                                    · rcases hc (col 4) with h4 | h4 | h4
                                      · rcases hc (col 10) with h10 | h10 | h10
                                        · exact e16 (h4.trans h10.symm)
                                        · exact e18 (h5.trans h10.symm)
                                        · rcases hc (col 16) with h16 | h16 | h16
                                          · exact e41 (h16.trans h17.symm)
                                          · rcases hc (col 22) with h22 | h22 | h22
                                            · rcases hc (col 18) with h18 | h18 | h18
                                              · exact e47 (h18.trans h22.symm)
                                              · exact e48 (h18.trans h26.symm)
                                              · exact e30 (h10.trans h18.symm)
                                            · exact e43 (h16.trans h22.symm)
                                            · exact e23 (h7.trans h22.symm)
                                          · exact e29 (h10.trans h16.symm)
                                      · exact e17 (h4.trans h26.symm)
                                      · exact e0 (h0.trans h4.symm)
                                  · exact e19 (h5.trans h11.symm)
                            · exact e8 (h2.trans h6.symm)
                      · rcases hc (col 28) with h28 | h28 | h28
                        · exact e45 (h17.trans h28.symm)
                        · exact e7 (h1.trans h28.symm)
                        · rcases hc (col 2) with h2 | h2 | h2
                          · rcases hc (col 5) with h5 | h5 | h5
                            · rcases hc (col 21) with h21 | h21 | h21
                              · exact e20 (h5.trans h21.symm)
                              · exact e52 (h21.trans h27.symm)
                              · rcases hc (col 16) with h16 | h16 | h16
                                · exact e41 (h16.trans h17.symm)
                                · rcases hc (col 10) with h10 | h10 | h10
                                  · exact e18 (h5.trans h10.symm)
                                  · exact e29 (h10.trans h16.symm)
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · rcases hc (col 18) with h18 | h18 | h18
                                      · exact e47 (h18.trans h22.symm)
                                      · exact e48 (h18.trans h26.symm)
                                      · exact e30 (h10.trans h18.symm)
                                    · exact e43 (h16.trans h22.symm)
                                    · exact e54 (h22.trans h28.symm)
                                · exact e42 (h16.trans h21.symm)
                            · rcases hc (col 0) with h0 | h0 | h0
                              · rcases hc (col 15) with h15 | h15 | h15
                                · exact e2 (h0.trans h15.symm)
                                · rcases hc (col 25) with h25 | h25 | h25
                                  · exact e10 (h2.trans h25.symm)
                                  · exact e39 (h15.trans h25.symm)
                                  · rcases hc (col 29) with h29 | h29 | h29
                                    · exact e37 (h13.trans h29.symm)
                                    · exact e40 (h15.trans h29.symm)
                                    · rcases hc (col 23) with h23 | h23 | h23
                                      · exact e3 (h0.trans h23.symm)
                                      · exact e55 (h23.trans h26.symm)
                                      · exact e56 (h23.trans h29.symm)
                                · exact e33 (h11.trans h15.symm)
                              · exact e1 (h0.trans h5.symm)
                              · rcases hc (col 4) with h4 | h4 | h4
                                · rcases hc (col 10) with h10 | h10 | h10
                                  · exact e16 (h4.trans h10.symm)
                                  · exact e18 (h5.trans h10.symm)
                                  · rcases hc (col 16) with h16 | h16 | h16
                                    · exact e41 (h16.trans h17.symm)
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · rcases hc (col 18) with h18 | h18 | h18
                                        · exact e47 (h18.trans h22.symm)
                                        · exact e48 (h18.trans h26.symm)
                                        · exact e30 (h10.trans h18.symm)
                                      · exact e43 (h16.trans h22.symm)
                                      · exact e54 (h22.trans h28.symm)
                                    · exact e29 (h10.trans h16.symm)
                                · exact e17 (h4.trans h26.symm)
                                · exact e0 (h0.trans h4.symm)
                            · exact e19 (h5.trans h11.symm)
                          · rcases hc (col 25) with h25 | h25 | h25
                            · exact e36 (h13.trans h25.symm)
                            · exact e10 (h2.trans h25.symm)
                            · rcases hc (col 5) with h5 | h5 | h5
                              · rcases hc (col 21) with h21 | h21 | h21
                                · exact e20 (h5.trans h21.symm)
                                · exact e52 (h21.trans h27.symm)
                                · rcases hc (col 16) with h16 | h16 | h16
                                  · exact e41 (h16.trans h17.symm)
                                  · rcases hc (col 10) with h10 | h10 | h10
                                    · exact e18 (h5.trans h10.symm)
                                    · exact e29 (h10.trans h16.symm)
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · rcases hc (col 18) with h18 | h18 | h18
                                        · exact e47 (h18.trans h22.symm)
                                        · exact e48 (h18.trans h26.symm)
                                        · exact e30 (h10.trans h18.symm)
                                      · exact e43 (h16.trans h22.symm)
                                      · exact e54 (h22.trans h28.symm)
                                  · exact e42 (h16.trans h21.symm)
                              · rcases hc (col 0) with h0 | h0 | h0
                                · rcases hc (col 15) with h15 | h15 | h15
                                  · exact e2 (h0.trans h15.symm)
                                  · rcases hc (col 29) with h29 | h29 | h29
                                    · exact e37 (h13.trans h29.symm)
                                    · exact e40 (h15.trans h29.symm)
                                    · rcases hc (col 23) with h23 | h23 | h23
                                      · exact e3 (h0.trans h23.symm)
                                      · exact e55 (h23.trans h26.symm)
                                      · exact e56 (h23.trans h29.symm)
                                  · exact e33 (h11.trans h15.symm)
                                · exact e1 (h0.trans h5.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · rcases hc (col 10) with h10 | h10 | h10
                                    · exact e16 (h4.trans h10.symm)
                                    · exact e18 (h5.trans h10.symm)
                                    · rcases hc (col 16) with h16 | h16 | h16
                                      · exact e41 (h16.trans h17.symm)
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e47 (h18.trans h22.symm)
                                          · exact e48 (h18.trans h26.symm)
                                          · exact e30 (h10.trans h18.symm)
                                        · exact e43 (h16.trans h22.symm)
                                        · exact e54 (h22.trans h28.symm)
                                      · exact e29 (h10.trans h16.symm)
                                  · exact e17 (h4.trans h26.symm)
                                  · exact e0 (h0.trans h4.symm)
                              · exact e19 (h5.trans h11.symm)
                          · exact e8 (h2.trans h6.symm)
                      · exact e4 (h1.trans h6.symm)
                  · exact e22 (h6.trans h27.symm)
              · exact e57 (h24.trans h26.symm)
              · exact e15 (h3.trans h24.symm)
            · rcases hc (col 20) with h20 | h20 | h20
              · rcases hc (col 1) with h1 | h1 | h1
                · exact e6 (h1.trans h20.symm)
                · rcases hc (col 28) with h28 | h28 | h28
                  · exact e45 (h17.trans h28.symm)
                  · exact e7 (h1.trans h28.symm)
                  · rcases hc (col 7) with h7 | h7 | h7
                    · rcases hc (col 22) with h22 | h22 | h22
                      · exact e23 (h7.trans h22.symm)
                      · rcases hc (col 16) with h16 | h16 | h16
                        · exact e41 (h16.trans h17.symm)
                        · exact e43 (h16.trans h22.symm)
                        · rcases hc (col 21) with h21 | h21 | h21
                          · rcases hc (col 18) with h18 | h18 | h18
                            · rcases hc (col 10) with h10 | h10 | h10
                              · exact e30 (h10.trans h18.symm)
                              · rcases hc (col 5) with h5 | h5 | h5
                                · exact e20 (h5.trans h21.symm)
                                · exact e18 (h5.trans h10.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · rcases hc (col 0) with h0 | h0 | h0
                                    · exact e0 (h0.trans h4.symm)
                                    · rcases hc (col 23) with h23 | h23 | h23
                                      · rcases hc (col 11) with h11 | h11 | h11
                                        · rcases hc (col 2) with h2 | h2 | h2
                                          · exact e9 (h2.trans h11.symm)
                                          · rcases hc (col 15) with h15 | h15 | h15
                                            · exact e33 (h11.trans h15.symm)
                                            · exact e2 (h0.trans h15.symm)
                                            · rcases hc (col 25) with h25 | h25 | h25
                                              · exact e36 (h13.trans h25.symm)
                                              · exact e10 (h2.trans h25.symm)
                                              · exact e39 (h15.trans h25.symm)
                                          · exact e11 (h2.trans h28.symm)
                                        · rcases hc (col 2) with h2 | h2 | h2
                                          · rcases hc (col 6) with h6 | h6 | h6
                                            · exact e8 (h2.trans h6.symm)
                                            · exact e4 (h1.trans h6.symm)
                                            · rcases hc (col 27) with h27 | h27 | h27
                                              · exact e49 (h19.trans h27.symm)
                                              · exact e34 (h11.trans h27.symm)
                                              · exact e22 (h6.trans h27.symm)
                                          · exact e9 (h2.trans h11.symm)
                                          · exact e11 (h2.trans h28.symm)
                                        · exact e19 (h5.trans h11.symm)
                                      · exact e3 (h0.trans h23.symm)
                                      · exact e55 (h23.trans h26.symm)
                                    · exact e1 (h0.trans h5.symm)
                                  · exact e16 (h4.trans h10.symm)
                                  · exact e17 (h4.trans h26.symm)
                              · exact e29 (h10.trans h16.symm)
                            · exact e47 (h18.trans h22.symm)
                            · exact e48 (h18.trans h26.symm)
                          · exact e53 (h21.trans h30.symm)
                          · exact e42 (h16.trans h21.symm)
                      · exact e54 (h22.trans h28.symm)
                    · exact e5 (h1.trans h7.symm)
                    · exact e24 (h7.trans h26.symm)
                · rcases hc (col 6) with h6 | h6 | h6
                  · rcases hc (col 28) with h28 | h28 | h28
                    · exact e45 (h17.trans h28.symm)
                    · rcases hc (col 2) with h2 | h2 | h2
                      · exact e8 (h2.trans h6.symm)
                      · exact e11 (h2.trans h28.symm)
                      · rcases hc (col 25) with h25 | h25 | h25
                        · exact e36 (h13.trans h25.symm)
                        · rcases hc (col 11) with h11 | h11 | h11
                          · rcases hc (col 15) with h15 | h15 | h15
                            · exact e33 (h11.trans h15.symm)
                            · exact e39 (h15.trans h25.symm)
                            · rcases hc (col 29) with h29 | h29 | h29
                              · exact e37 (h13.trans h29.symm)
                              · rcases hc (col 23) with h23 | h23 | h23
                                · rcases hc (col 0) with h0 | h0 | h0
                                  · exact e3 (h0.trans h23.symm)
                                  · rcases hc (col 5) with h5 | h5 | h5
                                    · exact e19 (h5.trans h11.symm)
                                    · exact e1 (h0.trans h5.symm)
                                    · rcases hc (col 21) with h21 | h21 | h21
                                      · rcases hc (col 4) with h4 | h4 | h4
                                        · rcases hc (col 10) with h10 | h10 | h10
                                          · exact e16 (h4.trans h10.symm)
                                          · rcases hc (col 16) with h16 | h16 | h16
                                            · exact e41 (h16.trans h17.symm)
                                            · exact e29 (h10.trans h16.symm)
                                            · rcases hc (col 22) with h22 | h22 | h22
                                              · rcases hc (col 18) with h18 | h18 | h18
                                                · exact e47 (h18.trans h22.symm)
                                                · exact e30 (h10.trans h18.symm)
                                                · exact e48 (h18.trans h26.symm)
                                              · exact e54 (h22.trans h28.symm)
                                              · exact e43 (h16.trans h22.symm)
                                          · exact e18 (h5.trans h10.symm)
                                        · exact e0 (h0.trans h4.symm)
                                        · exact e17 (h4.trans h26.symm)
                                      · exact e53 (h21.trans h30.symm)
                                      · exact e20 (h5.trans h21.symm)
                                  · exact e2 (h0.trans h15.symm)
                                · exact e56 (h23.trans h29.symm)
                                · exact e55 (h23.trans h26.symm)
                              · exact e40 (h15.trans h29.symm)
                          · rcases hc (col 27) with h27 | h27 | h27
                            · exact e22 (h6.trans h27.symm)
                            · exact e34 (h11.trans h27.symm)
                            · rcases hc (col 21) with h21 | h21 | h21
                              · rcases hc (col 5) with h5 | h5 | h5
                                · exact e20 (h5.trans h21.symm)
                                · exact e19 (h5.trans h11.symm)
                                · rcases hc (col 0) with h0 | h0 | h0
                                  · rcases hc (col 15) with h15 | h15 | h15
                                    · exact e2 (h0.trans h15.symm)
                                    · exact e33 (h11.trans h15.symm)
                                    · rcases hc (col 29) with h29 | h29 | h29
                                      · exact e37 (h13.trans h29.symm)
                                      · rcases hc (col 23) with h23 | h23 | h23
                                        · exact e3 (h0.trans h23.symm)
                                        · exact e56 (h23.trans h29.symm)
                                        · exact e55 (h23.trans h26.symm)
                                      · exact e40 (h15.trans h29.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · rcases hc (col 10) with h10 | h10 | h10
                                      · exact e16 (h4.trans h10.symm)
                                      · rcases hc (col 16) with h16 | h16 | h16
                                        · exact e41 (h16.trans h17.symm)
                                        · exact e29 (h10.trans h16.symm)
                                        · rcases hc (col 22) with h22 | h22 | h22
                                          · rcases hc (col 18) with h18 | h18 | h18
                                            · exact e47 (h18.trans h22.symm)
                                            · exact e30 (h10.trans h18.symm)
                                            · exact e48 (h18.trans h26.symm)
                                          · exact e54 (h22.trans h28.symm)
                                          · exact e43 (h16.trans h22.symm)
                                      · exact e18 (h5.trans h10.symm)
                                    · exact e0 (h0.trans h4.symm)
                                    · exact e17 (h4.trans h26.symm)
                                  · exact e1 (h0.trans h5.symm)
                              · exact e53 (h21.trans h30.symm)
                              · exact e52 (h21.trans h27.symm)
                          · exact e9 (h2.trans h11.symm)
                        · exact e10 (h2.trans h25.symm)
                    · exact e7 (h1.trans h28.symm)
                  · exact e21 (h6.trans h8.symm)
                  · exact e4 (h1.trans h6.symm)
              · exact e27 (h8.trans h20.symm)
              · exact e51 (h20.trans h26.symm)
          · exact e25 (h8.trans h9.symm)
          · exact e12 (h3.trans h9.symm)
        · rcases hc (col 6) with h6 | h6 | h6
          · rcases hc (col 1) with h1 | h1 | h1
            · exact e4 (h1.trans h6.symm)
            · rcases hc (col 28) with h28 | h28 | h28
              · exact e45 (h17.trans h28.symm)
              · exact e7 (h1.trans h28.symm)
              · rcases hc (col 2) with h2 | h2 | h2
                · exact e8 (h2.trans h6.symm)
                · rcases hc (col 25) with h25 | h25 | h25
                  · exact e36 (h13.trans h25.symm)
                  · exact e10 (h2.trans h25.symm)
                  · rcases hc (col 20) with h20 | h20 | h20
                    · rcases hc (col 26) with h26 | h26 | h26
                      · exact e51 (h20.trans h26.symm)
                      · rcases hc (col 9) with h9 | h9 | h9
                        · rcases hc (col 24) with h24 | h24 | h24
                          · rcases hc (col 11) with h11 | h11 | h11
                            · rcases hc (col 15) with h15 | h15 | h15
                              · exact e33 (h11.trans h15.symm)
                              · rcases hc (col 29) with h29 | h29 | h29
                                · exact e37 (h13.trans h29.symm)
                                · exact e40 (h15.trans h29.symm)
                                · rcases hc (col 23) with h23 | h23 | h23
                                  · rcases hc (col 0) with h0 | h0 | h0
                                    · exact e3 (h0.trans h23.symm)
                                    · exact e2 (h0.trans h15.symm)
                                    · rcases hc (col 5) with h5 | h5 | h5
                                      · exact e19 (h5.trans h11.symm)
                                      · rcases hc (col 4) with h4 | h4 | h4
                                        · rcases hc (col 10) with h10 | h10 | h10
                                          · exact e16 (h4.trans h10.symm)
                                          · exact e18 (h5.trans h10.symm)
                                          · rcases hc (col 16) with h16 | h16 | h16
                                            · exact e41 (h16.trans h17.symm)
                                            · rcases hc (col 22) with h22 | h22 | h22
                                              · rcases hc (col 18) with h18 | h18 | h18
                                                · exact e47 (h18.trans h22.symm)
                                                · exact e48 (h18.trans h26.symm)
                                                · exact e30 (h10.trans h18.symm)
                                              · exact e43 (h16.trans h22.symm)
                                              · exact e54 (h22.trans h28.symm)
                                            · exact e29 (h10.trans h16.symm)
                                        · exact e17 (h4.trans h26.symm)
                                        · exact e0 (h0.trans h4.symm)
                                      · exact e1 (h0.trans h5.symm)
                                  · exact e55 (h23.trans h26.symm)
                                  · exact e56 (h23.trans h29.symm)
                              · exact e39 (h15.trans h25.symm)
                            · exact e9 (h2.trans h11.symm)
                            · rcases hc (col 27) with h27 | h27 | h27
                              · exact e22 (h6.trans h27.symm)
                              · rcases hc (col 5) with h5 | h5 | h5
                                · rcases hc (col 21) with h21 | h21 | h21
                                  · exact e20 (h5.trans h21.symm)
                                  · exact e52 (h21.trans h27.symm)
                                  · rcases hc (col 16) with h16 | h16 | h16
                                    · exact e41 (h16.trans h17.symm)
                                    · rcases hc (col 10) with h10 | h10 | h10
                                      · exact e18 (h5.trans h10.symm)
                                      · exact e29 (h10.trans h16.symm)
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e47 (h18.trans h22.symm)
                                          · exact e48 (h18.trans h26.symm)
                                          · exact e30 (h10.trans h18.symm)
                                        · exact e43 (h16.trans h22.symm)
                                        · exact e54 (h22.trans h28.symm)
                                    · exact e42 (h16.trans h21.symm)
                                · rcases hc (col 0) with h0 | h0 | h0
                                  · rcases hc (col 15) with h15 | h15 | h15
                                    · exact e2 (h0.trans h15.symm)
                                    · rcases hc (col 29) with h29 | h29 | h29
                                      · exact e37 (h13.trans h29.symm)
                                      · exact e40 (h15.trans h29.symm)
                                      · rcases hc (col 23) with h23 | h23 | h23
                                        · exact e3 (h0.trans h23.symm)
                                        · exact e55 (h23.trans h26.symm)
                                        · exact e56 (h23.trans h29.symm)
                                    · exact e33 (h11.trans h15.symm)
                                  · exact e1 (h0.trans h5.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · rcases hc (col 10) with h10 | h10 | h10
                                      · exact e16 (h4.trans h10.symm)
                                      · exact e18 (h5.trans h10.symm)
                                      · rcases hc (col 16) with h16 | h16 | h16
                                        · exact e41 (h16.trans h17.symm)
                                        · rcases hc (col 22) with h22 | h22 | h22
                                          · rcases hc (col 18) with h18 | h18 | h18
                                            · exact e47 (h18.trans h22.symm)
                                            · exact e48 (h18.trans h26.symm)
                                            · exact e30 (h10.trans h18.symm)
                                          · exact e43 (h16.trans h22.symm)
                                          · exact e54 (h22.trans h28.symm)
                                        · exact e29 (h10.trans h16.symm)
                                    · exact e17 (h4.trans h26.symm)
                                    · exact e0 (h0.trans h4.symm)
                                · exact e19 (h5.trans h11.symm)
                              · exact e34 (h11.trans h27.symm)
                          · exact e57 (h24.trans h26.symm)
                          · exact e15 (h3.trans h24.symm)
                        · exact e28 (h9.trans h26.symm)
                        · exact e12 (h3.trans h9.symm)
                      · rcases hc (col 7) with h7 | h7 | h7
                        · rcases hc (col 22) with h22 | h22 | h22
                          · exact e23 (h7.trans h22.symm)
                          · rcases hc (col 16) with h16 | h16 | h16
                            · exact e41 (h16.trans h17.symm)
                            · exact e43 (h16.trans h22.symm)
                            · rcases hc (col 21) with h21 | h21 | h21
                              · rcases hc (col 18) with h18 | h18 | h18
                                · rcases hc (col 10) with h10 | h10 | h10
                                  · exact e30 (h10.trans h18.symm)
                                  · rcases hc (col 5) with h5 | h5 | h5
                                    · exact e20 (h5.trans h21.symm)
                                    · exact e18 (h5.trans h10.symm)
                                    · rcases hc (col 11) with h11 | h11 | h11
                                      · rcases hc (col 15) with h15 | h15 | h15
                                        · exact e33 (h11.trans h15.symm)
                                        · rcases hc (col 0) with h0 | h0 | h0
                                          · rcases hc (col 4) with h4 | h4 | h4
                                            · exact e0 (h0.trans h4.symm)
                                            · exact e16 (h4.trans h10.symm)
                                            · exact e17 (h4.trans h26.symm)
                                          · exact e2 (h0.trans h15.symm)
                                          · exact e1 (h0.trans h5.symm)
                                        · exact e39 (h15.trans h25.symm)
                                      · exact e9 (h2.trans h11.symm)
                                      · exact e19 (h5.trans h11.symm)
                                  · exact e29 (h10.trans h16.symm)
                                · exact e47 (h18.trans h22.symm)
                                · exact e48 (h18.trans h26.symm)
                              · exact e53 (h21.trans h30.symm)
                              · exact e42 (h16.trans h21.symm)
                          · exact e54 (h22.trans h28.symm)
                        · exact e5 (h1.trans h7.symm)
                        · exact e24 (h7.trans h26.symm)
                    · exact e6 (h1.trans h20.symm)
                    · exact e27 (h8.trans h20.symm)
                · exact e11 (h2.trans h28.symm)
            · rcases hc (col 28) with h28 | h28 | h28
              · exact e45 (h17.trans h28.symm)
              · rcases hc (col 2) with h2 | h2 | h2
                · exact e8 (h2.trans h6.symm)
                · exact e11 (h2.trans h28.symm)
                · rcases hc (col 25) with h25 | h25 | h25
                  · exact e36 (h13.trans h25.symm)
                  · rcases hc (col 11) with h11 | h11 | h11
                    · rcases hc (col 15) with h15 | h15 | h15
                      · exact e33 (h11.trans h15.symm)
                      · exact e39 (h15.trans h25.symm)
                      · rcases hc (col 29) with h29 | h29 | h29
                        · exact e37 (h13.trans h29.symm)
                        · rcases hc (col 24) with h24 | h24 | h24
                          · rcases hc (col 26) with h26 | h26 | h26
                            · exact e57 (h24.trans h26.symm)
                            · rcases hc (col 7) with h7 | h7 | h7
                              · rcases hc (col 22) with h22 | h22 | h22
                                · exact e23 (h7.trans h22.symm)
                                · exact e54 (h22.trans h28.symm)
                                · rcases hc (col 16) with h16 | h16 | h16
                                  · exact e41 (h16.trans h17.symm)
                                  · rcases hc (col 9) with h9 | h9 | h9
                                    · rcases hc (col 18) with h18 | h18 | h18
                                      · rcases hc (col 10) with h10 | h10 | h10
                                        · exact e30 (h10.trans h18.symm)
                                        · exact e29 (h10.trans h16.symm)
                                        · rcases hc (col 5) with h5 | h5 | h5
                                          · exact e19 (h5.trans h11.symm)
                                          · rcases hc (col 0) with h0 | h0 | h0
                                            · rcases hc (col 4) with h4 | h4 | h4
                                              · exact e0 (h0.trans h4.symm)
                                              · exact e17 (h4.trans h26.symm)
                                              · exact e16 (h4.trans h10.symm)
                                            · exact e1 (h0.trans h5.symm)
                                            · exact e2 (h0.trans h15.symm)
                                          · exact e18 (h5.trans h10.symm)
                                      · exact e48 (h18.trans h26.symm)
                                      · exact e47 (h18.trans h22.symm)
                                    · exact e28 (h9.trans h26.symm)
                                    · exact e12 (h3.trans h9.symm)
                                  · exact e43 (h16.trans h22.symm)
                              · exact e24 (h7.trans h26.symm)
                              · exact e5 (h1.trans h7.symm)
                            · rcases hc (col 23) with h23 | h23 | h23
                              · rcases hc (col 0) with h0 | h0 | h0
                                · exact e3 (h0.trans h23.symm)
                                · rcases hc (col 5) with h5 | h5 | h5
                                  · exact e19 (h5.trans h11.symm)
                                  · exact e1 (h0.trans h5.symm)
                                  · rcases hc (col 21) with h21 | h21 | h21
                                    · rcases hc (col 4) with h4 | h4 | h4
                                      · rcases hc (col 10) with h10 | h10 | h10
                                        · exact e16 (h4.trans h10.symm)
                                        · rcases hc (col 16) with h16 | h16 | h16
                                          · exact e41 (h16.trans h17.symm)
                                          · exact e29 (h10.trans h16.symm)
                                          · rcases hc (col 22) with h22 | h22 | h22
                                            · rcases hc (col 18) with h18 | h18 | h18
                                              · exact e47 (h18.trans h22.symm)
                                              · exact e30 (h10.trans h18.symm)
                                              · exact e48 (h18.trans h26.symm)
                                            · exact e54 (h22.trans h28.symm)
                                            · exact e43 (h16.trans h22.symm)
                                        · exact e18 (h5.trans h10.symm)
                                      · exact e0 (h0.trans h4.symm)
                                      · exact e17 (h4.trans h26.symm)
                                    · exact e53 (h21.trans h30.symm)
                                    · exact e20 (h5.trans h21.symm)
                                · exact e2 (h0.trans h15.symm)
                              · exact e56 (h23.trans h29.symm)
                              · exact e55 (h23.trans h26.symm)
                          · exact e58 (h24.trans h29.symm)
                          · exact e15 (h3.trans h24.symm)
                        · exact e40 (h15.trans h29.symm)
                    · rcases hc (col 27) with h27 | h27 | h27
                      · exact e22 (h6.trans h27.symm)
                      · exact e34 (h11.trans h27.symm)
                      · rcases hc (col 21) with h21 | h21 | h21
                        · rcases hc (col 5) with h5 | h5 | h5
                          · exact e20 (h5.trans h21.symm)
                          · exact e19 (h5.trans h11.symm)
                          · rcases hc (col 0) with h0 | h0 | h0
                            · rcases hc (col 15) with h15 | h15 | h15
                              · exact e2 (h0.trans h15.symm)
                              · exact e33 (h11.trans h15.symm)
                              · rcases hc (col 29) with h29 | h29 | h29
                                · exact e37 (h13.trans h29.symm)
                                · rcases hc (col 23) with h23 | h23 | h23
                                  · exact e3 (h0.trans h23.symm)
                                  · exact e56 (h23.trans h29.symm)
                                  · rcases hc (col 24) with h24 | h24 | h24
                                    · rcases hc (col 26) with h26 | h26 | h26
                                      · exact e57 (h24.trans h26.symm)
                                      · rcases hc (col 4) with h4 | h4 | h4
                                        · exact e0 (h0.trans h4.symm)
                                        · exact e17 (h4.trans h26.symm)
                                        · rcases hc (col 7) with h7 | h7 | h7
                                          · rcases hc (col 22) with h22 | h22 | h22
                                            · exact e23 (h7.trans h22.symm)
                                            · exact e54 (h22.trans h28.symm)
                                            · rcases hc (col 16) with h16 | h16 | h16
                                              · exact e41 (h16.trans h17.symm)
                                              · rcases hc (col 10) with h10 | h10 | h10
                                                · rcases hc (col 18) with h18 | h18 | h18
                                                  · exact e30 (h10.trans h18.symm)
                                                  · exact e48 (h18.trans h26.symm)
                                                  · exact e47 (h18.trans h22.symm)
                                                · exact e29 (h10.trans h16.symm)
                                                · exact e16 (h4.trans h10.symm)
                                              · exact e43 (h16.trans h22.symm)
                                          · exact e24 (h7.trans h26.symm)
                                          · exact e5 (h1.trans h7.symm)
                                      · exact e55 (h23.trans h26.symm)
                                    · exact e58 (h24.trans h29.symm)
                                    · exact e15 (h3.trans h24.symm)
                                · exact e40 (h15.trans h29.symm)
                            · rcases hc (col 10) with h10 | h10 | h10
                              · rcases hc (col 4) with h4 | h4 | h4
                                · exact e16 (h4.trans h10.symm)
                                · exact e0 (h0.trans h4.symm)
                                · rcases hc (col 26) with h26 | h26 | h26
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · exact e24 (h7.trans h26.symm)
                                    · rcases hc (col 9) with h9 | h9 | h9
                                      · exact e28 (h9.trans h26.symm)
                                      · rcases hc (col 20) with h20 | h20 | h20
                                        · exact e51 (h20.trans h26.symm)
                                        · rcases hc (col 23) with h23 | h23 | h23
                                          · exact e55 (h23.trans h26.symm)
                                          · exact e3 (h0.trans h23.symm)
                                          · rcases hc (col 29) with h29 | h29 | h29
                                            · exact e37 (h13.trans h29.symm)
                                            · rcases hc (col 24) with h24 | h24 | h24
                                              · exact e57 (h24.trans h26.symm)
                                              · exact e58 (h24.trans h29.symm)
                                              · exact e15 (h3.trans h24.symm)
                                            · exact e56 (h23.trans h29.symm)
                                        · exact e6 (h1.trans h20.symm)
                                      · exact e12 (h3.trans h9.symm)
                                    · exact e5 (h1.trans h7.symm)
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · exact e23 (h7.trans h22.symm)
                                      · exact e54 (h22.trans h28.symm)
                                      · rcases hc (col 18) with h18 | h18 | h18
                                        · exact e30 (h10.trans h18.symm)
                                        · exact e48 (h18.trans h26.symm)
                                        · exact e47 (h18.trans h22.symm)
                                    · exact e24 (h7.trans h26.symm)
                                    · exact e5 (h1.trans h7.symm)
                                  · exact e17 (h4.trans h26.symm)
                              · rcases hc (col 16) with h16 | h16 | h16
                                · exact e41 (h16.trans h17.symm)
                                · exact e29 (h10.trans h16.symm)
                                · rcases hc (col 22) with h22 | h22 | h22
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · exact e23 (h7.trans h22.symm)
                                    · rcases hc (col 18) with h18 | h18 | h18
                                      · exact e47 (h18.trans h22.symm)
                                      · exact e30 (h10.trans h18.symm)
                                      · rcases hc (col 26) with h26 | h26 | h26
                                        · rcases hc (col 4) with h4 | h4 | h4
                                          · exact e17 (h4.trans h26.symm)
                                          · exact e0 (h0.trans h4.symm)
                                          · rcases hc (col 9) with h9 | h9 | h9
                                            · exact e28 (h9.trans h26.symm)
                                            · rcases hc (col 20) with h20 | h20 | h20
                                              · exact e51 (h20.trans h26.symm)
                                              · rcases hc (col 23) with h23 | h23 | h23
                                                · exact e55 (h23.trans h26.symm)
                                                · exact e3 (h0.trans h23.symm)
                                                · rcases hc (col 29) with h29 | h29 | h29
                                                  · exact e37 (h13.trans h29.symm)
                                                  · rcases hc (col 24) with h24 | h24 | h24
                                                    · exact e57 (h24.trans h26.symm)
                                                    · exact e58 (h24.trans h29.symm)
                                                    · exact e15 (h3.trans h24.symm)
                                                  · exact e56 (h23.trans h29.symm)
                                              · exact e6 (h1.trans h20.symm)
                                            · exact e12 (h3.trans h9.symm)
                                        · exact e24 (h7.trans h26.symm)
                                        · exact e48 (h18.trans h26.symm)
                                    · exact e5 (h1.trans h7.symm)
                                  · exact e54 (h22.trans h28.symm)
                                  · exact e43 (h16.trans h22.symm)
                              · exact e18 (h5.trans h10.symm)
                            · exact e1 (h0.trans h5.symm)
                        · exact e53 (h21.trans h30.symm)
                        · exact e52 (h21.trans h27.symm)
                    · exact e9 (h2.trans h11.symm)
                  · exact e10 (h2.trans h25.symm)
              · exact e7 (h1.trans h28.symm)
          · rcases hc (col 27) with h27 | h27 | h27
            · exact e49 (h19.trans h27.symm)
            · exact e22 (h6.trans h27.symm)
            · rcases hc (col 21) with h21 | h21 | h21
              · rcases hc (col 11) with h11 | h11 | h11
                · rcases hc (col 2) with h2 | h2 | h2
                  · exact e9 (h2.trans h11.symm)
                  · exact e8 (h2.trans h6.symm)
                  · rcases hc (col 25) with h25 | h25 | h25
                    · exact e36 (h13.trans h25.symm)
                    · rcases hc (col 15) with h15 | h15 | h15
                      · exact e33 (h11.trans h15.symm)
                      · exact e39 (h15.trans h25.symm)
                      · rcases hc (col 28) with h28 | h28 | h28
                        · exact e45 (h17.trans h28.symm)
                        · rcases hc (col 29) with h29 | h29 | h29
                          · exact e37 (h13.trans h29.symm)
                          · rcases hc (col 24) with h24 | h24 | h24
                            · rcases hc (col 26) with h26 | h26 | h26
                              · exact e57 (h24.trans h26.symm)
                              · rcases hc (col 9) with h9 | h9 | h9
                                · rcases hc (col 20) with h20 | h20 | h20
                                  · rcases hc (col 1) with h1 | h1 | h1
                                    · exact e6 (h1.trans h20.symm)
                                    · exact e4 (h1.trans h6.symm)
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · exact e23 (h7.trans h22.symm)
                                        · exact e54 (h22.trans h28.symm)
                                        · rcases hc (col 16) with h16 | h16 | h16
                                          · exact e41 (h16.trans h17.symm)
                                          · rcases hc (col 18) with h18 | h18 | h18
                                            · rcases hc (col 10) with h10 | h10 | h10
                                              · exact e30 (h10.trans h18.symm)
                                              · exact e29 (h10.trans h16.symm)
                                              · rcases hc (col 5) with h5 | h5 | h5
                                                · exact e19 (h5.trans h11.symm)
                                                · rcases hc (col 0) with h0 | h0 | h0
                                                  · rcases hc (col 4) with h4 | h4 | h4
                                                    · exact e0 (h0.trans h4.symm)
                                                    · exact e17 (h4.trans h26.symm)
                                                    · exact e16 (h4.trans h10.symm)
                                                  · exact e1 (h0.trans h5.symm)
                                                  · exact e2 (h0.trans h15.symm)
                                                · exact e18 (h5.trans h10.symm)
                                            · exact e48 (h18.trans h26.symm)
                                            · exact e47 (h18.trans h22.symm)
                                          · exact e43 (h16.trans h22.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · exact e5 (h1.trans h7.symm)
                                  · exact e51 (h20.trans h26.symm)
                                  · exact e27 (h8.trans h20.symm)
                                · exact e28 (h9.trans h26.symm)
                                · exact e12 (h3.trans h9.symm)
                              · rcases hc (col 23) with h23 | h23 | h23
                                · rcases hc (col 0) with h0 | h0 | h0
                                  · exact e3 (h0.trans h23.symm)
                                  · rcases hc (col 5) with h5 | h5 | h5
                                    · exact e19 (h5.trans h11.symm)
                                    · exact e1 (h0.trans h5.symm)
                                    · rcases hc (col 4) with h4 | h4 | h4
                                      · rcases hc (col 10) with h10 | h10 | h10
                                        · exact e16 (h4.trans h10.symm)
                                        · rcases hc (col 16) with h16 | h16 | h16
                                          · exact e41 (h16.trans h17.symm)
                                          · exact e29 (h10.trans h16.symm)
                                          · rcases hc (col 22) with h22 | h22 | h22
                                            · rcases hc (col 18) with h18 | h18 | h18
                                              · exact e47 (h18.trans h22.symm)
                                              · exact e30 (h10.trans h18.symm)
                                              · exact e48 (h18.trans h26.symm)
                                            · exact e54 (h22.trans h28.symm)
                                            · exact e43 (h16.trans h22.symm)
                                        · exact e18 (h5.trans h10.symm)
                                      · exact e0 (h0.trans h4.symm)
                                      · exact e17 (h4.trans h26.symm)
                                  · exact e2 (h0.trans h15.symm)
                                · exact e56 (h23.trans h29.symm)
                                · exact e55 (h23.trans h26.symm)
                            · exact e58 (h24.trans h29.symm)
                            · exact e15 (h3.trans h24.symm)
                          · exact e40 (h15.trans h29.symm)
                        · exact e11 (h2.trans h28.symm)
                    · exact e10 (h2.trans h25.symm)
                · rcases hc (col 5) with h5 | h5 | h5
                  · exact e20 (h5.trans h21.symm)
                  · exact e19 (h5.trans h11.symm)
                  · rcases hc (col 0) with h0 | h0 | h0
                    · rcases hc (col 15) with h15 | h15 | h15
                      · exact e2 (h0.trans h15.symm)
                      · exact e33 (h11.trans h15.symm)
                      · rcases hc (col 25) with h25 | h25 | h25
                        · exact e36 (h13.trans h25.symm)
                        · rcases hc (col 29) with h29 | h29 | h29
                          · exact e37 (h13.trans h29.symm)
                          · rcases hc (col 23) with h23 | h23 | h23
                            · exact e3 (h0.trans h23.symm)
                            · exact e56 (h23.trans h29.symm)
                            · rcases hc (col 24) with h24 | h24 | h24
                              · rcases hc (col 26) with h26 | h26 | h26
                                · exact e57 (h24.trans h26.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · exact e0 (h0.trans h4.symm)
                                  · exact e17 (h4.trans h26.symm)
                                  · rcases hc (col 9) with h9 | h9 | h9
                                    · rcases hc (col 20) with h20 | h20 | h20
                                      · rcases hc (col 1) with h1 | h1 | h1
                                        · exact e6 (h1.trans h20.symm)
                                        · exact e4 (h1.trans h6.symm)
                                        · rcases hc (col 28) with h28 | h28 | h28
                                          · exact e45 (h17.trans h28.symm)
                                          · rcases hc (col 7) with h7 | h7 | h7
                                            · rcases hc (col 22) with h22 | h22 | h22
                                              · exact e23 (h7.trans h22.symm)
                                              · exact e54 (h22.trans h28.symm)
                                              · rcases hc (col 16) with h16 | h16 | h16
                                                · exact e41 (h16.trans h17.symm)
                                                · rcases hc (col 10) with h10 | h10 | h10
                                                  · rcases hc (col 18) with h18 | h18 | h18
                                                    · exact e30 (h10.trans h18.symm)
                                                    · exact e48 (h18.trans h26.symm)
                                                    · exact e47 (h18.trans h22.symm)
                                                  · exact e29 (h10.trans h16.symm)
                                                  · exact e16 (h4.trans h10.symm)
                                                · exact e43 (h16.trans h22.symm)
                                            · exact e24 (h7.trans h26.symm)
                                            · exact e5 (h1.trans h7.symm)
                                          · exact e7 (h1.trans h28.symm)
                                      · exact e51 (h20.trans h26.symm)
                                      · exact e27 (h8.trans h20.symm)
                                    · exact e28 (h9.trans h26.symm)
                                    · exact e12 (h3.trans h9.symm)
                                · exact e55 (h23.trans h26.symm)
                              · exact e58 (h24.trans h29.symm)
                              · exact e15 (h3.trans h24.symm)
                          · exact e40 (h15.trans h29.symm)
                        · exact e39 (h15.trans h25.symm)
                    · rcases hc (col 1) with h1 | h1 | h1
                      · rcases hc (col 20) with h20 | h20 | h20
                        · exact e6 (h1.trans h20.symm)
                        · rcases hc (col 26) with h26 | h26 | h26
                          · rcases hc (col 4) with h4 | h4 | h4
                            · exact e17 (h4.trans h26.symm)
                            · exact e0 (h0.trans h4.symm)
                            · rcases hc (col 9) with h9 | h9 | h9
                              · exact e28 (h9.trans h26.symm)
                              · rcases hc (col 23) with h23 | h23 | h23
                                · exact e55 (h23.trans h26.symm)
                                · exact e3 (h0.trans h23.symm)
                                · rcases hc (col 29) with h29 | h29 | h29
                                  · exact e37 (h13.trans h29.symm)
                                  · rcases hc (col 24) with h24 | h24 | h24
                                    · exact e57 (h24.trans h26.symm)
                                    · exact e58 (h24.trans h29.symm)
                                    · exact e15 (h3.trans h24.symm)
                                  · exact e56 (h23.trans h29.symm)
                              · exact e12 (h3.trans h9.symm)
                          · exact e51 (h20.trans h26.symm)
                          · rcases hc (col 4) with h4 | h4 | h4
                            · rcases hc (col 10) with h10 | h10 | h10
                              · exact e16 (h4.trans h10.symm)
                              · rcases hc (col 16) with h16 | h16 | h16
                                · exact e41 (h16.trans h17.symm)
                                · exact e29 (h10.trans h16.symm)
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · exact e5 (h1.trans h7.symm)
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · rcases hc (col 18) with h18 | h18 | h18
                                      · exact e47 (h18.trans h22.symm)
                                      · exact e30 (h10.trans h18.symm)
                                      · exact e48 (h18.trans h26.symm)
                                    · exact e23 (h7.trans h22.symm)
                                    · exact e43 (h16.trans h22.symm)
                                  · exact e24 (h7.trans h26.symm)
                              · exact e18 (h5.trans h10.symm)
                            · exact e0 (h0.trans h4.symm)
                            · exact e17 (h4.trans h26.symm)
                        · exact e27 (h8.trans h20.symm)
                      · exact e4 (h1.trans h6.symm)
                      · rcases hc (col 28) with h28 | h28 | h28
                        · exact e45 (h17.trans h28.symm)
                        · rcases hc (col 2) with h2 | h2 | h2
                          · rcases hc (col 10) with h10 | h10 | h10
                            · rcases hc (col 4) with h4 | h4 | h4
                              · exact e16 (h4.trans h10.symm)
                              · exact e0 (h0.trans h4.symm)
                              · rcases hc (col 26) with h26 | h26 | h26
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · exact e24 (h7.trans h26.symm)
                                  · rcases hc (col 9) with h9 | h9 | h9
                                    · exact e28 (h9.trans h26.symm)
                                    · rcases hc (col 20) with h20 | h20 | h20
                                      · exact e51 (h20.trans h26.symm)
                                      · rcases hc (col 23) with h23 | h23 | h23
                                        · exact e55 (h23.trans h26.symm)
                                        · exact e3 (h0.trans h23.symm)
                                        · rcases hc (col 29) with h29 | h29 | h29
                                          · exact e37 (h13.trans h29.symm)
                                          · rcases hc (col 24) with h24 | h24 | h24
                                            · exact e57 (h24.trans h26.symm)
                                            · exact e58 (h24.trans h29.symm)
                                            · exact e15 (h3.trans h24.symm)
                                          · exact e56 (h23.trans h29.symm)
                                      · exact e6 (h1.trans h20.symm)
                                    · exact e12 (h3.trans h9.symm)
                                  · exact e5 (h1.trans h7.symm)
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · exact e23 (h7.trans h22.symm)
                                    · exact e54 (h22.trans h28.symm)
                                    · rcases hc (col 18) with h18 | h18 | h18
                                      · exact e30 (h10.trans h18.symm)
                                      · exact e48 (h18.trans h26.symm)
                                      · exact e47 (h18.trans h22.symm)
                                  · exact e24 (h7.trans h26.symm)
                                  · exact e5 (h1.trans h7.symm)
                                · exact e17 (h4.trans h26.symm)
                            · rcases hc (col 16) with h16 | h16 | h16
                              · exact e41 (h16.trans h17.symm)
                              · exact e29 (h10.trans h16.symm)
                              · rcases hc (col 22) with h22 | h22 | h22
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · exact e23 (h7.trans h22.symm)
                                  · rcases hc (col 18) with h18 | h18 | h18
                                    · exact e47 (h18.trans h22.symm)
                                    · exact e30 (h10.trans h18.symm)
                                    · rcases hc (col 26) with h26 | h26 | h26
                                      · rcases hc (col 4) with h4 | h4 | h4
                                        · exact e17 (h4.trans h26.symm)
                                        · exact e0 (h0.trans h4.symm)
                                        · rcases hc (col 9) with h9 | h9 | h9
                                          · exact e28 (h9.trans h26.symm)
                                          · rcases hc (col 20) with h20 | h20 | h20
                                            · exact e51 (h20.trans h26.symm)
                                            · rcases hc (col 23) with h23 | h23 | h23
                                              · exact e55 (h23.trans h26.symm)
                                              · exact e3 (h0.trans h23.symm)
                                              · rcases hc (col 29) with h29 | h29 | h29
                                                · exact e37 (h13.trans h29.symm)
                                                · rcases hc (col 24) with h24 | h24 | h24
                                                  · exact e57 (h24.trans h26.symm)
                                                  · exact e58 (h24.trans h29.symm)
                                                  · exact e15 (h3.trans h24.symm)
                                                · exact e56 (h23.trans h29.symm)
                                            · exact e6 (h1.trans h20.symm)
                                          · exact e12 (h3.trans h9.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · exact e48 (h18.trans h26.symm)
                                  · exact e5 (h1.trans h7.symm)
                                · exact e54 (h22.trans h28.symm)
                                · exact e43 (h16.trans h22.symm)
                            · exact e18 (h5.trans h10.symm)
                          · exact e8 (h2.trans h6.symm)
                          · rcases hc (col 25) with h25 | h25 | h25
                            · exact e36 (h13.trans h25.symm)
                            · rcases hc (col 10) with h10 | h10 | h10
                              · rcases hc (col 4) with h4 | h4 | h4
                                · exact e16 (h4.trans h10.symm)
                                · exact e0 (h0.trans h4.symm)
                                · rcases hc (col 26) with h26 | h26 | h26
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · exact e24 (h7.trans h26.symm)
                                    · rcases hc (col 9) with h9 | h9 | h9
                                      · exact e28 (h9.trans h26.symm)
                                      · rcases hc (col 20) with h20 | h20 | h20
                                        · exact e51 (h20.trans h26.symm)
                                        · rcases hc (col 23) with h23 | h23 | h23
                                          · exact e55 (h23.trans h26.symm)
                                          · exact e3 (h0.trans h23.symm)
                                          · rcases hc (col 29) with h29 | h29 | h29
                                            · exact e37 (h13.trans h29.symm)
                                            · rcases hc (col 24) with h24 | h24 | h24
                                              · exact e57 (h24.trans h26.symm)
                                              · exact e58 (h24.trans h29.symm)
                                              · exact e15 (h3.trans h24.symm)
                                            · exact e56 (h23.trans h29.symm)
                                        · exact e6 (h1.trans h20.symm)
                                      · exact e12 (h3.trans h9.symm)
                                    · exact e5 (h1.trans h7.symm)
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · exact e23 (h7.trans h22.symm)
                                      · exact e54 (h22.trans h28.symm)
                                      · rcases hc (col 18) with h18 | h18 | h18
                                        · exact e30 (h10.trans h18.symm)
                                        · exact e48 (h18.trans h26.symm)
                                        · exact e47 (h18.trans h22.symm)
                                    · exact e24 (h7.trans h26.symm)
                                    · exact e5 (h1.trans h7.symm)
                                  · exact e17 (h4.trans h26.symm)
                              · rcases hc (col 16) with h16 | h16 | h16
                                · exact e41 (h16.trans h17.symm)
                                · exact e29 (h10.trans h16.symm)
                                · rcases hc (col 22) with h22 | h22 | h22
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · exact e23 (h7.trans h22.symm)
                                    · rcases hc (col 18) with h18 | h18 | h18
                                      · exact e47 (h18.trans h22.symm)
                                      · exact e30 (h10.trans h18.symm)
                                      · rcases hc (col 26) with h26 | h26 | h26
                                        · rcases hc (col 4) with h4 | h4 | h4
                                          · exact e17 (h4.trans h26.symm)
                                          · exact e0 (h0.trans h4.symm)
                                          · rcases hc (col 9) with h9 | h9 | h9
                                            · exact e28 (h9.trans h26.symm)
                                            · rcases hc (col 20) with h20 | h20 | h20
                                              · exact e51 (h20.trans h26.symm)
                                              · rcases hc (col 23) with h23 | h23 | h23
                                                · exact e55 (h23.trans h26.symm)
                                                · exact e3 (h0.trans h23.symm)
                                                · rcases hc (col 29) with h29 | h29 | h29
                                                  · exact e37 (h13.trans h29.symm)
                                                  · rcases hc (col 24) with h24 | h24 | h24
                                                    · exact e57 (h24.trans h26.symm)
                                                    · exact e58 (h24.trans h29.symm)
                                                    · exact e15 (h3.trans h24.symm)
                                                  · exact e56 (h23.trans h29.symm)
                                              · exact e6 (h1.trans h20.symm)
                                            · exact e12 (h3.trans h9.symm)
                                        · exact e24 (h7.trans h26.symm)
                                        · exact e48 (h18.trans h26.symm)
                                    · exact e5 (h1.trans h7.symm)
                                  · exact e54 (h22.trans h28.symm)
                                  · exact e43 (h16.trans h22.symm)
                              · exact e18 (h5.trans h10.symm)
                            · exact e10 (h2.trans h25.symm)
                        · exact e7 (h1.trans h28.symm)
                    · exact e1 (h0.trans h5.symm)
                · exact e34 (h11.trans h27.symm)
              · exact e53 (h21.trans h30.symm)
              · exact e52 (h21.trans h27.symm)
          · exact e21 (h6.trans h8.symm)
      · exact e50 (h19.trans h30.symm)
      · exact e14 (h3.trans h19.symm)
  · exact e38 (h13.trans h30.symm)
  · rcases hc (col 25) with h25 | h25 | h25
    · exact e44 (h17.trans h25.symm)
    · rcases hc (col 2) with h2 | h2 | h2
      · rcases hc (col 11) with h11 | h11 | h11
        · exact e9 (h2.trans h11.symm)
        · rcases hc (col 3) with h3 | h3 | h3
          · rcases hc (col 19) with h19 | h19 | h19
            · exact e14 (h3.trans h19.symm)
            · exact e50 (h19.trans h30.symm)
            · rcases hc (col 27) with h27 | h27 | h27
              · rcases hc (col 21) with h21 | h21 | h21
                · exact e52 (h21.trans h27.symm)
                · exact e53 (h21.trans h30.symm)
                · rcases hc (col 5) with h5 | h5 | h5
                  · rcases hc (col 16) with h16 | h16 | h16
                    · exact e41 (h16.trans h17.symm)
                    · rcases hc (col 10) with h10 | h10 | h10
                      · exact e18 (h5.trans h10.symm)
                      · exact e29 (h10.trans h16.symm)
                      · rcases hc (col 0) with h0 | h0 | h0
                        · exact e1 (h0.trans h5.symm)
                        · rcases hc (col 4) with h4 | h4 | h4
                          · rcases hc (col 26) with h26 | h26 | h26
                            · exact e17 (h4.trans h26.symm)
                            · rcases hc (col 9) with h9 | h9 | h9
                              · exact e12 (h3.trans h9.symm)
                              · exact e28 (h9.trans h26.symm)
                              · rcases hc (col 18) with h18 | h18 | h18
                                · rcases hc (col 22) with h22 | h22 | h22
                                  · exact e47 (h18.trans h22.symm)
                                  · exact e43 (h16.trans h22.symm)
                                  · rcases hc (col 28) with h28 | h28 | h28
                                    · exact e11 (h2.trans h28.symm)
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · rcases hc (col 1) with h1 | h1 | h1
                                        · exact e5 (h1.trans h7.symm)
                                        · exact e7 (h1.trans h28.symm)
                                        · rcases hc (col 6) with h6 | h6 | h6
                                          · exact e8 (h2.trans h6.symm)
                                          · rcases hc (col 8) with h8 | h8 | h8
                                            · rcases hc (col 20) with h20 | h20 | h20
                                              · exact e27 (h8.trans h20.symm)
                                              · exact e51 (h20.trans h26.symm)
                                              · exact e6 (h1.trans h20.symm)
                                            · exact e21 (h6.trans h8.symm)
                                            · exact e25 (h8.trans h9.symm)
                                          · exact e4 (h1.trans h6.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · exact e23 (h7.trans h22.symm)
                                    · exact e54 (h22.trans h28.symm)
                                · exact e48 (h18.trans h26.symm)
                                · exact e30 (h10.trans h18.symm)
                            · rcases hc (col 9) with h9 | h9 | h9
                              · exact e12 (h3.trans h9.symm)
                              · rcases hc (col 8) with h8 | h8 | h8
                                · rcases hc (col 20) with h20 | h20 | h20
                                  · exact e27 (h8.trans h20.symm)
                                  · rcases hc (col 23) with h23 | h23 | h23
                                    · rcases hc (col 29) with h29 | h29 | h29
                                      · exact e56 (h23.trans h29.symm)
                                      · rcases hc (col 24) with h24 | h24 | h24
                                        · exact e15 (h3.trans h24.symm)
                                        · exact e58 (h24.trans h29.symm)
                                        · exact e57 (h24.trans h26.symm)
                                      · exact e37 (h13.trans h29.symm)
                                    · exact e3 (h0.trans h23.symm)
                                    · exact e55 (h23.trans h26.symm)
                                  · exact e51 (h20.trans h26.symm)
                                · exact e25 (h8.trans h9.symm)
                                · exact e26 (h8.trans h19.symm)
                              · exact e28 (h9.trans h26.symm)
                          · exact e0 (h0.trans h4.symm)
                          · exact e16 (h4.trans h10.symm)
                        · rcases hc (col 15) with h15 | h15 | h15
                          · rcases hc (col 29) with h29 | h29 | h29
                            · exact e40 (h15.trans h29.symm)
                            · rcases hc (col 23) with h23 | h23 | h23
                              · rcases hc (col 24) with h24 | h24 | h24
                                · exact e15 (h3.trans h24.symm)
                                · exact e58 (h24.trans h29.symm)
                                · rcases hc (col 26) with h26 | h26 | h26
                                  · exact e55 (h23.trans h26.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · rcases hc (col 9) with h9 | h9 | h9
                                      · exact e12 (h3.trans h9.symm)
                                      · exact e28 (h9.trans h26.symm)
                                      · rcases hc (col 18) with h18 | h18 | h18
                                        · rcases hc (col 22) with h22 | h22 | h22
                                          · exact e47 (h18.trans h22.symm)
                                          · exact e43 (h16.trans h22.symm)
                                          · rcases hc (col 28) with h28 | h28 | h28
                                            · exact e11 (h2.trans h28.symm)
                                            · rcases hc (col 7) with h7 | h7 | h7
                                              · rcases hc (col 1) with h1 | h1 | h1
                                                · exact e5 (h1.trans h7.symm)
                                                · exact e7 (h1.trans h28.symm)
                                                · rcases hc (col 6) with h6 | h6 | h6
                                                  · exact e8 (h2.trans h6.symm)
                                                  · rcases hc (col 8) with h8 | h8 | h8
                                                    · rcases hc (col 20) with h20 | h20 | h20
                                                      · exact e27 (h8.trans h20.symm)
                                                      · exact e51 (h20.trans h26.symm)
                                                      · exact e6 (h1.trans h20.symm)
                                                    · exact e21 (h6.trans h8.symm)
                                                    · exact e25 (h8.trans h9.symm)
                                                  · exact e4 (h1.trans h6.symm)
                                              · exact e24 (h7.trans h26.symm)
                                              · exact e23 (h7.trans h22.symm)
                                            · exact e54 (h22.trans h28.symm)
                                        · exact e48 (h18.trans h26.symm)
                                        · exact e30 (h10.trans h18.symm)
                                    · exact e17 (h4.trans h26.symm)
                                    · exact e0 (h0.trans h4.symm)
                                  · exact e57 (h24.trans h26.symm)
                              · exact e56 (h23.trans h29.symm)
                              · exact e3 (h0.trans h23.symm)
                            · exact e37 (h13.trans h29.symm)
                          · exact e33 (h11.trans h15.symm)
                          · exact e2 (h0.trans h15.symm)
                    · exact e42 (h16.trans h21.symm)
                  · exact e19 (h5.trans h11.symm)
                  · exact e20 (h5.trans h21.symm)
              · exact e34 (h11.trans h27.symm)
              · exact e49 (h19.trans h27.symm)
          · rcases hc (col 5) with h5 | h5 | h5
            · rcases hc (col 21) with h21 | h21 | h21
              · exact e20 (h5.trans h21.symm)
              · exact e53 (h21.trans h30.symm)
              · rcases hc (col 16) with h16 | h16 | h16
                · exact e41 (h16.trans h17.symm)
                · rcases hc (col 10) with h10 | h10 | h10
                  · exact e18 (h5.trans h10.symm)
                  · exact e29 (h10.trans h16.symm)
                  · rcases hc (col 27) with h27 | h27 | h27
                    · rcases hc (col 19) with h19 | h19 | h19
                      · exact e49 (h19.trans h27.symm)
                      · exact e14 (h3.trans h19.symm)
                      · rcases hc (col 0) with h0 | h0 | h0
                        · exact e1 (h0.trans h5.symm)
                        · rcases hc (col 4) with h4 | h4 | h4
                          · rcases hc (col 26) with h26 | h26 | h26
                            · exact e17 (h4.trans h26.symm)
                            · rcases hc (col 18) with h18 | h18 | h18
                              · rcases hc (col 22) with h22 | h22 | h22
                                · exact e47 (h18.trans h22.symm)
                                · exact e43 (h16.trans h22.symm)
                                · rcases hc (col 28) with h28 | h28 | h28
                                  · exact e11 (h2.trans h28.symm)
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · rcases hc (col 1) with h1 | h1 | h1
                                      · exact e5 (h1.trans h7.symm)
                                      · exact e7 (h1.trans h28.symm)
                                      · rcases hc (col 6) with h6 | h6 | h6
                                        · exact e8 (h2.trans h6.symm)
                                        · rcases hc (col 8) with h8 | h8 | h8
                                          · rcases hc (col 20) with h20 | h20 | h20
                                            · exact e27 (h8.trans h20.symm)
                                            · exact e51 (h20.trans h26.symm)
                                            · exact e6 (h1.trans h20.symm)
                                          · exact e21 (h6.trans h8.symm)
                                          · exact e26 (h8.trans h19.symm)
                                        · exact e4 (h1.trans h6.symm)
                                    · exact e24 (h7.trans h26.symm)
                                    · exact e23 (h7.trans h22.symm)
                                  · exact e54 (h22.trans h28.symm)
                              · exact e48 (h18.trans h26.symm)
                              · exact e30 (h10.trans h18.symm)
                            · rcases hc (col 9) with h9 | h9 | h9
                              · rcases hc (col 8) with h8 | h8 | h8
                                · exact e25 (h8.trans h9.symm)
                                · rcases hc (col 6) with h6 | h6 | h6
                                  · exact e8 (h2.trans h6.symm)
                                  · exact e21 (h6.trans h8.symm)
                                  · rcases hc (col 20) with h20 | h20 | h20
                                    · rcases hc (col 1) with h1 | h1 | h1
                                      · exact e6 (h1.trans h20.symm)
                                      · rcases hc (col 28) with h28 | h28 | h28
                                        · exact e11 (h2.trans h28.symm)
                                        · exact e7 (h1.trans h28.symm)
                                        · rcases hc (col 22) with h22 | h22 | h22
                                          · rcases hc (col 7) with h7 | h7 | h7
                                            · exact e23 (h7.trans h22.symm)
                                            · exact e5 (h1.trans h7.symm)
                                            · exact e24 (h7.trans h26.symm)
                                          · exact e43 (h16.trans h22.symm)
                                          · exact e54 (h22.trans h28.symm)
                                      · exact e4 (h1.trans h6.symm)
                                    · exact e27 (h8.trans h20.symm)
                                    · exact e51 (h20.trans h26.symm)
                                · exact e26 (h8.trans h19.symm)
                              · exact e12 (h3.trans h9.symm)
                              · exact e28 (h9.trans h26.symm)
                          · exact e0 (h0.trans h4.symm)
                          · exact e16 (h4.trans h10.symm)
                        · rcases hc (col 15) with h15 | h15 | h15
                          · rcases hc (col 29) with h29 | h29 | h29
                            · exact e40 (h15.trans h29.symm)
                            · rcases hc (col 23) with h23 | h23 | h23
                              · rcases hc (col 26) with h26 | h26 | h26
                                · exact e55 (h23.trans h26.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · rcases hc (col 18) with h18 | h18 | h18
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · exact e47 (h18.trans h22.symm)
                                      · exact e43 (h16.trans h22.symm)
                                      · rcases hc (col 28) with h28 | h28 | h28
                                        · exact e11 (h2.trans h28.symm)
                                        · rcases hc (col 7) with h7 | h7 | h7
                                          · rcases hc (col 1) with h1 | h1 | h1
                                            · exact e5 (h1.trans h7.symm)
                                            · exact e7 (h1.trans h28.symm)
                                            · rcases hc (col 6) with h6 | h6 | h6
                                              · exact e8 (h2.trans h6.symm)
                                              · rcases hc (col 8) with h8 | h8 | h8
                                                · rcases hc (col 20) with h20 | h20 | h20
                                                  · exact e27 (h8.trans h20.symm)
                                                  · exact e51 (h20.trans h26.symm)
                                                  · exact e6 (h1.trans h20.symm)
                                                · exact e21 (h6.trans h8.symm)
                                                · exact e26 (h8.trans h19.symm)
                                              · exact e4 (h1.trans h6.symm)
                                          · exact e24 (h7.trans h26.symm)
                                          · exact e23 (h7.trans h22.symm)
                                        · exact e54 (h22.trans h28.symm)
                                    · exact e48 (h18.trans h26.symm)
                                    · exact e30 (h10.trans h18.symm)
                                  · exact e17 (h4.trans h26.symm)
                                  · exact e0 (h0.trans h4.symm)
                                · rcases hc (col 9) with h9 | h9 | h9
                                  · rcases hc (col 8) with h8 | h8 | h8
                                    · exact e25 (h8.trans h9.symm)
                                    · rcases hc (col 6) with h6 | h6 | h6
                                      · exact e8 (h2.trans h6.symm)
                                      · exact e21 (h6.trans h8.symm)
                                      · rcases hc (col 20) with h20 | h20 | h20
                                        · rcases hc (col 1) with h1 | h1 | h1
                                          · exact e6 (h1.trans h20.symm)
                                          · rcases hc (col 28) with h28 | h28 | h28
                                            · exact e11 (h2.trans h28.symm)
                                            · exact e7 (h1.trans h28.symm)
                                            · rcases hc (col 22) with h22 | h22 | h22
                                              · rcases hc (col 7) with h7 | h7 | h7
                                                · exact e23 (h7.trans h22.symm)
                                                · exact e5 (h1.trans h7.symm)
                                                · exact e24 (h7.trans h26.symm)
                                              · exact e43 (h16.trans h22.symm)
                                              · exact e54 (h22.trans h28.symm)
                                          · exact e4 (h1.trans h6.symm)
                                        · exact e27 (h8.trans h20.symm)
                                        · exact e51 (h20.trans h26.symm)
                                    · exact e26 (h8.trans h19.symm)
                                  · exact e12 (h3.trans h9.symm)
                                  · exact e28 (h9.trans h26.symm)
                              · exact e56 (h23.trans h29.symm)
                              · exact e3 (h0.trans h23.symm)
                            · exact e37 (h13.trans h29.symm)
                          · exact e33 (h11.trans h15.symm)
                          · exact e2 (h0.trans h15.symm)
                    · exact e34 (h11.trans h27.symm)
                    · exact e52 (h21.trans h27.symm)
                · exact e42 (h16.trans h21.symm)
            · exact e19 (h5.trans h11.symm)
            · rcases hc (col 21) with h21 | h21 | h21
              · rcases hc (col 27) with h27 | h27 | h27
                · exact e52 (h21.trans h27.symm)
                · exact e34 (h11.trans h27.symm)
                · rcases hc (col 6) with h6 | h6 | h6
                  · exact e8 (h2.trans h6.symm)
                  · rcases hc (col 19) with h19 | h19 | h19
                    · rcases hc (col 8) with h8 | h8 | h8
                      · exact e26 (h8.trans h19.symm)
                      · exact e21 (h6.trans h8.symm)
                      · rcases hc (col 9) with h9 | h9 | h9
                        · rcases hc (col 26) with h26 | h26 | h26
                          · exact e28 (h9.trans h26.symm)
                          · rcases hc (col 20) with h20 | h20 | h20
                            · rcases hc (col 1) with h1 | h1 | h1
                              · exact e6 (h1.trans h20.symm)
                              · exact e4 (h1.trans h6.symm)
                              · rcases hc (col 28) with h28 | h28 | h28
                                · exact e11 (h2.trans h28.symm)
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · exact e23 (h7.trans h22.symm)
                                    · exact e54 (h22.trans h28.symm)
                                    · rcases hc (col 16) with h16 | h16 | h16
                                      · exact e41 (h16.trans h17.symm)
                                      · rcases hc (col 10) with h10 | h10 | h10
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e30 (h10.trans h18.symm)
                                          · exact e48 (h18.trans h26.symm)
                                          · exact e47 (h18.trans h22.symm)
                                        · exact e29 (h10.trans h16.symm)
                                        · exact e18 (h5.trans h10.symm)
                                      · exact e43 (h16.trans h22.symm)
                                  · exact e24 (h7.trans h26.symm)
                                  · exact e5 (h1.trans h7.symm)
                                · exact e7 (h1.trans h28.symm)
                            · exact e51 (h20.trans h26.symm)
                            · exact e27 (h8.trans h20.symm)
                          · rcases hc (col 24) with h24 | h24 | h24
                            · rcases hc (col 29) with h29 | h29 | h29
                              · exact e58 (h24.trans h29.symm)
                              · rcases hc (col 23) with h23 | h23 | h23
                                · rcases hc (col 0) with h0 | h0 | h0
                                  · exact e3 (h0.trans h23.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · rcases hc (col 10) with h10 | h10 | h10
                                      · exact e16 (h4.trans h10.symm)
                                      · rcases hc (col 16) with h16 | h16 | h16
                                        · exact e41 (h16.trans h17.symm)
                                        · exact e29 (h10.trans h16.symm)
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · rcases hc (col 22) with h22 | h22 | h22
                                            · exact e47 (h18.trans h22.symm)
                                            · rcases hc (col 28) with h28 | h28 | h28
                                              · exact e11 (h2.trans h28.symm)
                                              · exact e54 (h22.trans h28.symm)
                                              · rcases hc (col 1) with h1 | h1 | h1
                                                · rcases hc (col 7) with h7 | h7 | h7
                                                  · exact e5 (h1.trans h7.symm)
                                                  · exact e23 (h7.trans h22.symm)
                                                  · exact e24 (h7.trans h26.symm)
                                                · exact e4 (h1.trans h6.symm)
                                                · exact e7 (h1.trans h28.symm)
                                            · exact e43 (h16.trans h22.symm)
                                          · exact e30 (h10.trans h18.symm)
                                          · exact e48 (h18.trans h26.symm)
                                      · exact e18 (h5.trans h10.symm)
                                    · exact e0 (h0.trans h4.symm)
                                    · exact e17 (h4.trans h26.symm)
                                  · exact e1 (h0.trans h5.symm)
                                · exact e56 (h23.trans h29.symm)
                                · exact e55 (h23.trans h26.symm)
                              · exact e37 (h13.trans h29.symm)
                            · exact e15 (h3.trans h24.symm)
                            · exact e57 (h24.trans h26.symm)
                        · exact e12 (h3.trans h9.symm)
                        · exact e25 (h8.trans h9.symm)
                    · exact e14 (h3.trans h19.symm)
                    · exact e49 (h19.trans h27.symm)
                  · exact e22 (h6.trans h27.symm)
              · exact e53 (h21.trans h30.symm)
              · exact e20 (h5.trans h21.symm)
          · exact e13 (h3.trans h13.symm)
        · rcases hc (col 15) with h15 | h15 | h15
          · rcases hc (col 29) with h29 | h29 | h29
            · exact e40 (h15.trans h29.symm)
            · rcases hc (col 0) with h0 | h0 | h0
              · exact e2 (h0.trans h15.symm)
              · rcases hc (col 5) with h5 | h5 | h5
                · rcases hc (col 21) with h21 | h21 | h21
                  · exact e20 (h5.trans h21.symm)
                  · exact e53 (h21.trans h30.symm)
                  · rcases hc (col 16) with h16 | h16 | h16
                    · exact e41 (h16.trans h17.symm)
                    · rcases hc (col 10) with h10 | h10 | h10
                      · exact e18 (h5.trans h10.symm)
                      · exact e29 (h10.trans h16.symm)
                      · rcases hc (col 4) with h4 | h4 | h4
                        · rcases hc (col 26) with h26 | h26 | h26
                          · exact e17 (h4.trans h26.symm)
                          · rcases hc (col 18) with h18 | h18 | h18
                            · rcases hc (col 22) with h22 | h22 | h22
                              · exact e47 (h18.trans h22.symm)
                              · exact e43 (h16.trans h22.symm)
                              · rcases hc (col 28) with h28 | h28 | h28
                                · exact e11 (h2.trans h28.symm)
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · rcases hc (col 1) with h1 | h1 | h1
                                    · exact e5 (h1.trans h7.symm)
                                    · exact e7 (h1.trans h28.symm)
                                    · rcases hc (col 6) with h6 | h6 | h6
                                      · exact e8 (h2.trans h6.symm)
                                      · rcases hc (col 27) with h27 | h27 | h27
                                        · rcases hc (col 19) with h19 | h19 | h19
                                          · exact e49 (h19.trans h27.symm)
                                          · exact e50 (h19.trans h30.symm)
                                          · rcases hc (col 8) with h8 | h8 | h8
                                            · rcases hc (col 20) with h20 | h20 | h20
                                              · exact e27 (h8.trans h20.symm)
                                              · exact e51 (h20.trans h26.symm)
                                              · exact e6 (h1.trans h20.symm)
                                            · exact e21 (h6.trans h8.symm)
                                            · exact e26 (h8.trans h19.symm)
                                        · exact e22 (h6.trans h27.symm)
                                        · exact e34 (h11.trans h27.symm)
                                      · exact e4 (h1.trans h6.symm)
                                  · exact e24 (h7.trans h26.symm)
                                  · exact e23 (h7.trans h22.symm)
                                · exact e54 (h22.trans h28.symm)
                            · exact e48 (h18.trans h26.symm)
                            · exact e30 (h10.trans h18.symm)
                          · rcases hc (col 23) with h23 | h23 | h23
                            · rcases hc (col 24) with h24 | h24 | h24
                              · rcases hc (col 3) with h3 | h3 | h3
                                · exact e15 (h3.trans h24.symm)
                                · rcases hc (col 9) with h9 | h9 | h9
                                  · rcases hc (col 6) with h6 | h6 | h6
                                    · exact e8 (h2.trans h6.symm)
                                    · rcases hc (col 8) with h8 | h8 | h8
                                      · exact e25 (h8.trans h9.symm)
                                      · exact e21 (h6.trans h8.symm)
                                      · rcases hc (col 19) with h19 | h19 | h19
                                        · rcases hc (col 27) with h27 | h27 | h27
                                          · exact e49 (h19.trans h27.symm)
                                          · exact e22 (h6.trans h27.symm)
                                          · exact e34 (h11.trans h27.symm)
                                        · exact e14 (h3.trans h19.symm)
                                        · exact e26 (h8.trans h19.symm)
                                    · rcases hc (col 8) with h8 | h8 | h8
                                      · exact e25 (h8.trans h9.symm)
                                      · rcases hc (col 20) with h20 | h20 | h20
                                        · rcases hc (col 1) with h1 | h1 | h1
                                          · exact e6 (h1.trans h20.symm)
                                          · rcases hc (col 28) with h28 | h28 | h28
                                            · exact e11 (h2.trans h28.symm)
                                            · exact e7 (h1.trans h28.symm)
                                            · rcases hc (col 22) with h22 | h22 | h22
                                              · rcases hc (col 7) with h7 | h7 | h7
                                                · exact e23 (h7.trans h22.symm)
                                                · exact e5 (h1.trans h7.symm)
                                                · exact e24 (h7.trans h26.symm)
                                              · exact e43 (h16.trans h22.symm)
                                              · exact e54 (h22.trans h28.symm)
                                          · exact e4 (h1.trans h6.symm)
                                        · exact e27 (h8.trans h20.symm)
                                        · exact e51 (h20.trans h26.symm)
                                      · exact e21 (h6.trans h8.symm)
                                  · exact e12 (h3.trans h9.symm)
                                  · exact e28 (h9.trans h26.symm)
                                · exact e13 (h3.trans h13.symm)
                              · exact e58 (h24.trans h29.symm)
                              · exact e57 (h24.trans h26.symm)
                            · exact e3 (h0.trans h23.symm)
                            · exact e55 (h23.trans h26.symm)
                        · exact e0 (h0.trans h4.symm)
                        · exact e16 (h4.trans h10.symm)
                    · exact e42 (h16.trans h21.symm)
                · exact e1 (h0.trans h5.symm)
                · exact e19 (h5.trans h11.symm)
              · rcases hc (col 23) with h23 | h23 | h23
                · rcases hc (col 26) with h26 | h26 | h26
                  · exact e55 (h23.trans h26.symm)
                  · rcases hc (col 4) with h4 | h4 | h4
                    · rcases hc (col 3) with h3 | h3 | h3
                      · rcases hc (col 19) with h19 | h19 | h19
                        · exact e14 (h3.trans h19.symm)
                        · exact e50 (h19.trans h30.symm)
                        · rcases hc (col 9) with h9 | h9 | h9
                          · exact e12 (h3.trans h9.symm)
                          · exact e28 (h9.trans h26.symm)
                          · rcases hc (col 24) with h24 | h24 | h24
                            · exact e15 (h3.trans h24.symm)
                            · exact e57 (h24.trans h26.symm)
                            · rcases hc (col 5) with h5 | h5 | h5
                              · rcases hc (col 21) with h21 | h21 | h21
                                · exact e20 (h5.trans h21.symm)
                                · exact e53 (h21.trans h30.symm)
                                · rcases hc (col 16) with h16 | h16 | h16
                                  · exact e41 (h16.trans h17.symm)
                                  · rcases hc (col 10) with h10 | h10 | h10
                                    · exact e16 (h4.trans h10.symm)
                                    · exact e29 (h10.trans h16.symm)
                                    · rcases hc (col 18) with h18 | h18 | h18
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · exact e47 (h18.trans h22.symm)
                                        · exact e43 (h16.trans h22.symm)
                                        · rcases hc (col 28) with h28 | h28 | h28
                                          · exact e11 (h2.trans h28.symm)
                                          · rcases hc (col 7) with h7 | h7 | h7
                                            · rcases hc (col 1) with h1 | h1 | h1
                                              · exact e5 (h1.trans h7.symm)
                                              · exact e7 (h1.trans h28.symm)
                                              · rcases hc (col 6) with h6 | h6 | h6
                                                · exact e8 (h2.trans h6.symm)
                                                · rcases hc (col 8) with h8 | h8 | h8
                                                  · rcases hc (col 20) with h20 | h20 | h20
                                                    · exact e27 (h8.trans h20.symm)
                                                    · exact e51 (h20.trans h26.symm)
                                                    · exact e6 (h1.trans h20.symm)
                                                  · exact e21 (h6.trans h8.symm)
                                                  · exact e25 (h8.trans h9.symm)
                                                · exact e4 (h1.trans h6.symm)
                                            · exact e24 (h7.trans h26.symm)
                                            · exact e23 (h7.trans h22.symm)
                                          · exact e54 (h22.trans h28.symm)
                                      · exact e48 (h18.trans h26.symm)
                                      · exact e30 (h10.trans h18.symm)
                                  · exact e42 (h16.trans h21.symm)
                              · rcases hc (col 10) with h10 | h10 | h10
                                · exact e16 (h4.trans h10.symm)
                                · exact e18 (h5.trans h10.symm)
                                · rcases hc (col 16) with h16 | h16 | h16
                                  · exact e41 (h16.trans h17.symm)
                                  · rcases hc (col 18) with h18 | h18 | h18
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · exact e47 (h18.trans h22.symm)
                                      · exact e43 (h16.trans h22.symm)
                                      · rcases hc (col 28) with h28 | h28 | h28
                                        · exact e11 (h2.trans h28.symm)
                                        · rcases hc (col 7) with h7 | h7 | h7
                                          · rcases hc (col 1) with h1 | h1 | h1
                                            · exact e5 (h1.trans h7.symm)
                                            · exact e7 (h1.trans h28.symm)
                                            · rcases hc (col 6) with h6 | h6 | h6
                                              · exact e8 (h2.trans h6.symm)
                                              · rcases hc (col 8) with h8 | h8 | h8
                                                · rcases hc (col 20) with h20 | h20 | h20
                                                  · exact e27 (h8.trans h20.symm)
                                                  · exact e51 (h20.trans h26.symm)
                                                  · exact e6 (h1.trans h20.symm)
                                                · exact e21 (h6.trans h8.symm)
                                                · exact e25 (h8.trans h9.symm)
                                              · exact e4 (h1.trans h6.symm)
                                          · exact e24 (h7.trans h26.symm)
                                          · exact e23 (h7.trans h22.symm)
                                        · exact e54 (h22.trans h28.symm)
                                    · exact e48 (h18.trans h26.symm)
                                    · exact e30 (h10.trans h18.symm)
                                  · exact e29 (h10.trans h16.symm)
                              · exact e1 (h0.trans h5.symm)
                      · rcases hc (col 5) with h5 | h5 | h5
                        · rcases hc (col 21) with h21 | h21 | h21
                          · exact e20 (h5.trans h21.symm)
                          · exact e53 (h21.trans h30.symm)
                          · rcases hc (col 16) with h16 | h16 | h16
                            · exact e41 (h16.trans h17.symm)
                            · rcases hc (col 10) with h10 | h10 | h10
                              · exact e16 (h4.trans h10.symm)
                              · exact e29 (h10.trans h16.symm)
                              · rcases hc (col 18) with h18 | h18 | h18
                                · rcases hc (col 22) with h22 | h22 | h22
                                  · exact e47 (h18.trans h22.symm)
                                  · exact e43 (h16.trans h22.symm)
                                  · rcases hc (col 28) with h28 | h28 | h28
                                    · exact e11 (h2.trans h28.symm)
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · rcases hc (col 1) with h1 | h1 | h1
                                        · exact e5 (h1.trans h7.symm)
                                        · exact e7 (h1.trans h28.symm)
                                        · rcases hc (col 6) with h6 | h6 | h6
                                          · exact e8 (h2.trans h6.symm)
                                          · rcases hc (col 27) with h27 | h27 | h27
                                            · rcases hc (col 19) with h19 | h19 | h19
                                              · exact e49 (h19.trans h27.symm)
                                              · exact e14 (h3.trans h19.symm)
                                              · rcases hc (col 8) with h8 | h8 | h8
                                                · rcases hc (col 20) with h20 | h20 | h20
                                                  · exact e27 (h8.trans h20.symm)
                                                  · exact e51 (h20.trans h26.symm)
                                                  · exact e6 (h1.trans h20.symm)
                                                · exact e21 (h6.trans h8.symm)
                                                · exact e26 (h8.trans h19.symm)
                                            · exact e22 (h6.trans h27.symm)
                                            · exact e34 (h11.trans h27.symm)
                                          · exact e4 (h1.trans h6.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · exact e23 (h7.trans h22.symm)
                                    · exact e54 (h22.trans h28.symm)
                                · exact e48 (h18.trans h26.symm)
                                · exact e30 (h10.trans h18.symm)
                            · exact e42 (h16.trans h21.symm)
                        · rcases hc (col 10) with h10 | h10 | h10
                          · exact e16 (h4.trans h10.symm)
                          · exact e18 (h5.trans h10.symm)
                          · rcases hc (col 16) with h16 | h16 | h16
                            · exact e41 (h16.trans h17.symm)
                            · rcases hc (col 18) with h18 | h18 | h18
                              · rcases hc (col 22) with h22 | h22 | h22
                                · exact e47 (h18.trans h22.symm)
                                · exact e43 (h16.trans h22.symm)
                                · rcases hc (col 28) with h28 | h28 | h28
                                  · exact e11 (h2.trans h28.symm)
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · rcases hc (col 1) with h1 | h1 | h1
                                      · exact e5 (h1.trans h7.symm)
                                      · exact e7 (h1.trans h28.symm)
                                      · rcases hc (col 6) with h6 | h6 | h6
                                        · exact e8 (h2.trans h6.symm)
                                        · rcases hc (col 27) with h27 | h27 | h27
                                          · rcases hc (col 19) with h19 | h19 | h19
                                            · exact e49 (h19.trans h27.symm)
                                            · exact e14 (h3.trans h19.symm)
                                            · rcases hc (col 8) with h8 | h8 | h8
                                              · rcases hc (col 20) with h20 | h20 | h20
                                                · exact e27 (h8.trans h20.symm)
                                                · exact e51 (h20.trans h26.symm)
                                                · exact e6 (h1.trans h20.symm)
                                              · exact e21 (h6.trans h8.symm)
                                              · exact e26 (h8.trans h19.symm)
                                          · exact e22 (h6.trans h27.symm)
                                          · exact e34 (h11.trans h27.symm)
                                        · exact e4 (h1.trans h6.symm)
                                    · exact e24 (h7.trans h26.symm)
                                    · exact e23 (h7.trans h22.symm)
                                  · exact e54 (h22.trans h28.symm)
                              · exact e48 (h18.trans h26.symm)
                              · exact e30 (h10.trans h18.symm)
                            · exact e29 (h10.trans h16.symm)
                        · exact e1 (h0.trans h5.symm)
                      · exact e13 (h3.trans h13.symm)
                    · exact e17 (h4.trans h26.symm)
                    · exact e0 (h0.trans h4.symm)
                  · rcases hc (col 24) with h24 | h24 | h24
                    · rcases hc (col 3) with h3 | h3 | h3
                      · exact e15 (h3.trans h24.symm)
                      · rcases hc (col 9) with h9 | h9 | h9
                        · rcases hc (col 5) with h5 | h5 | h5
                          · rcases hc (col 21) with h21 | h21 | h21
                            · exact e20 (h5.trans h21.symm)
                            · exact e53 (h21.trans h30.symm)
                            · rcases hc (col 16) with h16 | h16 | h16
                              · exact e41 (h16.trans h17.symm)
                              · rcases hc (col 10) with h10 | h10 | h10
                                · exact e18 (h5.trans h10.symm)
                                · exact e29 (h10.trans h16.symm)
                                · rcases hc (col 6) with h6 | h6 | h6
                                  · exact e8 (h2.trans h6.symm)
                                  · rcases hc (col 8) with h8 | h8 | h8
                                    · exact e25 (h8.trans h9.symm)
                                    · exact e21 (h6.trans h8.symm)
                                    · rcases hc (col 19) with h19 | h19 | h19
                                      · rcases hc (col 27) with h27 | h27 | h27
                                        · exact e49 (h19.trans h27.symm)
                                        · exact e22 (h6.trans h27.symm)
                                        · exact e34 (h11.trans h27.symm)
                                      · exact e14 (h3.trans h19.symm)
                                      · exact e26 (h8.trans h19.symm)
                                  · rcases hc (col 8) with h8 | h8 | h8
                                    · exact e25 (h8.trans h9.symm)
                                    · rcases hc (col 20) with h20 | h20 | h20
                                      · rcases hc (col 1) with h1 | h1 | h1
                                        · exact e6 (h1.trans h20.symm)
                                        · rcases hc (col 28) with h28 | h28 | h28
                                          · exact e11 (h2.trans h28.symm)
                                          · exact e7 (h1.trans h28.symm)
                                          · rcases hc (col 22) with h22 | h22 | h22
                                            · rcases hc (col 7) with h7 | h7 | h7
                                              · exact e23 (h7.trans h22.symm)
                                              · exact e5 (h1.trans h7.symm)
                                              · exact e24 (h7.trans h26.symm)
                                            · exact e43 (h16.trans h22.symm)
                                            · exact e54 (h22.trans h28.symm)
                                        · exact e4 (h1.trans h6.symm)
                                      · exact e27 (h8.trans h20.symm)
                                      · exact e51 (h20.trans h26.symm)
                                    · exact e21 (h6.trans h8.symm)
                              · exact e42 (h16.trans h21.symm)
                          · rcases hc (col 6) with h6 | h6 | h6
                            · exact e8 (h2.trans h6.symm)
                            · rcases hc (col 8) with h8 | h8 | h8
                              · exact e25 (h8.trans h9.symm)
                              · exact e21 (h6.trans h8.symm)
                              · rcases hc (col 19) with h19 | h19 | h19
                                · rcases hc (col 27) with h27 | h27 | h27
                                  · exact e49 (h19.trans h27.symm)
                                  · exact e22 (h6.trans h27.symm)
                                  · exact e34 (h11.trans h27.symm)
                                · exact e14 (h3.trans h19.symm)
                                · exact e26 (h8.trans h19.symm)
                            · rcases hc (col 8) with h8 | h8 | h8
                              · exact e25 (h8.trans h9.symm)
                              · rcases hc (col 20) with h20 | h20 | h20
                                · rcases hc (col 1) with h1 | h1 | h1
                                  · exact e6 (h1.trans h20.symm)
                                  · rcases hc (col 28) with h28 | h28 | h28
                                    · exact e11 (h2.trans h28.symm)
                                    · exact e7 (h1.trans h28.symm)
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · exact e23 (h7.trans h22.symm)
                                        · rcases hc (col 16) with h16 | h16 | h16
                                          · exact e41 (h16.trans h17.symm)
                                          · exact e43 (h16.trans h22.symm)
                                          · rcases hc (col 10) with h10 | h10 | h10
                                            · rcases hc (col 18) with h18 | h18 | h18
                                              · exact e30 (h10.trans h18.symm)
                                              · exact e47 (h18.trans h22.symm)
                                              · exact e48 (h18.trans h26.symm)
                                            · exact e18 (h5.trans h10.symm)
                                            · exact e29 (h10.trans h16.symm)
                                        · exact e54 (h22.trans h28.symm)
                                      · exact e5 (h1.trans h7.symm)
                                      · exact e24 (h7.trans h26.symm)
                                  · exact e4 (h1.trans h6.symm)
                                · exact e27 (h8.trans h20.symm)
                                · exact e51 (h20.trans h26.symm)
                              · exact e21 (h6.trans h8.symm)
                          · exact e1 (h0.trans h5.symm)
                        · exact e12 (h3.trans h9.symm)
                        · exact e28 (h9.trans h26.symm)
                      · exact e13 (h3.trans h13.symm)
                    · exact e58 (h24.trans h29.symm)
                    · exact e57 (h24.trans h26.symm)
                · exact e56 (h23.trans h29.symm)
                · exact e3 (h0.trans h23.symm)
            · exact e37 (h13.trans h29.symm)
          · exact e39 (h15.trans h25.symm)
          · exact e33 (h11.trans h15.symm)
      · exact e10 (h2.trans h25.symm)
      · rcases hc (col 28) with h28 | h28 | h28
        · exact e45 (h17.trans h28.symm)
        · rcases hc (col 11) with h11 | h11 | h11
          · rcases hc (col 15) with h15 | h15 | h15
            · exact e33 (h11.trans h15.symm)
            · exact e39 (h15.trans h25.symm)
            · rcases hc (col 0) with h0 | h0 | h0
              · rcases hc (col 1) with h1 | h1 | h1
                · rcases hc (col 6) with h6 | h6 | h6
                  · exact e4 (h1.trans h6.symm)
                  · rcases hc (col 27) with h27 | h27 | h27
                    · exact e34 (h11.trans h27.symm)
                    · exact e22 (h6.trans h27.symm)
                    · rcases hc (col 19) with h19 | h19 | h19
                      · rcases hc (col 3) with h3 | h3 | h3
                        · exact e14 (h3.trans h19.symm)
                        · rcases hc (col 8) with h8 | h8 | h8
                          · exact e26 (h8.trans h19.symm)
                          · exact e21 (h6.trans h8.symm)
                          · rcases hc (col 21) with h21 | h21 | h21
                            · rcases hc (col 9) with h9 | h9 | h9
                              · rcases hc (col 20) with h20 | h20 | h20
                                · exact e6 (h1.trans h20.symm)
                                · rcases hc (col 26) with h26 | h26 | h26
                                  · exact e28 (h9.trans h26.symm)
                                  · exact e51 (h20.trans h26.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · exact e0 (h0.trans h4.symm)
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · exact e5 (h1.trans h7.symm)
                                      · rcases hc (col 23) with h23 | h23 | h23
                                        · exact e3 (h0.trans h23.symm)
                                        · rcases hc (col 29) with h29 | h29 | h29
                                          · rcases hc (col 24) with h24 | h24 | h24
                                            · exact e58 (h24.trans h29.symm)
                                            · exact e15 (h3.trans h24.symm)
                                            · exact e57 (h24.trans h26.symm)
                                          · exact e56 (h23.trans h29.symm)
                                          · exact e37 (h13.trans h29.symm)
                                        · exact e55 (h23.trans h26.symm)
                                      · exact e24 (h7.trans h26.symm)
                                    · exact e17 (h4.trans h26.symm)
                                · exact e27 (h8.trans h20.symm)
                              · exact e12 (h3.trans h9.symm)
                              · exact e25 (h8.trans h9.symm)
                            · exact e53 (h21.trans h30.symm)
                            · exact e52 (h21.trans h27.symm)
                        · exact e13 (h3.trans h13.symm)
                      · exact e50 (h19.trans h30.symm)
                      · exact e49 (h19.trans h27.symm)
                  · exact e8 (h2.trans h6.symm)
                · exact e7 (h1.trans h28.symm)
                · rcases hc (col 3) with h3 | h3 | h3
                  · rcases hc (col 19) with h19 | h19 | h19
                    · exact e14 (h3.trans h19.symm)
                    · exact e50 (h19.trans h30.symm)
                    · rcases hc (col 27) with h27 | h27 | h27
                      · exact e34 (h11.trans h27.symm)
                      · rcases hc (col 6) with h6 | h6 | h6
                        · rcases hc (col 8) with h8 | h8 | h8
                          · exact e21 (h6.trans h8.symm)
                          · rcases hc (col 9) with h9 | h9 | h9
                            · exact e12 (h3.trans h9.symm)
                            · exact e25 (h8.trans h9.symm)
                            · rcases hc (col 20) with h20 | h20 | h20
                              · rcases hc (col 26) with h26 | h26 | h26
                                · exact e51 (h20.trans h26.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · exact e0 (h0.trans h4.symm)
                                  · exact e17 (h4.trans h26.symm)
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · exact e23 (h7.trans h22.symm)
                                      · exact e54 (h22.trans h28.symm)
                                      · rcases hc (col 16) with h16 | h16 | h16
                                        · exact e41 (h16.trans h17.symm)
                                        · rcases hc (col 10) with h10 | h10 | h10
                                          · rcases hc (col 18) with h18 | h18 | h18
                                            · exact e30 (h10.trans h18.symm)
                                            · exact e48 (h18.trans h26.symm)
                                            · exact e47 (h18.trans h22.symm)
                                          · exact e29 (h10.trans h16.symm)
                                          · exact e16 (h4.trans h10.symm)
                                        · exact e43 (h16.trans h22.symm)
                                    · exact e24 (h7.trans h26.symm)
                                    · exact e5 (h1.trans h7.symm)
                                · exact e28 (h9.trans h26.symm)
                              · exact e27 (h8.trans h20.symm)
                              · exact e6 (h1.trans h20.symm)
                          · exact e26 (h8.trans h19.symm)
                        · exact e22 (h6.trans h27.symm)
                        · exact e4 (h1.trans h6.symm)
                      · exact e49 (h19.trans h27.symm)
                  · rcases hc (col 5) with h5 | h5 | h5
                    · exact e1 (h0.trans h5.symm)
                    · rcases hc (col 6) with h6 | h6 | h6
                      · rcases hc (col 8) with h8 | h8 | h8
                        · exact e21 (h6.trans h8.symm)
                        · rcases hc (col 20) with h20 | h20 | h20
                          · rcases hc (col 26) with h26 | h26 | h26
                            · exact e51 (h20.trans h26.symm)
                            · rcases hc (col 4) with h4 | h4 | h4
                              · exact e0 (h0.trans h4.symm)
                              · exact e17 (h4.trans h26.symm)
                              · rcases hc (col 10) with h10 | h10 | h10
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · exact e23 (h7.trans h22.symm)
                                    · exact e54 (h22.trans h28.symm)
                                    · rcases hc (col 18) with h18 | h18 | h18
                                      · exact e30 (h10.trans h18.symm)
                                      · exact e48 (h18.trans h26.symm)
                                      · exact e47 (h18.trans h22.symm)
                                  · exact e24 (h7.trans h26.symm)
                                  · exact e5 (h1.trans h7.symm)
                                · exact e18 (h5.trans h10.symm)
                                · exact e16 (h4.trans h10.symm)
                            · rcases hc (col 4) with h4 | h4 | h4
                              · exact e0 (h0.trans h4.symm)
                              · rcases hc (col 9) with h9 | h9 | h9
                                · rcases hc (col 23) with h23 | h23 | h23
                                  · exact e3 (h0.trans h23.symm)
                                  · rcases hc (col 29) with h29 | h29 | h29
                                    · rcases hc (col 24) with h24 | h24 | h24
                                      · exact e58 (h24.trans h29.symm)
                                      · exact e15 (h3.trans h24.symm)
                                      · exact e57 (h24.trans h26.symm)
                                    · exact e56 (h23.trans h29.symm)
                                    · exact e37 (h13.trans h29.symm)
                                  · exact e55 (h23.trans h26.symm)
                                · exact e12 (h3.trans h9.symm)
                                · exact e28 (h9.trans h26.symm)
                              · exact e17 (h4.trans h26.symm)
                          · exact e27 (h8.trans h20.symm)
                          · exact e6 (h1.trans h20.symm)
                        · rcases hc (col 19) with h19 | h19 | h19
                          · rcases hc (col 9) with h9 | h9 | h9
                            · rcases hc (col 26) with h26 | h26 | h26
                              · exact e28 (h9.trans h26.symm)
                              · rcases hc (col 4) with h4 | h4 | h4
                                · exact e0 (h0.trans h4.symm)
                                · exact e17 (h4.trans h26.symm)
                                · rcases hc (col 10) with h10 | h10 | h10
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · exact e23 (h7.trans h22.symm)
                                      · exact e54 (h22.trans h28.symm)
                                      · rcases hc (col 18) with h18 | h18 | h18
                                        · exact e30 (h10.trans h18.symm)
                                        · exact e48 (h18.trans h26.symm)
                                        · exact e47 (h18.trans h22.symm)
                                    · exact e24 (h7.trans h26.symm)
                                    · exact e5 (h1.trans h7.symm)
                                  · exact e18 (h5.trans h10.symm)
                                  · exact e16 (h4.trans h10.symm)
                              · rcases hc (col 4) with h4 | h4 | h4
                                · exact e0 (h0.trans h4.symm)
                                · rcases hc (col 23) with h23 | h23 | h23
                                  · exact e3 (h0.trans h23.symm)
                                  · rcases hc (col 29) with h29 | h29 | h29
                                    · rcases hc (col 24) with h24 | h24 | h24
                                      · exact e58 (h24.trans h29.symm)
                                      · exact e15 (h3.trans h24.symm)
                                      · exact e57 (h24.trans h26.symm)
                                    · exact e56 (h23.trans h29.symm)
                                    · exact e37 (h13.trans h29.symm)
                                  · exact e55 (h23.trans h26.symm)
                                · exact e17 (h4.trans h26.symm)
                            · exact e12 (h3.trans h9.symm)
                            · exact e25 (h8.trans h9.symm)
                          · exact e14 (h3.trans h19.symm)
                          · exact e26 (h8.trans h19.symm)
                      · rcases hc (col 27) with h27 | h27 | h27
                        · exact e34 (h11.trans h27.symm)
                        · exact e22 (h6.trans h27.symm)
                        · rcases hc (col 19) with h19 | h19 | h19
                          · rcases hc (col 8) with h8 | h8 | h8
                            · exact e26 (h8.trans h19.symm)
                            · exact e21 (h6.trans h8.symm)
                            · rcases hc (col 21) with h21 | h21 | h21
                              · rcases hc (col 9) with h9 | h9 | h9
                                · rcases hc (col 26) with h26 | h26 | h26
                                  · exact e28 (h9.trans h26.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · exact e0 (h0.trans h4.symm)
                                    · exact e17 (h4.trans h26.symm)
                                    · rcases hc (col 10) with h10 | h10 | h10
                                      · rcases hc (col 7) with h7 | h7 | h7
                                        · rcases hc (col 22) with h22 | h22 | h22
                                          · exact e23 (h7.trans h22.symm)
                                          · exact e54 (h22.trans h28.symm)
                                          · rcases hc (col 18) with h18 | h18 | h18
                                            · exact e30 (h10.trans h18.symm)
                                            · exact e48 (h18.trans h26.symm)
                                            · exact e47 (h18.trans h22.symm)
                                        · exact e24 (h7.trans h26.symm)
                                        · exact e5 (h1.trans h7.symm)
                                      · exact e18 (h5.trans h10.symm)
                                      · exact e16 (h4.trans h10.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · exact e0 (h0.trans h4.symm)
                                    · rcases hc (col 23) with h23 | h23 | h23
                                      · exact e3 (h0.trans h23.symm)
                                      · rcases hc (col 29) with h29 | h29 | h29
                                        · rcases hc (col 24) with h24 | h24 | h24
                                          · exact e58 (h24.trans h29.symm)
                                          · exact e15 (h3.trans h24.symm)
                                          · exact e57 (h24.trans h26.symm)
                                        · exact e56 (h23.trans h29.symm)
                                        · exact e37 (h13.trans h29.symm)
                                      · exact e55 (h23.trans h26.symm)
                                    · exact e17 (h4.trans h26.symm)
                                · exact e12 (h3.trans h9.symm)
                                · exact e25 (h8.trans h9.symm)
                              · exact e20 (h5.trans h21.symm)
                              · exact e52 (h21.trans h27.symm)
                          · exact e14 (h3.trans h19.symm)
                          · exact e49 (h19.trans h27.symm)
                      · exact e4 (h1.trans h6.symm)
                    · rcases hc (col 21) with h21 | h21 | h21
                      · rcases hc (col 6) with h6 | h6 | h6
                        · rcases hc (col 8) with h8 | h8 | h8
                          · exact e21 (h6.trans h8.symm)
                          · rcases hc (col 20) with h20 | h20 | h20
                            · rcases hc (col 26) with h26 | h26 | h26
                              · exact e51 (h20.trans h26.symm)
                              · rcases hc (col 4) with h4 | h4 | h4
                                · exact e0 (h0.trans h4.symm)
                                · exact e17 (h4.trans h26.symm)
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · exact e23 (h7.trans h22.symm)
                                    · exact e54 (h22.trans h28.symm)
                                    · rcases hc (col 16) with h16 | h16 | h16
                                      · exact e41 (h16.trans h17.symm)
                                      · rcases hc (col 10) with h10 | h10 | h10
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e30 (h10.trans h18.symm)
                                          · exact e48 (h18.trans h26.symm)
                                          · exact e47 (h18.trans h22.symm)
                                        · exact e29 (h10.trans h16.symm)
                                        · exact e16 (h4.trans h10.symm)
                                      · exact e43 (h16.trans h22.symm)
                                  · exact e24 (h7.trans h26.symm)
                                  · exact e5 (h1.trans h7.symm)
                              · rcases hc (col 4) with h4 | h4 | h4
                                · exact e0 (h0.trans h4.symm)
                                · rcases hc (col 10) with h10 | h10 | h10
                                  · rcases hc (col 9) with h9 | h9 | h9
                                    · rcases hc (col 18) with h18 | h18 | h18
                                      · exact e30 (h10.trans h18.symm)
                                      · rcases hc (col 23) with h23 | h23 | h23
                                        · exact e3 (h0.trans h23.symm)
                                        · rcases hc (col 29) with h29 | h29 | h29
                                          · rcases hc (col 24) with h24 | h24 | h24
                                            · exact e58 (h24.trans h29.symm)
                                            · exact e15 (h3.trans h24.symm)
                                            · exact e57 (h24.trans h26.symm)
                                          · exact e56 (h23.trans h29.symm)
                                          · exact e37 (h13.trans h29.symm)
                                        · exact e55 (h23.trans h26.symm)
                                      · exact e48 (h18.trans h26.symm)
                                    · exact e12 (h3.trans h9.symm)
                                    · exact e28 (h9.trans h26.symm)
                                  · exact e16 (h4.trans h10.symm)
                                  · exact e18 (h5.trans h10.symm)
                                · exact e17 (h4.trans h26.symm)
                            · exact e27 (h8.trans h20.symm)
                            · exact e6 (h1.trans h20.symm)
                          · rcases hc (col 19) with h19 | h19 | h19
                            · rcases hc (col 9) with h9 | h9 | h9
                              · rcases hc (col 26) with h26 | h26 | h26
                                · exact e28 (h9.trans h26.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · exact e0 (h0.trans h4.symm)
                                  · exact e17 (h4.trans h26.symm)
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · exact e23 (h7.trans h22.symm)
                                      · exact e54 (h22.trans h28.symm)
                                      · rcases hc (col 16) with h16 | h16 | h16
                                        · exact e41 (h16.trans h17.symm)
                                        · rcases hc (col 10) with h10 | h10 | h10
                                          · rcases hc (col 18) with h18 | h18 | h18
                                            · exact e30 (h10.trans h18.symm)
                                            · exact e48 (h18.trans h26.symm)
                                            · exact e47 (h18.trans h22.symm)
                                          · exact e29 (h10.trans h16.symm)
                                          · exact e16 (h4.trans h10.symm)
                                        · exact e43 (h16.trans h22.symm)
                                    · exact e24 (h7.trans h26.symm)
                                    · exact e5 (h1.trans h7.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · exact e0 (h0.trans h4.symm)
                                  · rcases hc (col 10) with h10 | h10 | h10
                                    · rcases hc (col 18) with h18 | h18 | h18
                                      · exact e30 (h10.trans h18.symm)
                                      · rcases hc (col 23) with h23 | h23 | h23
                                        · exact e3 (h0.trans h23.symm)
                                        · rcases hc (col 29) with h29 | h29 | h29
                                          · rcases hc (col 24) with h24 | h24 | h24
                                            · exact e58 (h24.trans h29.symm)
                                            · exact e15 (h3.trans h24.symm)
                                            · exact e57 (h24.trans h26.symm)
                                          · exact e56 (h23.trans h29.symm)
                                          · exact e37 (h13.trans h29.symm)
                                        · exact e55 (h23.trans h26.symm)
                                      · exact e48 (h18.trans h26.symm)
                                    · exact e16 (h4.trans h10.symm)
                                    · exact e18 (h5.trans h10.symm)
                                  · exact e17 (h4.trans h26.symm)
                              · exact e12 (h3.trans h9.symm)
                              · exact e25 (h8.trans h9.symm)
                            · exact e14 (h3.trans h19.symm)
                            · exact e26 (h8.trans h19.symm)
                        · rcases hc (col 27) with h27 | h27 | h27
                          · exact e34 (h11.trans h27.symm)
                          · exact e22 (h6.trans h27.symm)
                          · rcases hc (col 19) with h19 | h19 | h19
                            · rcases hc (col 8) with h8 | h8 | h8
                              · exact e26 (h8.trans h19.symm)
                              · exact e21 (h6.trans h8.symm)
                              · rcases hc (col 9) with h9 | h9 | h9
                                · rcases hc (col 26) with h26 | h26 | h26
                                  · exact e28 (h9.trans h26.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · exact e0 (h0.trans h4.symm)
                                    · exact e17 (h4.trans h26.symm)
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · exact e23 (h7.trans h22.symm)
                                        · exact e54 (h22.trans h28.symm)
                                        · rcases hc (col 16) with h16 | h16 | h16
                                          · exact e41 (h16.trans h17.symm)
                                          · rcases hc (col 10) with h10 | h10 | h10
                                            · rcases hc (col 18) with h18 | h18 | h18
                                              · exact e30 (h10.trans h18.symm)
                                              · exact e48 (h18.trans h26.symm)
                                              · exact e47 (h18.trans h22.symm)
                                            · exact e29 (h10.trans h16.symm)
                                            · exact e16 (h4.trans h10.symm)
                                          · exact e43 (h16.trans h22.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · exact e5 (h1.trans h7.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · exact e0 (h0.trans h4.symm)
                                    · rcases hc (col 10) with h10 | h10 | h10
                                      · rcases hc (col 18) with h18 | h18 | h18
                                        · exact e30 (h10.trans h18.symm)
                                        · rcases hc (col 23) with h23 | h23 | h23
                                          · exact e3 (h0.trans h23.symm)
                                          · rcases hc (col 29) with h29 | h29 | h29
                                            · rcases hc (col 24) with h24 | h24 | h24
                                              · exact e58 (h24.trans h29.symm)
                                              · exact e15 (h3.trans h24.symm)
                                              · exact e57 (h24.trans h26.symm)
                                            · exact e56 (h23.trans h29.symm)
                                            · exact e37 (h13.trans h29.symm)
                                          · exact e55 (h23.trans h26.symm)
                                        · exact e48 (h18.trans h26.symm)
                                      · exact e16 (h4.trans h10.symm)
                                      · exact e18 (h5.trans h10.symm)
                                    · exact e17 (h4.trans h26.symm)
                                · exact e12 (h3.trans h9.symm)
                                · exact e25 (h8.trans h9.symm)
                            · exact e14 (h3.trans h19.symm)
                            · exact e49 (h19.trans h27.symm)
                        · exact e4 (h1.trans h6.symm)
                      · exact e53 (h21.trans h30.symm)
                      · exact e20 (h5.trans h21.symm)
                  · exact e13 (h3.trans h13.symm)
              · rcases hc (col 5) with h5 | h5 | h5
                · exact e19 (h5.trans h11.symm)
                · exact e1 (h0.trans h5.symm)
                · rcases hc (col 21) with h21 | h21 | h21
                  · rcases hc (col 1) with h1 | h1 | h1
                    · rcases hc (col 6) with h6 | h6 | h6
                      · exact e4 (h1.trans h6.symm)
                      · rcases hc (col 27) with h27 | h27 | h27
                        · exact e34 (h11.trans h27.symm)
                        · exact e22 (h6.trans h27.symm)
                        · rcases hc (col 19) with h19 | h19 | h19
                          · rcases hc (col 3) with h3 | h3 | h3
                            · exact e14 (h3.trans h19.symm)
                            · rcases hc (col 8) with h8 | h8 | h8
                              · exact e26 (h8.trans h19.symm)
                              · exact e21 (h6.trans h8.symm)
                              · rcases hc (col 9) with h9 | h9 | h9
                                · rcases hc (col 20) with h20 | h20 | h20
                                  · exact e6 (h1.trans h20.symm)
                                  · rcases hc (col 26) with h26 | h26 | h26
                                    · exact e28 (h9.trans h26.symm)
                                    · exact e51 (h20.trans h26.symm)
                                    · rcases hc (col 4) with h4 | h4 | h4
                                      · rcases hc (col 10) with h10 | h10 | h10
                                        · exact e16 (h4.trans h10.symm)
                                        · rcases hc (col 16) with h16 | h16 | h16
                                          · exact e41 (h16.trans h17.symm)
                                          · exact e29 (h10.trans h16.symm)
                                          · rcases hc (col 22) with h22 | h22 | h22
                                            · rcases hc (col 18) with h18 | h18 | h18
                                              · exact e47 (h18.trans h22.symm)
                                              · exact e30 (h10.trans h18.symm)
                                              · exact e48 (h18.trans h26.symm)
                                            · exact e54 (h22.trans h28.symm)
                                            · exact e43 (h16.trans h22.symm)
                                        · exact e18 (h5.trans h10.symm)
                                      · exact e0 (h0.trans h4.symm)
                                      · exact e17 (h4.trans h26.symm)
                                  · exact e27 (h8.trans h20.symm)
                                · exact e12 (h3.trans h9.symm)
                                · exact e25 (h8.trans h9.symm)
                            · exact e13 (h3.trans h13.symm)
                          · exact e50 (h19.trans h30.symm)
                          · exact e49 (h19.trans h27.symm)
                      · exact e8 (h2.trans h6.symm)
                    · exact e7 (h1.trans h28.symm)
                    · rcases hc (col 3) with h3 | h3 | h3
                      · rcases hc (col 19) with h19 | h19 | h19
                        · exact e14 (h3.trans h19.symm)
                        · exact e50 (h19.trans h30.symm)
                        · rcases hc (col 27) with h27 | h27 | h27
                          · exact e34 (h11.trans h27.symm)
                          · rcases hc (col 6) with h6 | h6 | h6
                            · rcases hc (col 8) with h8 | h8 | h8
                              · exact e21 (h6.trans h8.symm)
                              · rcases hc (col 9) with h9 | h9 | h9
                                · exact e12 (h3.trans h9.symm)
                                · exact e25 (h8.trans h9.symm)
                                · rcases hc (col 20) with h20 | h20 | h20
                                  · rcases hc (col 26) with h26 | h26 | h26
                                    · exact e51 (h20.trans h26.symm)
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · exact e23 (h7.trans h22.symm)
                                        · exact e54 (h22.trans h28.symm)
                                        · rcases hc (col 16) with h16 | h16 | h16
                                          · exact e41 (h16.trans h17.symm)
                                          · rcases hc (col 10) with h10 | h10 | h10
                                            · rcases hc (col 18) with h18 | h18 | h18
                                              · exact e30 (h10.trans h18.symm)
                                              · exact e48 (h18.trans h26.symm)
                                              · exact e47 (h18.trans h22.symm)
                                            · exact e29 (h10.trans h16.symm)
                                            · exact e18 (h5.trans h10.symm)
                                          · exact e43 (h16.trans h22.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · exact e5 (h1.trans h7.symm)
                                    · exact e28 (h9.trans h26.symm)
                                  · exact e27 (h8.trans h20.symm)
                                  · exact e6 (h1.trans h20.symm)
                              · exact e26 (h8.trans h19.symm)
                            · exact e22 (h6.trans h27.symm)
                            · exact e4 (h1.trans h6.symm)
                          · exact e49 (h19.trans h27.symm)
                      · rcases hc (col 6) with h6 | h6 | h6
                        · rcases hc (col 8) with h8 | h8 | h8
                          · exact e21 (h6.trans h8.symm)
                          · rcases hc (col 20) with h20 | h20 | h20
                            · rcases hc (col 26) with h26 | h26 | h26
                              · exact e51 (h20.trans h26.symm)
                              · rcases hc (col 7) with h7 | h7 | h7
                                · rcases hc (col 22) with h22 | h22 | h22
                                  · exact e23 (h7.trans h22.symm)
                                  · exact e54 (h22.trans h28.symm)
                                  · rcases hc (col 16) with h16 | h16 | h16
                                    · exact e41 (h16.trans h17.symm)
                                    · rcases hc (col 10) with h10 | h10 | h10
                                      · rcases hc (col 18) with h18 | h18 | h18
                                        · exact e30 (h10.trans h18.symm)
                                        · exact e48 (h18.trans h26.symm)
                                        · exact e47 (h18.trans h22.symm)
                                      · exact e29 (h10.trans h16.symm)
                                      · exact e18 (h5.trans h10.symm)
                                    · exact e43 (h16.trans h22.symm)
                                · exact e24 (h7.trans h26.symm)
                                · exact e5 (h1.trans h7.symm)
                              · rcases hc (col 4) with h4 | h4 | h4
                                · rcases hc (col 10) with h10 | h10 | h10
                                  · exact e16 (h4.trans h10.symm)
                                  · rcases hc (col 16) with h16 | h16 | h16
                                    · exact e41 (h16.trans h17.symm)
                                    · exact e29 (h10.trans h16.symm)
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · rcases hc (col 18) with h18 | h18 | h18
                                        · exact e47 (h18.trans h22.symm)
                                        · exact e30 (h10.trans h18.symm)
                                        · exact e48 (h18.trans h26.symm)
                                      · exact e54 (h22.trans h28.symm)
                                      · exact e43 (h16.trans h22.symm)
                                  · exact e18 (h5.trans h10.symm)
                                · exact e0 (h0.trans h4.symm)
                                · exact e17 (h4.trans h26.symm)
                            · exact e27 (h8.trans h20.symm)
                            · exact e6 (h1.trans h20.symm)
                          · rcases hc (col 19) with h19 | h19 | h19
                            · rcases hc (col 9) with h9 | h9 | h9
                              · rcases hc (col 26) with h26 | h26 | h26
                                · exact e28 (h9.trans h26.symm)
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · exact e23 (h7.trans h22.symm)
                                    · exact e54 (h22.trans h28.symm)
                                    · rcases hc (col 16) with h16 | h16 | h16
                                      · exact e41 (h16.trans h17.symm)
                                      · rcases hc (col 10) with h10 | h10 | h10
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e30 (h10.trans h18.symm)
                                          · exact e48 (h18.trans h26.symm)
                                          · exact e47 (h18.trans h22.symm)
                                        · exact e29 (h10.trans h16.symm)
                                        · exact e18 (h5.trans h10.symm)
                                      · exact e43 (h16.trans h22.symm)
                                  · exact e24 (h7.trans h26.symm)
                                  · exact e5 (h1.trans h7.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · rcases hc (col 10) with h10 | h10 | h10
                                    · exact e16 (h4.trans h10.symm)
                                    · rcases hc (col 16) with h16 | h16 | h16
                                      · exact e41 (h16.trans h17.symm)
                                      · exact e29 (h10.trans h16.symm)
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e47 (h18.trans h22.symm)
                                          · exact e30 (h10.trans h18.symm)
                                          · exact e48 (h18.trans h26.symm)
                                        · exact e54 (h22.trans h28.symm)
                                        · exact e43 (h16.trans h22.symm)
                                    · exact e18 (h5.trans h10.symm)
                                  · exact e0 (h0.trans h4.symm)
                                  · exact e17 (h4.trans h26.symm)
                              · exact e12 (h3.trans h9.symm)
                              · exact e25 (h8.trans h9.symm)
                            · exact e14 (h3.trans h19.symm)
                            · exact e26 (h8.trans h19.symm)
                        · rcases hc (col 27) with h27 | h27 | h27
                          · exact e34 (h11.trans h27.symm)
                          · exact e22 (h6.trans h27.symm)
                          · rcases hc (col 19) with h19 | h19 | h19
                            · rcases hc (col 8) with h8 | h8 | h8
                              · exact e26 (h8.trans h19.symm)
                              · exact e21 (h6.trans h8.symm)
                              · rcases hc (col 9) with h9 | h9 | h9
                                · rcases hc (col 26) with h26 | h26 | h26
                                  · exact e28 (h9.trans h26.symm)
                                  · rcases hc (col 7) with h7 | h7 | h7
                                    · rcases hc (col 22) with h22 | h22 | h22
                                      · exact e23 (h7.trans h22.symm)
                                      · exact e54 (h22.trans h28.symm)
                                      · rcases hc (col 16) with h16 | h16 | h16
                                        · exact e41 (h16.trans h17.symm)
                                        · rcases hc (col 10) with h10 | h10 | h10
                                          · rcases hc (col 18) with h18 | h18 | h18
                                            · exact e30 (h10.trans h18.symm)
                                            · exact e48 (h18.trans h26.symm)
                                            · exact e47 (h18.trans h22.symm)
                                          · exact e29 (h10.trans h16.symm)
                                          · exact e18 (h5.trans h10.symm)
                                        · exact e43 (h16.trans h22.symm)
                                    · exact e24 (h7.trans h26.symm)
                                    · exact e5 (h1.trans h7.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · rcases hc (col 10) with h10 | h10 | h10
                                      · exact e16 (h4.trans h10.symm)
                                      · rcases hc (col 16) with h16 | h16 | h16
                                        · exact e41 (h16.trans h17.symm)
                                        · exact e29 (h10.trans h16.symm)
                                        · rcases hc (col 22) with h22 | h22 | h22
                                          · rcases hc (col 18) with h18 | h18 | h18
                                            · exact e47 (h18.trans h22.symm)
                                            · exact e30 (h10.trans h18.symm)
                                            · exact e48 (h18.trans h26.symm)
                                          · exact e54 (h22.trans h28.symm)
                                          · exact e43 (h16.trans h22.symm)
                                      · exact e18 (h5.trans h10.symm)
                                    · exact e0 (h0.trans h4.symm)
                                    · exact e17 (h4.trans h26.symm)
                                · exact e12 (h3.trans h9.symm)
                                · exact e25 (h8.trans h9.symm)
                            · exact e14 (h3.trans h19.symm)
                            · exact e49 (h19.trans h27.symm)
                        · exact e4 (h1.trans h6.symm)
                      · exact e13 (h3.trans h13.symm)
                  · exact e53 (h21.trans h30.symm)
                  · exact e20 (h5.trans h21.symm)
              · exact e2 (h0.trans h15.symm)
          · rcases hc (col 1) with h1 | h1 | h1
            · rcases hc (col 6) with h6 | h6 | h6
              · exact e4 (h1.trans h6.symm)
              · rcases hc (col 3) with h3 | h3 | h3
                · rcases hc (col 19) with h19 | h19 | h19
                  · exact e14 (h3.trans h19.symm)
                  · exact e50 (h19.trans h30.symm)
                  · rcases hc (col 8) with h8 | h8 | h8
                    · rcases hc (col 27) with h27 | h27 | h27
                      · rcases hc (col 21) with h21 | h21 | h21
                        · exact e52 (h21.trans h27.symm)
                        · exact e53 (h21.trans h30.symm)
                        · rcases hc (col 5) with h5 | h5 | h5
                          · rcases hc (col 16) with h16 | h16 | h16
                            · exact e41 (h16.trans h17.symm)
                            · rcases hc (col 10) with h10 | h10 | h10
                              · exact e18 (h5.trans h10.symm)
                              · exact e29 (h10.trans h16.symm)
                              · rcases hc (col 0) with h0 | h0 | h0
                                · exact e1 (h0.trans h5.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · rcases hc (col 26) with h26 | h26 | h26
                                    · exact e17 (h4.trans h26.symm)
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · exact e5 (h1.trans h7.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e47 (h18.trans h22.symm)
                                          · exact e48 (h18.trans h26.symm)
                                          · exact e30 (h10.trans h18.symm)
                                        · exact e43 (h16.trans h22.symm)
                                        · exact e23 (h7.trans h22.symm)
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · exact e5 (h1.trans h7.symm)
                                      · rcases hc (col 9) with h9 | h9 | h9
                                        · exact e12 (h3.trans h9.symm)
                                        · rcases hc (col 20) with h20 | h20 | h20
                                          · exact e6 (h1.trans h20.symm)
                                          · rcases hc (col 23) with h23 | h23 | h23
                                            · rcases hc (col 29) with h29 | h29 | h29
                                              · exact e56 (h23.trans h29.symm)
                                              · rcases hc (col 24) with h24 | h24 | h24
                                                · exact e15 (h3.trans h24.symm)
                                                · exact e58 (h24.trans h29.symm)
                                                · exact e57 (h24.trans h26.symm)
                                              · exact e37 (h13.trans h29.symm)
                                            · exact e3 (h0.trans h23.symm)
                                            · exact e55 (h23.trans h26.symm)
                                          · exact e51 (h20.trans h26.symm)
                                        · exact e28 (h9.trans h26.symm)
                                      · exact e24 (h7.trans h26.symm)
                                  · exact e0 (h0.trans h4.symm)
                                  · exact e16 (h4.trans h10.symm)
                                · rcases hc (col 15) with h15 | h15 | h15
                                  · rcases hc (col 29) with h29 | h29 | h29
                                    · exact e40 (h15.trans h29.symm)
                                    · rcases hc (col 23) with h23 | h23 | h23
                                      · rcases hc (col 24) with h24 | h24 | h24
                                        · exact e15 (h3.trans h24.symm)
                                        · exact e58 (h24.trans h29.symm)
                                        · rcases hc (col 26) with h26 | h26 | h26
                                          · exact e55 (h23.trans h26.symm)
                                          · rcases hc (col 4) with h4 | h4 | h4
                                            · rcases hc (col 7) with h7 | h7 | h7
                                              · exact e5 (h1.trans h7.symm)
                                              · exact e24 (h7.trans h26.symm)
                                              · rcases hc (col 22) with h22 | h22 | h22
                                                · rcases hc (col 18) with h18 | h18 | h18
                                                  · exact e47 (h18.trans h22.symm)
                                                  · exact e48 (h18.trans h26.symm)
                                                  · exact e30 (h10.trans h18.symm)
                                                · exact e43 (h16.trans h22.symm)
                                                · exact e23 (h7.trans h22.symm)
                                            · exact e17 (h4.trans h26.symm)
                                            · exact e0 (h0.trans h4.symm)
                                          · exact e57 (h24.trans h26.symm)
                                      · exact e56 (h23.trans h29.symm)
                                      · exact e3 (h0.trans h23.symm)
                                    · exact e37 (h13.trans h29.symm)
                                  · exact e33 (h11.trans h15.symm)
                                  · exact e2 (h0.trans h15.symm)
                            · exact e42 (h16.trans h21.symm)
                          · exact e19 (h5.trans h11.symm)
                          · exact e20 (h5.trans h21.symm)
                      · exact e22 (h6.trans h27.symm)
                      · exact e49 (h19.trans h27.symm)
                    · exact e21 (h6.trans h8.symm)
                    · exact e26 (h8.trans h19.symm)
                · rcases hc (col 5) with h5 | h5 | h5
                  · rcases hc (col 21) with h21 | h21 | h21
                    · exact e20 (h5.trans h21.symm)
                    · exact e53 (h21.trans h30.symm)
                    · rcases hc (col 16) with h16 | h16 | h16
                      · exact e41 (h16.trans h17.symm)
                      · rcases hc (col 10) with h10 | h10 | h10
                        · exact e18 (h5.trans h10.symm)
                        · exact e29 (h10.trans h16.symm)
                        · rcases hc (col 27) with h27 | h27 | h27
                          · rcases hc (col 19) with h19 | h19 | h19
                            · exact e49 (h19.trans h27.symm)
                            · exact e14 (h3.trans h19.symm)
                            · rcases hc (col 8) with h8 | h8 | h8
                              · rcases hc (col 9) with h9 | h9 | h9
                                · exact e25 (h8.trans h9.symm)
                                · exact e12 (h3.trans h9.symm)
                                · rcases hc (col 26) with h26 | h26 | h26
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · exact e17 (h4.trans h26.symm)
                                    · rcases hc (col 0) with h0 | h0 | h0
                                      · exact e1 (h0.trans h5.symm)
                                      · exact e0 (h0.trans h4.symm)
                                      · rcases hc (col 15) with h15 | h15 | h15
                                        · rcases hc (col 29) with h29 | h29 | h29
                                          · exact e40 (h15.trans h29.symm)
                                          · rcases hc (col 23) with h23 | h23 | h23
                                            · exact e55 (h23.trans h26.symm)
                                            · exact e56 (h23.trans h29.symm)
                                            · exact e3 (h0.trans h23.symm)
                                          · exact e37 (h13.trans h29.symm)
                                        · exact e33 (h11.trans h15.symm)
                                        · exact e2 (h0.trans h15.symm)
                                    · exact e16 (h4.trans h10.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · exact e5 (h1.trans h7.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e47 (h18.trans h22.symm)
                                          · exact e48 (h18.trans h26.symm)
                                          · exact e30 (h10.trans h18.symm)
                                        · exact e43 (h16.trans h22.symm)
                                        · exact e23 (h7.trans h22.symm)
                                    · exact e17 (h4.trans h26.symm)
                                    · exact e16 (h4.trans h10.symm)
                                  · exact e28 (h9.trans h26.symm)
                              · exact e21 (h6.trans h8.symm)
                              · exact e26 (h8.trans h19.symm)
                          · exact e22 (h6.trans h27.symm)
                          · exact e52 (h21.trans h27.symm)
                      · exact e42 (h16.trans h21.symm)
                  · exact e19 (h5.trans h11.symm)
                  · rcases hc (col 21) with h21 | h21 | h21
                    · rcases hc (col 27) with h27 | h27 | h27
                      · exact e52 (h21.trans h27.symm)
                      · exact e22 (h6.trans h27.symm)
                      · rcases hc (col 19) with h19 | h19 | h19
                        · rcases hc (col 8) with h8 | h8 | h8
                          · exact e26 (h8.trans h19.symm)
                          · exact e21 (h6.trans h8.symm)
                          · rcases hc (col 9) with h9 | h9 | h9
                            · rcases hc (col 20) with h20 | h20 | h20
                              · exact e6 (h1.trans h20.symm)
                              · rcases hc (col 26) with h26 | h26 | h26
                                · exact e28 (h9.trans h26.symm)
                                · exact e51 (h20.trans h26.symm)
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · exact e5 (h1.trans h7.symm)
                                  · rcases hc (col 24) with h24 | h24 | h24
                                    · rcases hc (col 29) with h29 | h29 | h29
                                      · exact e58 (h24.trans h29.symm)
                                      · rcases hc (col 23) with h23 | h23 | h23
                                        · rcases hc (col 0) with h0 | h0 | h0
                                          · exact e3 (h0.trans h23.symm)
                                          · rcases hc (col 4) with h4 | h4 | h4
                                            · rcases hc (col 10) with h10 | h10 | h10
                                              · exact e16 (h4.trans h10.symm)
                                              · rcases hc (col 16) with h16 | h16 | h16
                                                · exact e41 (h16.trans h17.symm)
                                                · exact e29 (h10.trans h16.symm)
                                                · rcases hc (col 22) with h22 | h22 | h22
                                                  · rcases hc (col 18) with h18 | h18 | h18
                                                    · exact e47 (h18.trans h22.symm)
                                                    · exact e30 (h10.trans h18.symm)
                                                    · exact e48 (h18.trans h26.symm)
                                                  · exact e23 (h7.trans h22.symm)
                                                  · exact e43 (h16.trans h22.symm)
                                              · exact e18 (h5.trans h10.symm)
                                            · exact e0 (h0.trans h4.symm)
                                            · exact e17 (h4.trans h26.symm)
                                          · exact e1 (h0.trans h5.symm)
                                        · exact e56 (h23.trans h29.symm)
                                        · exact e55 (h23.trans h26.symm)
                                      · exact e37 (h13.trans h29.symm)
                                    · exact e15 (h3.trans h24.symm)
                                    · exact e57 (h24.trans h26.symm)
                                  · exact e24 (h7.trans h26.symm)
                              · exact e27 (h8.trans h20.symm)
                            · exact e12 (h3.trans h9.symm)
                            · exact e25 (h8.trans h9.symm)
                        · exact e14 (h3.trans h19.symm)
                        · exact e49 (h19.trans h27.symm)
                    · exact e53 (h21.trans h30.symm)
                    · exact e20 (h5.trans h21.symm)
                · exact e13 (h3.trans h13.symm)
              · exact e8 (h2.trans h6.symm)
            · exact e7 (h1.trans h28.symm)
            · rcases hc (col 3) with h3 | h3 | h3
              · rcases hc (col 19) with h19 | h19 | h19
                · exact e14 (h3.trans h19.symm)
                · exact e50 (h19.trans h30.symm)
                · rcases hc (col 27) with h27 | h27 | h27
                  · rcases hc (col 6) with h6 | h6 | h6
                    · exact e22 (h6.trans h27.symm)
                    · rcases hc (col 8) with h8 | h8 | h8
                      · rcases hc (col 21) with h21 | h21 | h21
                        · exact e52 (h21.trans h27.symm)
                        · exact e53 (h21.trans h30.symm)
                        · rcases hc (col 5) with h5 | h5 | h5
                          · rcases hc (col 16) with h16 | h16 | h16
                            · exact e41 (h16.trans h17.symm)
                            · rcases hc (col 10) with h10 | h10 | h10
                              · exact e18 (h5.trans h10.symm)
                              · exact e29 (h10.trans h16.symm)
                              · rcases hc (col 20) with h20 | h20 | h20
                                · exact e27 (h8.trans h20.symm)
                                · rcases hc (col 26) with h26 | h26 | h26
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · exact e17 (h4.trans h26.symm)
                                    · rcases hc (col 0) with h0 | h0 | h0
                                      · exact e1 (h0.trans h5.symm)
                                      · exact e0 (h0.trans h4.symm)
                                      · rcases hc (col 15) with h15 | h15 | h15
                                        · rcases hc (col 29) with h29 | h29 | h29
                                          · exact e40 (h15.trans h29.symm)
                                          · rcases hc (col 23) with h23 | h23 | h23
                                            · exact e55 (h23.trans h26.symm)
                                            · exact e56 (h23.trans h29.symm)
                                            · exact e3 (h0.trans h23.symm)
                                          · exact e37 (h13.trans h29.symm)
                                        · exact e33 (h11.trans h15.symm)
                                        · exact e2 (h0.trans h15.symm)
                                    · exact e16 (h4.trans h10.symm)
                                  · exact e51 (h20.trans h26.symm)
                                  · rcases hc (col 9) with h9 | h9 | h9
                                    · exact e12 (h3.trans h9.symm)
                                    · rcases hc (col 24) with h24 | h24 | h24
                                      · exact e15 (h3.trans h24.symm)
                                      · rcases hc (col 29) with h29 | h29 | h29
                                        · rcases hc (col 15) with h15 | h15 | h15
                                          · exact e40 (h15.trans h29.symm)
                                          · exact e33 (h11.trans h15.symm)
                                          · rcases hc (col 0) with h0 | h0 | h0
                                            · exact e1 (h0.trans h5.symm)
                                            · rcases hc (col 23) with h23 | h23 | h23
                                              · exact e56 (h23.trans h29.symm)
                                              · exact e3 (h0.trans h23.symm)
                                              · exact e55 (h23.trans h26.symm)
                                            · exact e2 (h0.trans h15.symm)
                                        · exact e58 (h24.trans h29.symm)
                                        · exact e37 (h13.trans h29.symm)
                                      · exact e57 (h24.trans h26.symm)
                                    · exact e28 (h9.trans h26.symm)
                                · exact e6 (h1.trans h20.symm)
                            · exact e42 (h16.trans h21.symm)
                          · exact e19 (h5.trans h11.symm)
                          · exact e20 (h5.trans h21.symm)
                      · exact e21 (h6.trans h8.symm)
                      · exact e26 (h8.trans h19.symm)
                    · exact e4 (h1.trans h6.symm)
                  · exact e34 (h11.trans h27.symm)
                  · exact e49 (h19.trans h27.symm)
              · rcases hc (col 5) with h5 | h5 | h5
                · rcases hc (col 21) with h21 | h21 | h21
                  · exact e20 (h5.trans h21.symm)
                  · exact e53 (h21.trans h30.symm)
                  · rcases hc (col 16) with h16 | h16 | h16
                    · exact e41 (h16.trans h17.symm)
                    · rcases hc (col 10) with h10 | h10 | h10
                      · exact e18 (h5.trans h10.symm)
                      · exact e29 (h10.trans h16.symm)
                      · rcases hc (col 27) with h27 | h27 | h27
                        · rcases hc (col 6) with h6 | h6 | h6
                          · exact e22 (h6.trans h27.symm)
                          · rcases hc (col 19) with h19 | h19 | h19
                            · exact e49 (h19.trans h27.symm)
                            · exact e14 (h3.trans h19.symm)
                            · rcases hc (col 8) with h8 | h8 | h8
                              · rcases hc (col 9) with h9 | h9 | h9
                                · exact e25 (h8.trans h9.symm)
                                · exact e12 (h3.trans h9.symm)
                                · rcases hc (col 20) with h20 | h20 | h20
                                  · exact e27 (h8.trans h20.symm)
                                  · rcases hc (col 26) with h26 | h26 | h26
                                    · rcases hc (col 4) with h4 | h4 | h4
                                      · exact e17 (h4.trans h26.symm)
                                      · rcases hc (col 0) with h0 | h0 | h0
                                        · exact e1 (h0.trans h5.symm)
                                        · exact e0 (h0.trans h4.symm)
                                        · rcases hc (col 15) with h15 | h15 | h15
                                          · rcases hc (col 29) with h29 | h29 | h29
                                            · exact e40 (h15.trans h29.symm)
                                            · rcases hc (col 23) with h23 | h23 | h23
                                              · exact e55 (h23.trans h26.symm)
                                              · exact e56 (h23.trans h29.symm)
                                              · exact e3 (h0.trans h23.symm)
                                            · exact e37 (h13.trans h29.symm)
                                          · exact e33 (h11.trans h15.symm)
                                          · exact e2 (h0.trans h15.symm)
                                      · exact e16 (h4.trans h10.symm)
                                    · exact e51 (h20.trans h26.symm)
                                    · exact e28 (h9.trans h26.symm)
                                  · exact e6 (h1.trans h20.symm)
                              · exact e21 (h6.trans h8.symm)
                              · exact e26 (h8.trans h19.symm)
                          · exact e4 (h1.trans h6.symm)
                        · exact e34 (h11.trans h27.symm)
                        · exact e52 (h21.trans h27.symm)
                    · exact e42 (h16.trans h21.symm)
                · exact e19 (h5.trans h11.symm)
                · rcases hc (col 21) with h21 | h21 | h21
                  · rcases hc (col 27) with h27 | h27 | h27
                    · exact e52 (h21.trans h27.symm)
                    · exact e34 (h11.trans h27.symm)
                    · rcases hc (col 19) with h19 | h19 | h19
                      · rcases hc (col 0) with h0 | h0 | h0
                        · rcases hc (col 15) with h15 | h15 | h15
                          · exact e2 (h0.trans h15.symm)
                          · exact e33 (h11.trans h15.symm)
                          · rcases hc (col 6) with h6 | h6 | h6
                            · rcases hc (col 8) with h8 | h8 | h8
                              · exact e21 (h6.trans h8.symm)
                              · rcases hc (col 20) with h20 | h20 | h20
                                · rcases hc (col 26) with h26 | h26 | h26
                                  · exact e51 (h20.trans h26.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · exact e0 (h0.trans h4.symm)
                                    · exact e17 (h4.trans h26.symm)
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · exact e23 (h7.trans h22.symm)
                                        · exact e54 (h22.trans h28.symm)
                                        · rcases hc (col 16) with h16 | h16 | h16
                                          · exact e41 (h16.trans h17.symm)
                                          · rcases hc (col 10) with h10 | h10 | h10
                                            · rcases hc (col 18) with h18 | h18 | h18
                                              · exact e30 (h10.trans h18.symm)
                                              · exact e48 (h18.trans h26.symm)
                                              · exact e47 (h18.trans h22.symm)
                                            · exact e29 (h10.trans h16.symm)
                                            · exact e16 (h4.trans h10.symm)
                                          · exact e43 (h16.trans h22.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · exact e5 (h1.trans h7.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · exact e0 (h0.trans h4.symm)
                                    · rcases hc (col 10) with h10 | h10 | h10
                                      · rcases hc (col 9) with h9 | h9 | h9
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e30 (h10.trans h18.symm)
                                          · rcases hc (col 23) with h23 | h23 | h23
                                            · exact e3 (h0.trans h23.symm)
                                            · rcases hc (col 29) with h29 | h29 | h29
                                              · rcases hc (col 24) with h24 | h24 | h24
                                                · exact e58 (h24.trans h29.symm)
                                                · exact e15 (h3.trans h24.symm)
                                                · exact e57 (h24.trans h26.symm)
                                              · exact e56 (h23.trans h29.symm)
                                              · exact e37 (h13.trans h29.symm)
                                            · exact e55 (h23.trans h26.symm)
                                          · exact e48 (h18.trans h26.symm)
                                        · exact e12 (h3.trans h9.symm)
                                        · exact e28 (h9.trans h26.symm)
                                      · exact e16 (h4.trans h10.symm)
                                      · exact e18 (h5.trans h10.symm)
                                    · exact e17 (h4.trans h26.symm)
                                · exact e27 (h8.trans h20.symm)
                                · exact e6 (h1.trans h20.symm)
                              · rcases hc (col 9) with h9 | h9 | h9
                                · rcases hc (col 26) with h26 | h26 | h26
                                  · exact e28 (h9.trans h26.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · exact e0 (h0.trans h4.symm)
                                    · exact e17 (h4.trans h26.symm)
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · exact e23 (h7.trans h22.symm)
                                        · exact e54 (h22.trans h28.symm)
                                        · rcases hc (col 16) with h16 | h16 | h16
                                          · exact e41 (h16.trans h17.symm)
                                          · rcases hc (col 10) with h10 | h10 | h10
                                            · rcases hc (col 18) with h18 | h18 | h18
                                              · exact e30 (h10.trans h18.symm)
                                              · exact e48 (h18.trans h26.symm)
                                              · exact e47 (h18.trans h22.symm)
                                            · exact e29 (h10.trans h16.symm)
                                            · exact e16 (h4.trans h10.symm)
                                          · exact e43 (h16.trans h22.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · exact e5 (h1.trans h7.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · exact e0 (h0.trans h4.symm)
                                    · rcases hc (col 10) with h10 | h10 | h10
                                      · rcases hc (col 18) with h18 | h18 | h18
                                        · exact e30 (h10.trans h18.symm)
                                        · rcases hc (col 23) with h23 | h23 | h23
                                          · exact e3 (h0.trans h23.symm)
                                          · rcases hc (col 29) with h29 | h29 | h29
                                            · rcases hc (col 24) with h24 | h24 | h24
                                              · exact e58 (h24.trans h29.symm)
                                              · exact e15 (h3.trans h24.symm)
                                              · exact e57 (h24.trans h26.symm)
                                            · exact e56 (h23.trans h29.symm)
                                            · exact e37 (h13.trans h29.symm)
                                          · exact e55 (h23.trans h26.symm)
                                        · exact e48 (h18.trans h26.symm)
                                      · exact e16 (h4.trans h10.symm)
                                      · exact e18 (h5.trans h10.symm)
                                    · exact e17 (h4.trans h26.symm)
                                · exact e12 (h3.trans h9.symm)
                                · exact e25 (h8.trans h9.symm)
                            · rcases hc (col 8) with h8 | h8 | h8
                              · exact e26 (h8.trans h19.symm)
                              · exact e21 (h6.trans h8.symm)
                              · rcases hc (col 9) with h9 | h9 | h9
                                · rcases hc (col 26) with h26 | h26 | h26
                                  · exact e28 (h9.trans h26.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · exact e0 (h0.trans h4.symm)
                                    · exact e17 (h4.trans h26.symm)
                                    · rcases hc (col 7) with h7 | h7 | h7
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · exact e23 (h7.trans h22.symm)
                                        · exact e54 (h22.trans h28.symm)
                                        · rcases hc (col 16) with h16 | h16 | h16
                                          · exact e41 (h16.trans h17.symm)
                                          · rcases hc (col 10) with h10 | h10 | h10
                                            · rcases hc (col 18) with h18 | h18 | h18
                                              · exact e30 (h10.trans h18.symm)
                                              · exact e48 (h18.trans h26.symm)
                                              · exact e47 (h18.trans h22.symm)
                                            · exact e29 (h10.trans h16.symm)
                                            · exact e16 (h4.trans h10.symm)
                                          · exact e43 (h16.trans h22.symm)
                                      · exact e24 (h7.trans h26.symm)
                                      · exact e5 (h1.trans h7.symm)
                                  · rcases hc (col 4) with h4 | h4 | h4
                                    · exact e0 (h0.trans h4.symm)
                                    · rcases hc (col 10) with h10 | h10 | h10
                                      · rcases hc (col 18) with h18 | h18 | h18
                                        · exact e30 (h10.trans h18.symm)
                                        · rcases hc (col 23) with h23 | h23 | h23
                                          · exact e3 (h0.trans h23.symm)
                                          · rcases hc (col 29) with h29 | h29 | h29
                                            · rcases hc (col 24) with h24 | h24 | h24
                                              · exact e58 (h24.trans h29.symm)
                                              · exact e15 (h3.trans h24.symm)
                                              · exact e57 (h24.trans h26.symm)
                                            · exact e56 (h23.trans h29.symm)
                                            · exact e37 (h13.trans h29.symm)
                                          · exact e55 (h23.trans h26.symm)
                                        · exact e48 (h18.trans h26.symm)
                                      · exact e16 (h4.trans h10.symm)
                                      · exact e18 (h5.trans h10.symm)
                                    · exact e17 (h4.trans h26.symm)
                                · exact e12 (h3.trans h9.symm)
                                · exact e25 (h8.trans h9.symm)
                            · exact e4 (h1.trans h6.symm)
                        · rcases hc (col 6) with h6 | h6 | h6
                          · rcases hc (col 8) with h8 | h8 | h8
                            · exact e21 (h6.trans h8.symm)
                            · rcases hc (col 20) with h20 | h20 | h20
                              · rcases hc (col 26) with h26 | h26 | h26
                                · exact e51 (h20.trans h26.symm)
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · exact e23 (h7.trans h22.symm)
                                    · exact e54 (h22.trans h28.symm)
                                    · rcases hc (col 16) with h16 | h16 | h16
                                      · exact e41 (h16.trans h17.symm)
                                      · rcases hc (col 10) with h10 | h10 | h10
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e30 (h10.trans h18.symm)
                                          · exact e48 (h18.trans h26.symm)
                                          · exact e47 (h18.trans h22.symm)
                                        · exact e29 (h10.trans h16.symm)
                                        · exact e18 (h5.trans h10.symm)
                                      · exact e43 (h16.trans h22.symm)
                                  · exact e24 (h7.trans h26.symm)
                                  · exact e5 (h1.trans h7.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · rcases hc (col 10) with h10 | h10 | h10
                                    · exact e16 (h4.trans h10.symm)
                                    · rcases hc (col 16) with h16 | h16 | h16
                                      · exact e41 (h16.trans h17.symm)
                                      · exact e29 (h10.trans h16.symm)
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e47 (h18.trans h22.symm)
                                          · exact e30 (h10.trans h18.symm)
                                          · exact e48 (h18.trans h26.symm)
                                        · exact e54 (h22.trans h28.symm)
                                        · exact e43 (h16.trans h22.symm)
                                    · exact e18 (h5.trans h10.symm)
                                  · exact e0 (h0.trans h4.symm)
                                  · exact e17 (h4.trans h26.symm)
                              · exact e27 (h8.trans h20.symm)
                              · exact e6 (h1.trans h20.symm)
                            · rcases hc (col 9) with h9 | h9 | h9
                              · rcases hc (col 26) with h26 | h26 | h26
                                · exact e28 (h9.trans h26.symm)
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · exact e23 (h7.trans h22.symm)
                                    · exact e54 (h22.trans h28.symm)
                                    · rcases hc (col 16) with h16 | h16 | h16
                                      · exact e41 (h16.trans h17.symm)
                                      · rcases hc (col 10) with h10 | h10 | h10
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e30 (h10.trans h18.symm)
                                          · exact e48 (h18.trans h26.symm)
                                          · exact e47 (h18.trans h22.symm)
                                        · exact e29 (h10.trans h16.symm)
                                        · exact e18 (h5.trans h10.symm)
                                      · exact e43 (h16.trans h22.symm)
                                  · exact e24 (h7.trans h26.symm)
                                  · exact e5 (h1.trans h7.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · rcases hc (col 10) with h10 | h10 | h10
                                    · exact e16 (h4.trans h10.symm)
                                    · rcases hc (col 16) with h16 | h16 | h16
                                      · exact e41 (h16.trans h17.symm)
                                      · exact e29 (h10.trans h16.symm)
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e47 (h18.trans h22.symm)
                                          · exact e30 (h10.trans h18.symm)
                                          · exact e48 (h18.trans h26.symm)
                                        · exact e54 (h22.trans h28.symm)
                                        · exact e43 (h16.trans h22.symm)
                                    · exact e18 (h5.trans h10.symm)
                                  · exact e0 (h0.trans h4.symm)
                                  · exact e17 (h4.trans h26.symm)
                              · exact e12 (h3.trans h9.symm)
                              · exact e25 (h8.trans h9.symm)
                          · rcases hc (col 8) with h8 | h8 | h8
                            · exact e26 (h8.trans h19.symm)
                            · exact e21 (h6.trans h8.symm)
                            · rcases hc (col 9) with h9 | h9 | h9
                              · rcases hc (col 26) with h26 | h26 | h26
                                · exact e28 (h9.trans h26.symm)
                                · rcases hc (col 7) with h7 | h7 | h7
                                  · rcases hc (col 22) with h22 | h22 | h22
                                    · exact e23 (h7.trans h22.symm)
                                    · exact e54 (h22.trans h28.symm)
                                    · rcases hc (col 16) with h16 | h16 | h16
                                      · exact e41 (h16.trans h17.symm)
                                      · rcases hc (col 10) with h10 | h10 | h10
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e30 (h10.trans h18.symm)
                                          · exact e48 (h18.trans h26.symm)
                                          · exact e47 (h18.trans h22.symm)
                                        · exact e29 (h10.trans h16.symm)
                                        · exact e18 (h5.trans h10.symm)
                                      · exact e43 (h16.trans h22.symm)
                                  · exact e24 (h7.trans h26.symm)
                                  · exact e5 (h1.trans h7.symm)
                                · rcases hc (col 4) with h4 | h4 | h4
                                  · rcases hc (col 10) with h10 | h10 | h10
                                    · exact e16 (h4.trans h10.symm)
                                    · rcases hc (col 16) with h16 | h16 | h16
                                      · exact e41 (h16.trans h17.symm)
                                      · exact e29 (h10.trans h16.symm)
                                      · rcases hc (col 22) with h22 | h22 | h22
                                        · rcases hc (col 18) with h18 | h18 | h18
                                          · exact e47 (h18.trans h22.symm)
                                          · exact e30 (h10.trans h18.symm)
                                          · exact e48 (h18.trans h26.symm)
                                        · exact e54 (h22.trans h28.symm)
                                        · exact e43 (h16.trans h22.symm)
                                    · exact e18 (h5.trans h10.symm)
                                  · exact e0 (h0.trans h4.symm)
                                  · exact e17 (h4.trans h26.symm)
                              · exact e12 (h3.trans h9.symm)
                              · exact e25 (h8.trans h9.symm)
                          · exact e4 (h1.trans h6.symm)
                        · exact e1 (h0.trans h5.symm)
                      · exact e14 (h3.trans h19.symm)
                      · exact e49 (h19.trans h27.symm)
                  · exact e53 (h21.trans h30.symm)
                  · exact e20 (h5.trans h21.symm)
              · exact e13 (h3.trans h13.symm)
          · exact e9 (h2.trans h11.symm)
        · exact e11 (h2.trans h28.symm)
    · exact e36 (h13.trans h25.symm)

end PEqualNP.Outside.L_lib_27368_aux

open PEqualNP.Outside.L_lib_27368_aux in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_27368 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 5), (0, 15), (0, 23), (1, 6), (1, 7), (1, 20), (1, 28), (2, 6), (2, 11), (2, 25), (2, 28), (3, 9), (3, 13), (3, 19), (3, 24), (4, 10), (4, 26), (5, 10), (5, 11), (5, 21), (6, 8), (6, 27), (7, 22), (7, 26), (8, 9), (8, 19), (8, 20), (9, 26), (10, 16), (10, 18), (11, 12), (11, 14), (11, 15), (11, 27), (12, 14), (13, 25), (13, 29), (13, 30), (15, 25), (15, 29), (16, 17), (16, 21), (16, 22), (17, 25), (17, 28), (17, 30), (18, 22), (18, 26), (19, 27), (19, 30), (20, 26), (21, 27), (21, 30), (22, 28), (23, 26), (23, 29), (24, 26), (24, 29)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  have key : ∀ a b c : Fin 3, (∀ x : Fin 3, x = a ∨ x = b ∨ x = c) → col 17 = a → col 30 = b → False :=
    fun a b c hc hu hw => core col a b c hc (h (0, 4) (by simp)) (h (0, 5) (by simp)) (h (0, 15) (by simp)) (h (0, 23) (by simp)) (h (1, 6) (by simp)) (h (1, 7) (by simp)) (h (1, 20) (by simp)) (h (1, 28) (by simp)) (h (2, 6) (by simp)) (h (2, 11) (by simp)) (h (2, 25) (by simp)) (h (2, 28) (by simp)) (h (3, 9) (by simp)) (h (3, 13) (by simp)) (h (3, 19) (by simp)) (h (3, 24) (by simp)) (h (4, 10) (by simp)) (h (4, 26) (by simp)) (h (5, 10) (by simp)) (h (5, 11) (by simp)) (h (5, 21) (by simp)) (h (6, 8) (by simp)) (h (6, 27) (by simp)) (h (7, 22) (by simp)) (h (7, 26) (by simp)) (h (8, 9) (by simp)) (h (8, 19) (by simp)) (h (8, 20) (by simp)) (h (9, 26) (by simp)) (h (10, 16) (by simp)) (h (10, 18) (by simp)) (h (11, 12) (by simp)) (h (11, 14) (by simp)) (h (11, 15) (by simp)) (h (11, 27) (by simp)) (h (12, 14) (by simp)) (h (13, 25) (by simp)) (h (13, 29) (by simp)) (h (13, 30) (by simp)) (h (15, 25) (by simp)) (h (15, 29) (by simp)) (h (16, 17) (by simp)) (h (16, 21) (by simp)) (h (16, 22) (by simp)) (h (17, 25) (by simp)) (h (17, 28) (by simp)) (h (17, 30) (by simp)) (h (18, 22) (by simp)) (h (18, 26) (by simp)) (h (19, 27) (by simp)) (h (19, 30) (by simp)) (h (20, 26) (by simp)) (h (21, 27) (by simp)) (h (21, 30) (by simp)) (h (22, 28) (by simp)) (h (23, 26) (by simp)) (h (23, 29) (by simp)) (h (24, 26) (by simp)) (h (24, 29) (by simp)) hu hw
  have hne : col 17 ≠ col 30 := h (17, 30) (by simp)
  revert key hne
  generalize col 17 = p
  generalize col 30 = q
  revert p q
  decide
