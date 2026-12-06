import Mathlib.Data.Fin.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27381_aux

theorem f3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

set_option maxHeartbeats 4000000 in
theorem core (x0 : Fin 3) (x1 : Fin 3) (x2 : Fin 3) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 3) (x8 : Fin 3) (x9 : Fin 3) (x10 : Fin 3) (x11 : Fin 3) (x12 : Fin 3) (x13 : Fin 3) (x14 : Fin 3) (x15 : Fin 3) (x16 : Fin 3) (x17 : Fin 3) (x18 : Fin 3) (x19 : Fin 3) (x20 : Fin 3) (x21 : Fin 3) (x22 : Fin 3) (x23 : Fin 3) (x24 : Fin 3) (x25 : Fin 3) (x26 : Fin 3) (x27 : Fin 3) (x28 : Fin 3) (x29 : Fin 3) (x30 : Fin 3) (x31 : Fin 3)
    (h0 : x0 ≠ x8) (h1 : x0 ≠ x18) (h2 : x0 ≠ x26) (h3 : x0 ≠ x30) (h4 : x1 ≠ x6) (h5 : x1 ≠ x12) (h6 : x1 ≠ x17) (h7 : x1 ≠ x20) (h8 : x2 ≠ x9) (h9 : x2 ≠ x14) (h10 : x2 ≠ x29) (h11 : x2 ≠ x31) (h12 : x3 ≠ x4) (h13 : x3 ≠ x9) (h14 : x3 ≠ x10) (h15 : x3 ≠ x15) (h16 : x4 ≠ x5) (h17 : x4 ≠ x13) (h18 : x4 ≠ x19) (h19 : x5 ≠ x6) (h20 : x5 ≠ x12) (h21 : x5 ≠ x22) (h22 : x6 ≠ x19) (h23 : x6 ≠ x25) (h24 : x7 ≠ x12) (h25 : x7 ≠ x17) (h26 : x7 ≠ x25) (h27 : x7 ≠ x27) (h28 : x8 ≠ x12) (h29 : x8 ≠ x22) (h30 : x8 ≠ x27) (h31 : x9 ≠ x19) (h32 : x9 ≠ x21) (h33 : x10 ≠ x21) (h34 : x10 ≠ x23) (h35 : x11 ≠ x13) (h36 : x11 ≠ x23) (h37 : x11 ≠ x30) (h38 : x12 ≠ x28) (h39 : x13 ≠ x15) (h40 : x13 ≠ x22) (h41 : x14 ≠ x18) (h42 : x14 ≠ x21) (h43 : x14 ≠ x26) (h44 : x15 ≠ x23) (h45 : x15 ≠ x28) (h46 : x16 ≠ x23) (h47 : x16 ≠ x26) (h48 : x16 ≠ x30) (h49 : x17 ≠ x28) (h50 : x17 ≠ x29) (h51 : x17 ≠ x31) (h52 : x18 ≠ x27) (h53 : x18 ≠ x31) (h54 : x19 ≠ x29) (h55 : x20 ≠ x25) (h56 : x20 ≠ x27) (h57 : x20 ≠ x31) (h58 : x21 ≠ x24) (h59 : x22 ≠ x30) (h60 : x23 ≠ x24) (h61 : x24 ≠ x26) (h62 : x25 ≠ x29) (e0 : x0 = 0) (e8 : x8 = 1) : False := by
  subst e0 e8
  rcases f3 x12 with rfl | rfl | rfl
  · rcases f3 x18 with rfl | rfl | rfl
    · exact h1 rfl
    · rcases f3 x7 with rfl | rfl | rfl
      · exact h24 rfl
      · rcases f3 x17 with rfl | rfl | rfl
        · rcases f3 x31 with rfl | rfl | rfl
          · exact h51 rfl
          · exact h53 rfl
          · rcases f3 x25 with rfl | rfl | rfl
            · rcases f3 x20 with rfl | rfl | rfl
              · exact h55 rfl
              · rcases f3 x1 with rfl | rfl | rfl
                · exact h5 rfl
                · exact h7 rfl
                · rcases f3 x6 with rfl | rfl | rfl
                  · exact h23 rfl
                  · rcases f3 x5 with rfl | rfl | rfl
                    · exact h20 rfl
                    · exact h19 rfl
                    · rcases f3 x22 with rfl | rfl | rfl
                      · rcases f3 x19 with rfl | rfl | rfl
                        · rcases f3 x4 with rfl | rfl | rfl
                          · exact h18 rfl
                          · rcases f3 x13 with rfl | rfl | rfl
                            · exact h40 rfl
                            · exact h17 rfl
                            · rcases f3 x15 with rfl | rfl | rfl
                              · rcases f3 x3 with rfl | rfl | rfl
                                · exact h15 rfl
                                · exact h12 rfl
                                · rcases f3 x9 with rfl | rfl | rfl
                                  · exact h31 rfl
                                  · rcases f3 x2 with rfl | rfl | rfl
                                    · rcases f3 x14 with rfl | rfl | rfl
                                      · exact h9 rfl
                                      · exact h41 rfl
                                      · rcases f3 x26 with rfl | rfl | rfl
                                        · exact h2 rfl
                                        · rcases f3 x21 with rfl | rfl | rfl
                                          · rcases f3 x10 with rfl | rfl | rfl
                                            · exact h33 rfl
                                            · rcases f3 x23 with rfl | rfl | rfl
                                              · exact h44 rfl
                                              · exact h34 rfl
                                              · rcases f3 x24 with rfl | rfl | rfl
                                                · exact h58 rfl
                                                · exact h61 rfl
                                                · exact h60 rfl
                                            · exact h14 rfl
                                          · exact h32 rfl
                                          · exact h42 rfl
                                        · exact h43 rfl
                                    · exact h8 rfl
                                    · exact h11 rfl
                                  · exact h13 rfl
                              · rcases f3 x28 with rfl | rfl | rfl
                                · exact h38 rfl
                                · exact h45 rfl
                                · rcases f3 x23 with rfl | rfl | rfl
                                  · rcases f3 x11 with rfl | rfl | rfl
                                    · exact h36 rfl
                                    · rcases f3 x30 with rfl | rfl | rfl
                                      · exact h3 rfl
                                      · exact h37 rfl
                                      · rcases f3 x16 with rfl | rfl | rfl
                                        · exact h46 rfl
                                        · rcases f3 x26 with rfl | rfl | rfl
                                          · exact h2 rfl
                                          · exact h47 rfl
                                          · rcases f3 x14 with rfl | rfl | rfl
                                            · rcases f3 x2 with rfl | rfl | rfl
                                              · exact h9 rfl
                                              · rcases f3 x9 with rfl | rfl | rfl
                                                · exact h31 rfl
                                                · exact h8 rfl
                                                · rcases f3 x21 with rfl | rfl | rfl
                                                  · exact h42 rfl
                                                  · rcases f3 x24 with rfl | rfl | rfl
                                                    · exact h60 rfl
                                                    · exact h58 rfl
                                                    · exact h61 rfl
                                                  · exact h32 rfl
                                              · exact h11 rfl
                                            · exact h41 rfl
                                            · exact h43 rfl
                                        · exact h48 rfl
                                    · exact h35 rfl
                                  · exact h44 rfl
                                  · rcases f3 x14 with rfl | rfl | rfl
                                    · rcases f3 x2 with rfl | rfl | rfl
                                      · exact h9 rfl
                                      · rcases f3 x9 with rfl | rfl | rfl
                                        · exact h31 rfl
                                        · exact h8 rfl
                                        · rcases f3 x21 with rfl | rfl | rfl
                                          · exact h42 rfl
                                          · rcases f3 x10 with rfl | rfl | rfl
                                            · rcases f3 x3 with rfl | rfl | rfl
                                              · exact h14 rfl
                                              · exact h12 rfl
                                              · exact h13 rfl
                                            · exact h33 rfl
                                            · exact h34 rfl
                                          · exact h32 rfl
                                      · exact h11 rfl
                                    · exact h41 rfl
                                    · rcases f3 x26 with rfl | rfl | rfl
                                      · exact h2 rfl
                                      · rcases f3 x16 with rfl | rfl | rfl
                                        · rcases f3 x24 with rfl | rfl | rfl
                                          · rcases f3 x21 with rfl | rfl | rfl
                                            · exact h58 rfl
                                            · rcases f3 x9 with rfl | rfl | rfl
                                              · exact h31 rfl
                                              · exact h32 rfl
                                              · rcases f3 x10 with rfl | rfl | rfl
                                                · rcases f3 x3 with rfl | rfl | rfl
                                                  · exact h14 rfl
                                                  · exact h12 rfl
                                                  · exact h13 rfl
                                                · exact h33 rfl
                                                · exact h34 rfl
                                            · exact h42 rfl
                                          · exact h61 rfl
                                          · exact h60 rfl
                                        · exact h47 rfl
                                        · exact h46 rfl
                                      · exact h43 rfl
                              · exact h39 rfl
                          · exact h16 rfl
                        · exact h22 rfl
                        · rcases f3 x29 with rfl | rfl | rfl
                          · exact h50 rfl
                          · rcases f3 x2 with rfl | rfl | rfl
                            · rcases f3 x14 with rfl | rfl | rfl
                              · exact h9 rfl
                              · exact h41 rfl
                              · rcases f3 x26 with rfl | rfl | rfl
                                · exact h2 rfl
                                · rcases f3 x9 with rfl | rfl | rfl
                                  · exact h8 rfl
                                  · rcases f3 x21 with rfl | rfl | rfl
                                    · rcases f3 x24 with rfl | rfl | rfl
                                      · exact h58 rfl
                                      · exact h61 rfl
                                      · rcases f3 x23 with rfl | rfl | rfl
                                        · rcases f3 x16 with rfl | rfl | rfl
                                          · exact h46 rfl
                                          · exact h47 rfl
                                          · rcases f3 x30 with rfl | rfl | rfl
                                            · exact h3 rfl
                                            · rcases f3 x11 with rfl | rfl | rfl
                                              · exact h36 rfl
                                              · exact h37 rfl
                                              · rcases f3 x13 with rfl | rfl | rfl
                                                · exact h40 rfl
                                                · rcases f3 x15 with rfl | rfl | rfl
                                                  · exact h44 rfl
                                                  · exact h39 rfl
                                                  · rcases f3 x3 with rfl | rfl | rfl
                                                    · rcases f3 x4 with rfl | rfl | rfl
                                                      · exact h12 rfl
                                                      · exact h17 rfl
                                                      · exact h16 rfl
                                                    · exact h13 rfl
                                                    · exact h15 rfl
                                                · exact h35 rfl
                                            · exact h48 rfl
                                        · rcases f3 x10 with rfl | rfl | rfl
                                          · exact h33 rfl
                                          · exact h34 rfl
                                          · rcases f3 x3 with rfl | rfl | rfl
                                            · rcases f3 x15 with rfl | rfl | rfl
                                              · exact h15 rfl
                                              · exact h44 rfl
                                              · rcases f3 x13 with rfl | rfl | rfl
                                                · exact h40 rfl
                                                · rcases f3 x4 with rfl | rfl | rfl
                                                  · exact h12 rfl
                                                  · exact h17 rfl
                                                  · exact h16 rfl
                                                · exact h39 rfl
                                            · exact h13 rfl
                                            · exact h14 rfl
                                        · exact h60 rfl
                                    · exact h32 rfl
                                    · exact h42 rfl
                                  · exact h31 rfl
                                · exact h43 rfl
                            · exact h10 rfl
                            · exact h11 rfl
                          · exact h54 rfl
                      · exact h29 rfl
                      · exact h21 rfl
                  · exact h4 rfl
              · exact h57 rfl
            · exact h26 rfl
            · rcases f3 x29 with rfl | rfl | rfl
              · exact h50 rfl
              · rcases f3 x2 with rfl | rfl | rfl
                · rcases f3 x14 with rfl | rfl | rfl
                  · exact h9 rfl
                  · exact h41 rfl
                  · rcases f3 x26 with rfl | rfl | rfl
                    · exact h2 rfl
                    · rcases f3 x19 with rfl | rfl | rfl
                      · rcases f3 x6 with rfl | rfl | rfl
                        · exact h22 rfl
                        · rcases f3 x5 with rfl | rfl | rfl
                          · exact h20 rfl
                          · exact h19 rfl
                          · rcases f3 x22 with rfl | rfl | rfl
                            · rcases f3 x4 with rfl | rfl | rfl
                              · exact h18 rfl
                              · rcases f3 x13 with rfl | rfl | rfl
                                · exact h40 rfl
                                · exact h17 rfl
                                · rcases f3 x1 with rfl | rfl | rfl
                                  · exact h5 rfl
                                  · exact h4 rfl
                                  · rcases f3 x15 with rfl | rfl | rfl
                                    · rcases f3 x3 with rfl | rfl | rfl
                                      · exact h15 rfl
                                      · exact h12 rfl
                                      · rcases f3 x9 with rfl | rfl | rfl
                                        · exact h8 rfl
                                        · rcases f3 x21 with rfl | rfl | rfl
                                          · rcases f3 x10 with rfl | rfl | rfl
                                            · exact h33 rfl
                                            · rcases f3 x23 with rfl | rfl | rfl
                                              · exact h44 rfl
                                              · exact h34 rfl
                                              · rcases f3 x24 with rfl | rfl | rfl
                                                · exact h58 rfl
                                                · exact h61 rfl
                                                · exact h60 rfl
                                            · exact h14 rfl
                                          · exact h32 rfl
                                          · exact h42 rfl
                                        · exact h13 rfl
                                    · rcases f3 x28 with rfl | rfl | rfl
                                      · exact h38 rfl
                                      · exact h45 rfl
                                      · rcases f3 x23 with rfl | rfl | rfl
                                        · rcases f3 x16 with rfl | rfl | rfl
                                          · exact h46 rfl
                                          · exact h47 rfl
                                          · rcases f3 x11 with rfl | rfl | rfl
                                            · exact h36 rfl
                                            · rcases f3 x30 with rfl | rfl | rfl
                                              · exact h3 rfl
                                              · exact h37 rfl
                                              · exact h48 rfl
                                            · exact h35 rfl
                                        · exact h44 rfl
                                        · rcases f3 x16 with rfl | rfl | rfl
                                          · rcases f3 x24 with rfl | rfl | rfl
                                            · rcases f3 x21 with rfl | rfl | rfl
                                              · exact h58 rfl
                                              · rcases f3 x10 with rfl | rfl | rfl
                                                · rcases f3 x3 with rfl | rfl | rfl
                                                  · exact h14 rfl
                                                  · exact h12 rfl
                                                  · rcases f3 x9 with rfl | rfl | rfl
                                                    · exact h8 rfl
                                                    · exact h32 rfl
                                                    · exact h13 rfl
                                                · exact h33 rfl
                                                · exact h34 rfl
                                              · exact h42 rfl
                                            · exact h61 rfl
                                            · exact h60 rfl
                                          · exact h47 rfl
                                          · exact h46 rfl
                                    · exact h39 rfl
                              · exact h16 rfl
                            · exact h29 rfl
                            · exact h21 rfl
                        · exact h23 rfl
                      · exact h54 rfl
                      · rcases f3 x9 with rfl | rfl | rfl
                        · exact h8 rfl
                        · rcases f3 x21 with rfl | rfl | rfl
                          · rcases f3 x24 with rfl | rfl | rfl
                            · exact h58 rfl
                            · exact h61 rfl
                            · rcases f3 x23 with rfl | rfl | rfl
                              · rcases f3 x16 with rfl | rfl | rfl
                                · exact h46 rfl
                                · exact h47 rfl
                                · rcases f3 x30 with rfl | rfl | rfl
                                  · exact h3 rfl
                                  · rcases f3 x11 with rfl | rfl | rfl
                                    · exact h36 rfl
                                    · exact h37 rfl
                                    · rcases f3 x15 with rfl | rfl | rfl
                                      · exact h44 rfl
                                      · rcases f3 x13 with rfl | rfl | rfl
                                        · rcases f3 x4 with rfl | rfl | rfl
                                          · exact h17 rfl
                                          · rcases f3 x5 with rfl | rfl | rfl
                                            · exact h20 rfl
                                            · exact h16 rfl
                                            · rcases f3 x22 with rfl | rfl | rfl
                                              · exact h40 rfl
                                              · exact h29 rfl
                                              · exact h21 rfl
                                          · exact h18 rfl
                                        · exact h39 rfl
                                        · exact h35 rfl
                                      · rcases f3 x3 with rfl | rfl | rfl
                                        · rcases f3 x4 with rfl | rfl | rfl
                                          · exact h12 rfl
                                          · rcases f3 x5 with rfl | rfl | rfl
                                            · exact h20 rfl
                                            · exact h16 rfl
                                            · rcases f3 x13 with rfl | rfl | rfl
                                              · rcases f3 x22 with rfl | rfl | rfl
                                                · exact h40 rfl
                                                · exact h29 rfl
                                                · exact h21 rfl
                                              · exact h17 rfl
                                              · exact h35 rfl
                                          · exact h18 rfl
                                        · exact h13 rfl
                                        · exact h15 rfl
                                  · exact h48 rfl
                              · rcases f3 x10 with rfl | rfl | rfl
                                · exact h33 rfl
                                · exact h34 rfl
                                · rcases f3 x3 with rfl | rfl | rfl
                                  · rcases f3 x15 with rfl | rfl | rfl
                                    · exact h15 rfl
                                    · exact h44 rfl
                                    · rcases f3 x4 with rfl | rfl | rfl
                                      · exact h12 rfl
                                      · rcases f3 x13 with rfl | rfl | rfl
                                        · rcases f3 x22 with rfl | rfl | rfl
                                          · exact h40 rfl
                                          · exact h29 rfl
                                          · rcases f3 x5 with rfl | rfl | rfl
                                            · exact h20 rfl
                                            · exact h16 rfl
                                            · exact h21 rfl
                                        · exact h17 rfl
                                        · exact h39 rfl
                                      · exact h18 rfl
                                  · exact h13 rfl
                                  · exact h14 rfl
                              · exact h60 rfl
                          · exact h32 rfl
                          · exact h42 rfl
                        · exact h31 rfl
                    · exact h43 rfl
                · exact h10 rfl
                · exact h11 rfl
              · exact h62 rfl
        · exact h25 rfl
        · rcases f3 x31 with rfl | rfl | rfl
          · rcases f3 x1 with rfl | rfl | rfl
            · exact h5 rfl
            · rcases f3 x20 with rfl | rfl | rfl
              · exact h57 rfl
              · exact h7 rfl
              · rcases f3 x25 with rfl | rfl | rfl
                · rcases f3 x29 with rfl | rfl | rfl
                  · exact h62 rfl
                  · rcases f3 x6 with rfl | rfl | rfl
                    · exact h23 rfl
                    · exact h4 rfl
                    · rcases f3 x19 with rfl | rfl | rfl
                      · rcases f3 x2 with rfl | rfl | rfl
                        · exact h11 rfl
                        · exact h10 rfl
                        · rcases f3 x14 with rfl | rfl | rfl
                          · rcases f3 x9 with rfl | rfl | rfl
                            · exact h31 rfl
                            · rcases f3 x21 with rfl | rfl | rfl
                              · exact h42 rfl
                              · exact h32 rfl
                              · rcases f3 x5 with rfl | rfl | rfl
                                · exact h20 rfl
                                · rcases f3 x4 with rfl | rfl | rfl
                                  · exact h18 rfl
                                  · exact h16 rfl
                                  · rcases f3 x3 with rfl | rfl | rfl
                                    · rcases f3 x10 with rfl | rfl | rfl
                                      · exact h14 rfl
                                      · rcases f3 x28 with rfl | rfl | rfl
                                        · exact h38 rfl
                                        · rcases f3 x15 with rfl | rfl | rfl
                                          · exact h15 rfl
                                          · exact h45 rfl
                                          · rcases f3 x23 with rfl | rfl | rfl
                                            · rcases f3 x24 with rfl | rfl | rfl
                                              · exact h60 rfl
                                              · rcases f3 x26 with rfl | rfl | rfl
                                                · exact h2 rfl
                                                · exact h61 rfl
                                                · rcases f3 x16 with rfl | rfl | rfl
                                                  · exact h46 rfl
                                                  · rcases f3 x30 with rfl | rfl | rfl
                                                    · exact h3 rfl
                                                    · exact h48 rfl
                                                    · rcases f3 x22 with rfl | rfl | rfl
                                                      · rcases f3 x13 with rfl | rfl | rfl
                                                        · exact h40 rfl
                                                        · rcases f3 x11 with rfl | rfl | rfl
                                                          · exact h36 rfl
                                                          · exact h35 rfl
                                                          · exact h37 rfl
                                                        · exact h17 rfl
                                                      · exact h21 rfl
                                                      · exact h59 rfl
                                                  · exact h47 rfl
                                              · exact h58 rfl
                                            · exact h34 rfl
                                            · exact h44 rfl
                                        · exact h49 rfl
                                      · exact h33 rfl
                                    · exact h13 rfl
                                    · exact h12 rfl
                                · exact h19 rfl
                            · exact h8 rfl
                          · exact h41 rfl
                          · exact h9 rfl
                      · exact h54 rfl
                      · exact h22 rfl
                  · exact h50 rfl
                · exact h26 rfl
                · exact h55 rfl
            · exact h6 rfl
          · exact h53 rfl
          · exact h51 rfl
      · rcases f3 x27 with rfl | rfl | rfl
        · rcases f3 x17 with rfl | rfl | rfl
          · rcases f3 x31 with rfl | rfl | rfl
            · exact h51 rfl
            · exact h53 rfl
            · rcases f3 x20 with rfl | rfl | rfl
              · exact h56 rfl
              · rcases f3 x25 with rfl | rfl | rfl
                · rcases f3 x1 with rfl | rfl | rfl
                  · exact h5 rfl
                  · exact h7 rfl
                  · rcases f3 x6 with rfl | rfl | rfl
                    · exact h23 rfl
                    · rcases f3 x5 with rfl | rfl | rfl
                      · exact h20 rfl
                      · exact h19 rfl
                      · rcases f3 x22 with rfl | rfl | rfl
                        · rcases f3 x19 with rfl | rfl | rfl
                          · rcases f3 x4 with rfl | rfl | rfl
                            · exact h18 rfl
                            · rcases f3 x13 with rfl | rfl | rfl
                              · exact h40 rfl
                              · exact h17 rfl
                              · rcases f3 x15 with rfl | rfl | rfl
                                · rcases f3 x3 with rfl | rfl | rfl
                                  · exact h15 rfl
                                  · exact h12 rfl
                                  · rcases f3 x9 with rfl | rfl | rfl
                                    · exact h31 rfl
                                    · rcases f3 x2 with rfl | rfl | rfl
                                      · rcases f3 x14 with rfl | rfl | rfl
                                        · exact h9 rfl
                                        · exact h41 rfl
                                        · rcases f3 x26 with rfl | rfl | rfl
                                          · exact h2 rfl
                                          · rcases f3 x21 with rfl | rfl | rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · exact h33 rfl
                                              · rcases f3 x23 with rfl | rfl | rfl
                                                · exact h44 rfl
                                                · exact h34 rfl
                                                · rcases f3 x24 with rfl | rfl | rfl
                                                  · exact h58 rfl
                                                  · exact h61 rfl
                                                  · exact h60 rfl
                                              · exact h14 rfl
                                            · exact h32 rfl
                                            · exact h42 rfl
                                          · exact h43 rfl
                                      · exact h8 rfl
                                      · exact h11 rfl
                                    · exact h13 rfl
                                · rcases f3 x28 with rfl | rfl | rfl
                                  · exact h38 rfl
                                  · exact h45 rfl
                                  · rcases f3 x23 with rfl | rfl | rfl
                                    · rcases f3 x11 with rfl | rfl | rfl
                                      · exact h36 rfl
                                      · rcases f3 x30 with rfl | rfl | rfl
                                        · exact h3 rfl
                                        · exact h37 rfl
                                        · rcases f3 x16 with rfl | rfl | rfl
                                          · exact h46 rfl
                                          · rcases f3 x26 with rfl | rfl | rfl
                                            · exact h2 rfl
                                            · exact h47 rfl
                                            · rcases f3 x14 with rfl | rfl | rfl
                                              · rcases f3 x2 with rfl | rfl | rfl
                                                · exact h9 rfl
                                                · rcases f3 x9 with rfl | rfl | rfl
                                                  · exact h31 rfl
                                                  · exact h8 rfl
                                                  · rcases f3 x21 with rfl | rfl | rfl
                                                    · exact h42 rfl
                                                    · rcases f3 x24 with rfl | rfl | rfl
                                                      · exact h60 rfl
                                                      · exact h58 rfl
                                                      · exact h61 rfl
                                                    · exact h32 rfl
                                                · exact h11 rfl
                                              · exact h41 rfl
                                              · exact h43 rfl
                                          · exact h48 rfl
                                      · exact h35 rfl
                                    · exact h44 rfl
                                    · rcases f3 x14 with rfl | rfl | rfl
                                      · rcases f3 x2 with rfl | rfl | rfl
                                        · exact h9 rfl
                                        · rcases f3 x9 with rfl | rfl | rfl
                                          · exact h31 rfl
                                          · exact h8 rfl
                                          · rcases f3 x21 with rfl | rfl | rfl
                                            · exact h42 rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · rcases f3 x3 with rfl | rfl | rfl
                                                · exact h14 rfl
                                                · exact h12 rfl
                                                · exact h13 rfl
                                              · exact h33 rfl
                                              · exact h34 rfl
                                            · exact h32 rfl
                                        · exact h11 rfl
                                      · exact h41 rfl
                                      · rcases f3 x26 with rfl | rfl | rfl
                                        · exact h2 rfl
                                        · rcases f3 x16 with rfl | rfl | rfl
                                          · rcases f3 x24 with rfl | rfl | rfl
                                            · rcases f3 x21 with rfl | rfl | rfl
                                              · exact h58 rfl
                                              · rcases f3 x9 with rfl | rfl | rfl
                                                · exact h31 rfl
                                                · exact h32 rfl
                                                · rcases f3 x10 with rfl | rfl | rfl
                                                  · rcases f3 x3 with rfl | rfl | rfl
                                                    · exact h14 rfl
                                                    · exact h12 rfl
                                                    · exact h13 rfl
                                                  · exact h33 rfl
                                                  · exact h34 rfl
                                              · exact h42 rfl
                                            · exact h61 rfl
                                            · exact h60 rfl
                                          · exact h47 rfl
                                          · exact h46 rfl
                                        · exact h43 rfl
                                · exact h39 rfl
                            · exact h16 rfl
                          · exact h22 rfl
                          · rcases f3 x29 with rfl | rfl | rfl
                            · exact h50 rfl
                            · rcases f3 x2 with rfl | rfl | rfl
                              · rcases f3 x14 with rfl | rfl | rfl
                                · exact h9 rfl
                                · exact h41 rfl
                                · rcases f3 x26 with rfl | rfl | rfl
                                  · exact h2 rfl
                                  · rcases f3 x9 with rfl | rfl | rfl
                                    · exact h8 rfl
                                    · rcases f3 x21 with rfl | rfl | rfl
                                      · rcases f3 x24 with rfl | rfl | rfl
                                        · exact h58 rfl
                                        · exact h61 rfl
                                        · rcases f3 x23 with rfl | rfl | rfl
                                          · rcases f3 x16 with rfl | rfl | rfl
                                            · exact h46 rfl
                                            · exact h47 rfl
                                            · rcases f3 x30 with rfl | rfl | rfl
                                              · exact h3 rfl
                                              · rcases f3 x11 with rfl | rfl | rfl
                                                · exact h36 rfl
                                                · exact h37 rfl
                                                · rcases f3 x13 with rfl | rfl | rfl
                                                  · exact h40 rfl
                                                  · rcases f3 x15 with rfl | rfl | rfl
                                                    · exact h44 rfl
                                                    · exact h39 rfl
                                                    · rcases f3 x3 with rfl | rfl | rfl
                                                      · rcases f3 x4 with rfl | rfl | rfl
                                                        · exact h12 rfl
                                                        · exact h17 rfl
                                                        · exact h16 rfl
                                                      · exact h13 rfl
                                                      · exact h15 rfl
                                                  · exact h35 rfl
                                              · exact h48 rfl
                                          · rcases f3 x10 with rfl | rfl | rfl
                                            · exact h33 rfl
                                            · exact h34 rfl
                                            · rcases f3 x3 with rfl | rfl | rfl
                                              · rcases f3 x15 with rfl | rfl | rfl
                                                · exact h15 rfl
                                                · exact h44 rfl
                                                · rcases f3 x13 with rfl | rfl | rfl
                                                  · exact h40 rfl
                                                  · rcases f3 x4 with rfl | rfl | rfl
                                                    · exact h12 rfl
                                                    · exact h17 rfl
                                                    · exact h16 rfl
                                                  · exact h39 rfl
                                              · exact h13 rfl
                                              · exact h14 rfl
                                          · exact h60 rfl
                                      · exact h32 rfl
                                      · exact h42 rfl
                                    · exact h31 rfl
                                  · exact h43 rfl
                              · exact h10 rfl
                              · exact h11 rfl
                            · exact h54 rfl
                        · exact h29 rfl
                        · exact h21 rfl
                    · exact h4 rfl
                · exact h55 rfl
                · exact h26 rfl
              · exact h57 rfl
          · rcases f3 x1 with rfl | rfl | rfl
            · exact h5 rfl
            · exact h6 rfl
            · rcases f3 x20 with rfl | rfl | rfl
              · exact h56 rfl
              · rcases f3 x25 with rfl | rfl | rfl
                · rcases f3 x29 with rfl | rfl | rfl
                  · exact h62 rfl
                  · exact h50 rfl
                  · rcases f3 x6 with rfl | rfl | rfl
                    · exact h23 rfl
                    · rcases f3 x19 with rfl | rfl | rfl
                      · rcases f3 x5 with rfl | rfl | rfl
                        · exact h20 rfl
                        · exact h19 rfl
                        · rcases f3 x22 with rfl | rfl | rfl
                          · rcases f3 x4 with rfl | rfl | rfl
                            · exact h18 rfl
                            · rcases f3 x13 with rfl | rfl | rfl
                              · exact h40 rfl
                              · exact h17 rfl
                              · rcases f3 x28 with rfl | rfl | rfl
                                · exact h38 rfl
                                · exact h49 rfl
                                · rcases f3 x14 with rfl | rfl | rfl
                                  · rcases f3 x2 with rfl | rfl | rfl
                                    · exact h9 rfl
                                    · rcases f3 x9 with rfl | rfl | rfl
                                      · exact h31 rfl
                                      · exact h8 rfl
                                      · rcases f3 x3 with rfl | rfl | rfl
                                        · rcases f3 x21 with rfl | rfl | rfl
                                          · exact h42 rfl
                                          · rcases f3 x15 with rfl | rfl | rfl
                                            · exact h15 rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · exact h14 rfl
                                              · exact h33 rfl
                                              · rcases f3 x23 with rfl | rfl | rfl
                                                · rcases f3 x11 with rfl | rfl | rfl
                                                  · exact h36 rfl
                                                  · rcases f3 x30 with rfl | rfl | rfl
                                                    · exact h3 rfl
                                                    · exact h37 rfl
                                                    · rcases f3 x16 with rfl | rfl | rfl
                                                      · exact h46 rfl
                                                      · rcases f3 x26 with rfl | rfl | rfl
                                                        · exact h2 rfl
                                                        · exact h47 rfl
                                                        · rcases f3 x24 with rfl | rfl | rfl
                                                          · exact h60 rfl
                                                          · exact h58 rfl
                                                          · exact h61 rfl
                                                      · exact h48 rfl
                                                  · exact h35 rfl
                                                · exact h44 rfl
                                                · exact h34 rfl
                                            · exact h39 rfl
                                          · exact h32 rfl
                                        · exact h12 rfl
                                        · exact h13 rfl
                                    · exact h10 rfl
                                  · exact h41 rfl
                                  · rcases f3 x26 with rfl | rfl | rfl
                                    · exact h2 rfl
                                    · rcases f3 x3 with rfl | rfl | rfl
                                      · rcases f3 x15 with rfl | rfl | rfl
                                        · exact h15 rfl
                                        · rcases f3 x23 with rfl | rfl | rfl
                                          · rcases f3 x16 with rfl | rfl | rfl
                                            · exact h46 rfl
                                            · exact h47 rfl
                                            · rcases f3 x11 with rfl | rfl | rfl
                                              · exact h36 rfl
                                              · rcases f3 x30 with rfl | rfl | rfl
                                                · exact h3 rfl
                                                · exact h37 rfl
                                                · exact h48 rfl
                                              · exact h35 rfl
                                          · exact h44 rfl
                                          · rcases f3 x16 with rfl | rfl | rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · exact h14 rfl
                                              · rcases f3 x21 with rfl | rfl | rfl
                                                · rcases f3 x24 with rfl | rfl | rfl
                                                  · exact h58 rfl
                                                  · exact h61 rfl
                                                  · exact h60 rfl
                                                · exact h33 rfl
                                                · exact h42 rfl
                                              · exact h34 rfl
                                            · exact h47 rfl
                                            · exact h46 rfl
                                        · exact h39 rfl
                                      · exact h12 rfl
                                      · rcases f3 x9 with rfl | rfl | rfl
                                        · exact h31 rfl
                                        · rcases f3 x21 with rfl | rfl | rfl
                                          · rcases f3 x10 with rfl | rfl | rfl
                                            · exact h33 rfl
                                            · rcases f3 x2 with rfl | rfl | rfl
                                              · rcases f3 x24 with rfl | rfl | rfl
                                                · exact h58 rfl
                                                · exact h61 rfl
                                                · rcases f3 x23 with rfl | rfl | rfl
                                                  · rcases f3 x16 with rfl | rfl | rfl
                                                    · exact h46 rfl
                                                    · exact h47 rfl
                                                    · rcases f3 x11 with rfl | rfl | rfl
                                                      · exact h36 rfl
                                                      · rcases f3 x30 with rfl | rfl | rfl
                                                        · exact h3 rfl
                                                        · exact h37 rfl
                                                        · exact h48 rfl
                                                      · exact h35 rfl
                                                  · exact h34 rfl
                                                  · exact h60 rfl
                                              · exact h8 rfl
                                              · exact h9 rfl
                                            · exact h14 rfl
                                          · exact h32 rfl
                                          · exact h42 rfl
                                        · exact h13 rfl
                                    · exact h43 rfl
                            · exact h16 rfl
                          · exact h29 rfl
                          · exact h21 rfl
                      · exact h22 rfl
                      · exact h54 rfl
                    · exact h4 rfl
                · exact h55 rfl
                · exact h26 rfl
              · exact h7 rfl
          · exact h25 rfl
        · exact h30 rfl
        · exact h27 rfl
    · rcases f3 x27 with rfl | rfl | rfl
      · rcases f3 x20 with rfl | rfl | rfl
        · exact h56 rfl
        · rcases f3 x31 with rfl | rfl | rfl
          · rcases f3 x1 with rfl | rfl | rfl
            · exact h5 rfl
            · exact h7 rfl
            · rcases f3 x17 with rfl | rfl | rfl
              · exact h51 rfl
              · rcases f3 x7 with rfl | rfl | rfl
                · exact h24 rfl
                · exact h25 rfl
                · rcases f3 x25 with rfl | rfl | rfl
                  · rcases f3 x29 with rfl | rfl | rfl
                    · exact h62 rfl
                    · exact h50 rfl
                    · rcases f3 x6 with rfl | rfl | rfl
                      · exact h23 rfl
                      · rcases f3 x19 with rfl | rfl | rfl
                        · rcases f3 x2 with rfl | rfl | rfl
                          · exact h11 rfl
                          · rcases f3 x14 with rfl | rfl | rfl
                            · rcases f3 x9 with rfl | rfl | rfl
                              · exact h31 rfl
                              · exact h8 rfl
                              · rcases f3 x21 with rfl | rfl | rfl
                                · exact h42 rfl
                                · rcases f3 x5 with rfl | rfl | rfl
                                  · exact h20 rfl
                                  · exact h19 rfl
                                  · rcases f3 x22 with rfl | rfl | rfl
                                    · rcases f3 x4 with rfl | rfl | rfl
                                      · exact h18 rfl
                                      · rcases f3 x13 with rfl | rfl | rfl
                                        · exact h40 rfl
                                        · exact h17 rfl
                                        · rcases f3 x3 with rfl | rfl | rfl
                                          · rcases f3 x15 with rfl | rfl | rfl
                                            · exact h15 rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · exact h14 rfl
                                              · exact h33 rfl
                                              · rcases f3 x23 with rfl | rfl | rfl
                                                · rcases f3 x11 with rfl | rfl | rfl
                                                  · exact h36 rfl
                                                  · rcases f3 x30 with rfl | rfl | rfl
                                                    · exact h3 rfl
                                                    · exact h37 rfl
                                                    · rcases f3 x16 with rfl | rfl | rfl
                                                      · exact h46 rfl
                                                      · rcases f3 x26 with rfl | rfl | rfl
                                                        · exact h2 rfl
                                                        · exact h47 rfl
                                                        · rcases f3 x24 with rfl | rfl | rfl
                                                          · exact h60 rfl
                                                          · exact h58 rfl
                                                          · exact h61 rfl
                                                      · exact h48 rfl
                                                  · exact h35 rfl
                                                · exact h44 rfl
                                                · exact h34 rfl
                                            · exact h39 rfl
                                          · exact h12 rfl
                                          · exact h13 rfl
                                      · exact h16 rfl
                                    · exact h29 rfl
                                    · exact h21 rfl
                                · exact h32 rfl
                            · exact h9 rfl
                            · exact h41 rfl
                          · exact h10 rfl
                        · exact h22 rfl
                        · exact h54 rfl
                      · exact h4 rfl
                  · exact h55 rfl
                  · exact h26 rfl
              · exact h6 rfl
          · exact h57 rfl
          · exact h53 rfl
        · rcases f3 x1 with rfl | rfl | rfl
          · exact h5 rfl
          · rcases f3 x17 with rfl | rfl | rfl
            · rcases f3 x31 with rfl | rfl | rfl
              · exact h51 rfl
              · rcases f3 x25 with rfl | rfl | rfl
                · rcases f3 x6 with rfl | rfl | rfl
                  · exact h23 rfl
                  · exact h4 rfl
                  · rcases f3 x5 with rfl | rfl | rfl
                    · exact h20 rfl
                    · rcases f3 x19 with rfl | rfl | rfl
                      · rcases f3 x4 with rfl | rfl | rfl
                        · exact h18 rfl
                        · exact h16 rfl
                        · rcases f3 x13 with rfl | rfl | rfl
                          · rcases f3 x22 with rfl | rfl | rfl
                            · exact h40 rfl
                            · exact h21 rfl
                            · rcases f3 x30 with rfl | rfl | rfl
                              · exact h3 rfl
                              · rcases f3 x11 with rfl | rfl | rfl
                                · exact h35 rfl
                                · exact h37 rfl
                                · rcases f3 x23 with rfl | rfl | rfl
                                  · rcases f3 x16 with rfl | rfl | rfl
                                    · exact h46 rfl
                                    · exact h48 rfl
                                    · rcases f3 x26 with rfl | rfl | rfl
                                      · exact h2 rfl
                                      · rcases f3 x14 with rfl | rfl | rfl
                                        · rcases f3 x2 with rfl | rfl | rfl
                                          · exact h9 rfl
                                          · exact h11 rfl
                                          · rcases f3 x9 with rfl | rfl | rfl
                                            · exact h31 rfl
                                            · rcases f3 x3 with rfl | rfl | rfl
                                              · rcases f3 x21 with rfl | rfl | rfl
                                                · exact h42 rfl
                                                · exact h32 rfl
                                                · rcases f3 x24 with rfl | rfl | rfl
                                                  · exact h60 rfl
                                                  · exact h61 rfl
                                                  · exact h58 rfl
                                              · exact h13 rfl
                                              · exact h12 rfl
                                            · exact h8 rfl
                                        · exact h43 rfl
                                        · exact h41 rfl
                                      · exact h47 rfl
                                  · rcases f3 x15 with rfl | rfl | rfl
                                    · exact h39 rfl
                                    · exact h44 rfl
                                    · rcases f3 x28 with rfl | rfl | rfl
                                      · exact h38 rfl
                                      · rcases f3 x14 with rfl | rfl | rfl
                                        · rcases f3 x2 with rfl | rfl | rfl
                                          · exact h9 rfl
                                          · exact h11 rfl
                                          · rcases f3 x9 with rfl | rfl | rfl
                                            · exact h31 rfl
                                            · rcases f3 x21 with rfl | rfl | rfl
                                              · exact h42 rfl
                                              · exact h32 rfl
                                              · rcases f3 x10 with rfl | rfl | rfl
                                                · rcases f3 x3 with rfl | rfl | rfl
                                                  · exact h14 rfl
                                                  · exact h13 rfl
                                                  · exact h12 rfl
                                                · exact h34 rfl
                                                · exact h33 rfl
                                            · exact h8 rfl
                                        · rcases f3 x26 with rfl | rfl | rfl
                                          · exact h2 rfl
                                          · exact h43 rfl
                                          · rcases f3 x24 with rfl | rfl | rfl
                                            · rcases f3 x21 with rfl | rfl | rfl
                                              · exact h58 rfl
                                              · exact h42 rfl
                                              · rcases f3 x9 with rfl | rfl | rfl
                                                · exact h31 rfl
                                                · rcases f3 x10 with rfl | rfl | rfl
                                                  · rcases f3 x3 with rfl | rfl | rfl
                                                    · exact h14 rfl
                                                    · exact h13 rfl
                                                    · exact h12 rfl
                                                  · exact h34 rfl
                                                  · exact h33 rfl
                                                · exact h32 rfl
                                            · exact h60 rfl
                                            · exact h61 rfl
                                        · exact h41 rfl
                                      · exact h45 rfl
                                  · exact h36 rfl
                              · exact h59 rfl
                          · rcases f3 x15 with rfl | rfl | rfl
                            · rcases f3 x3 with rfl | rfl | rfl
                              · exact h15 rfl
                              · rcases f3 x9 with rfl | rfl | rfl
                                · exact h31 rfl
                                · exact h13 rfl
                                · rcases f3 x2 with rfl | rfl | rfl
                                  · rcases f3 x14 with rfl | rfl | rfl
                                    · exact h9 rfl
                                    · rcases f3 x26 with rfl | rfl | rfl
                                      · exact h2 rfl
                                      · exact h43 rfl
                                      · rcases f3 x21 with rfl | rfl | rfl
                                        · rcases f3 x10 with rfl | rfl | rfl
                                          · exact h33 rfl
                                          · exact h14 rfl
                                          · rcases f3 x23 with rfl | rfl | rfl
                                            · exact h44 rfl
                                            · rcases f3 x24 with rfl | rfl | rfl
                                              · exact h58 rfl
                                              · exact h60 rfl
                                              · exact h61 rfl
                                            · exact h34 rfl
                                        · exact h42 rfl
                                        · exact h32 rfl
                                    · exact h41 rfl
                                  · exact h11 rfl
                                  · exact h8 rfl
                              · exact h12 rfl
                            · exact h39 rfl
                            · rcases f3 x28 with rfl | rfl | rfl
                              · exact h38 rfl
                              · rcases f3 x23 with rfl | rfl | rfl
                                · rcases f3 x11 with rfl | rfl | rfl
                                  · exact h36 rfl
                                  · exact h35 rfl
                                  · rcases f3 x30 with rfl | rfl | rfl
                                    · exact h3 rfl
                                    · rcases f3 x16 with rfl | rfl | rfl
                                      · exact h46 rfl
                                      · exact h48 rfl
                                      · rcases f3 x26 with rfl | rfl | rfl
                                        · exact h2 rfl
                                        · rcases f3 x14 with rfl | rfl | rfl
                                          · rcases f3 x2 with rfl | rfl | rfl
                                            · exact h9 rfl
                                            · exact h11 rfl
                                            · rcases f3 x9 with rfl | rfl | rfl
                                              · exact h31 rfl
                                              · rcases f3 x21 with rfl | rfl | rfl
                                                · exact h42 rfl
                                                · exact h32 rfl
                                                · rcases f3 x24 with rfl | rfl | rfl
                                                  · exact h60 rfl
                                                  · exact h61 rfl
                                                  · exact h58 rfl
                                              · exact h8 rfl
                                          · exact h43 rfl
                                          · exact h41 rfl
                                        · exact h47 rfl
                                    · exact h37 rfl
                                · rcases f3 x14 with rfl | rfl | rfl
                                  · rcases f3 x2 with rfl | rfl | rfl
                                    · exact h9 rfl
                                    · exact h11 rfl
                                    · rcases f3 x9 with rfl | rfl | rfl
                                      · exact h31 rfl
                                      · rcases f3 x21 with rfl | rfl | rfl
                                        · exact h42 rfl
                                        · exact h32 rfl
                                        · rcases f3 x10 with rfl | rfl | rfl
                                          · rcases f3 x3 with rfl | rfl | rfl
                                            · exact h14 rfl
                                            · exact h13 rfl
                                            · exact h12 rfl
                                          · exact h34 rfl
                                          · exact h33 rfl
                                      · exact h8 rfl
                                  · rcases f3 x26 with rfl | rfl | rfl
                                    · exact h2 rfl
                                    · exact h43 rfl
                                    · rcases f3 x16 with rfl | rfl | rfl
                                      · rcases f3 x24 with rfl | rfl | rfl
                                        · rcases f3 x21 with rfl | rfl | rfl
                                          · exact h58 rfl
                                          · exact h42 rfl
                                          · rcases f3 x9 with rfl | rfl | rfl
                                            · exact h31 rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · rcases f3 x3 with rfl | rfl | rfl
                                                · exact h14 rfl
                                                · exact h13 rfl
                                                · exact h12 rfl
                                              · exact h34 rfl
                                              · exact h33 rfl
                                            · exact h32 rfl
                                        · exact h60 rfl
                                        · exact h61 rfl
                                      · exact h46 rfl
                                      · exact h47 rfl
                                  · exact h41 rfl
                                · exact h44 rfl
                              · exact h45 rfl
                          · exact h17 rfl
                      · rcases f3 x29 with rfl | rfl | rfl
                        · exact h50 rfl
                        · exact h54 rfl
                        · rcases f3 x2 with rfl | rfl | rfl
                          · rcases f3 x14 with rfl | rfl | rfl
                            · exact h9 rfl
                            · rcases f3 x26 with rfl | rfl | rfl
                              · exact h2 rfl
                              · exact h43 rfl
                              · rcases f3 x9 with rfl | rfl | rfl
                                · exact h8 rfl
                                · exact h31 rfl
                                · rcases f3 x21 with rfl | rfl | rfl
                                  · rcases f3 x24 with rfl | rfl | rfl
                                    · exact h58 rfl
                                    · rcases f3 x23 with rfl | rfl | rfl
                                      · rcases f3 x16 with rfl | rfl | rfl
                                        · exact h46 rfl
                                        · rcases f3 x30 with rfl | rfl | rfl
                                          · exact h3 rfl
                                          · exact h48 rfl
                                          · rcases f3 x22 with rfl | rfl | rfl
                                            · rcases f3 x11 with rfl | rfl | rfl
                                              · exact h36 rfl
                                              · rcases f3 x13 with rfl | rfl | rfl
                                                · exact h40 rfl
                                                · exact h35 rfl
                                                · rcases f3 x15 with rfl | rfl | rfl
                                                  · exact h44 rfl
                                                  · rcases f3 x3 with rfl | rfl | rfl
                                                    · rcases f3 x4 with rfl | rfl | rfl
                                                      · exact h12 rfl
                                                      · exact h16 rfl
                                                      · exact h17 rfl
                                                    · exact h15 rfl
                                                    · exact h13 rfl
                                                  · exact h39 rfl
                                              · exact h37 rfl
                                            · exact h21 rfl
                                            · exact h59 rfl
                                        · exact h47 rfl
                                      · exact h60 rfl
                                      · rcases f3 x10 with rfl | rfl | rfl
                                        · exact h33 rfl
                                        · rcases f3 x3 with rfl | rfl | rfl
                                          · rcases f3 x15 with rfl | rfl | rfl
                                            · exact h15 rfl
                                            · rcases f3 x4 with rfl | rfl | rfl
                                              · exact h12 rfl
                                              · exact h16 rfl
                                              · rcases f3 x13 with rfl | rfl | rfl
                                                · rcases f3 x22 with rfl | rfl | rfl
                                                  · exact h40 rfl
                                                  · exact h21 rfl
                                                  · rcases f3 x30 with rfl | rfl | rfl
                                                    · exact h3 rfl
                                                    · rcases f3 x11 with rfl | rfl | rfl
                                                      · exact h35 rfl
                                                      · exact h37 rfl
                                                      · exact h36 rfl
                                                    · exact h59 rfl
                                                · exact h39 rfl
                                                · exact h17 rfl
                                            · exact h44 rfl
                                          · exact h14 rfl
                                          · exact h13 rfl
                                        · exact h34 rfl
                                    · exact h61 rfl
                                  · exact h42 rfl
                                  · exact h32 rfl
                            · exact h41 rfl
                          · exact h11 rfl
                          · exact h10 rfl
                      · exact h22 rfl
                    · exact h19 rfl
                · rcases f3 x29 with rfl | rfl | rfl
                  · exact h50 rfl
                  · exact h62 rfl
                  · rcases f3 x2 with rfl | rfl | rfl
                    · rcases f3 x14 with rfl | rfl | rfl
                      · exact h9 rfl
                      · rcases f3 x26 with rfl | rfl | rfl
                        · exact h2 rfl
                        · exact h43 rfl
                        · rcases f3 x7 with rfl | rfl | rfl
                          · exact h24 rfl
                          · exact h26 rfl
                          · rcases f3 x19 with rfl | rfl | rfl
                            · rcases f3 x6 with rfl | rfl | rfl
                              · exact h22 rfl
                              · exact h4 rfl
                              · rcases f3 x5 with rfl | rfl | rfl
                                · exact h20 rfl
                                · rcases f3 x4 with rfl | rfl | rfl
                                  · exact h18 rfl
                                  · exact h16 rfl
                                  · rcases f3 x13 with rfl | rfl | rfl
                                    · rcases f3 x22 with rfl | rfl | rfl
                                      · exact h40 rfl
                                      · exact h21 rfl
                                      · rcases f3 x30 with rfl | rfl | rfl
                                        · exact h3 rfl
                                        · rcases f3 x16 with rfl | rfl | rfl
                                          · rcases f3 x11 with rfl | rfl | rfl
                                            · exact h35 rfl
                                            · exact h37 rfl
                                            · rcases f3 x23 with rfl | rfl | rfl
                                              · exact h46 rfl
                                              · rcases f3 x15 with rfl | rfl | rfl
                                                · exact h39 rfl
                                                · exact h44 rfl
                                                · rcases f3 x24 with rfl | rfl | rfl
                                                  · rcases f3 x21 with rfl | rfl | rfl
                                                    · exact h58 rfl
                                                    · exact h42 rfl
                                                    · rcases f3 x10 with rfl | rfl | rfl
                                                      · rcases f3 x3 with rfl | rfl | rfl
                                                        · exact h14 rfl
                                                        · rcases f3 x9 with rfl | rfl | rfl
                                                          · exact h8 rfl
                                                          · exact h13 rfl
                                                          · exact h32 rfl
                                                        · exact h12 rfl
                                                      · exact h34 rfl
                                                      · exact h33 rfl
                                                  · exact h60 rfl
                                                  · exact h61 rfl
                                              · exact h36 rfl
                                          · exact h48 rfl
                                          · exact h47 rfl
                                        · exact h59 rfl
                                    · rcases f3 x15 with rfl | rfl | rfl
                                      · rcases f3 x3 with rfl | rfl | rfl
                                        · exact h15 rfl
                                        · rcases f3 x9 with rfl | rfl | rfl
                                          · exact h8 rfl
                                          · exact h13 rfl
                                          · rcases f3 x21 with rfl | rfl | rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · exact h33 rfl
                                              · exact h14 rfl
                                              · rcases f3 x23 with rfl | rfl | rfl
                                                · exact h44 rfl
                                                · rcases f3 x24 with rfl | rfl | rfl
                                                  · exact h58 rfl
                                                  · exact h60 rfl
                                                  · exact h61 rfl
                                                · exact h34 rfl
                                            · exact h42 rfl
                                            · exact h32 rfl
                                        · exact h12 rfl
                                      · exact h39 rfl
                                      · rcases f3 x28 with rfl | rfl | rfl
                                        · exact h38 rfl
                                        · rcases f3 x23 with rfl | rfl | rfl
                                          · rcases f3 x16 with rfl | rfl | rfl
                                            · exact h46 rfl
                                            · rcases f3 x30 with rfl | rfl | rfl
                                              · exact h3 rfl
                                              · exact h48 rfl
                                              · rcases f3 x11 with rfl | rfl | rfl
                                                · exact h36 rfl
                                                · exact h35 rfl
                                                · exact h37 rfl
                                            · exact h47 rfl
                                          · rcases f3 x16 with rfl | rfl | rfl
                                            · rcases f3 x24 with rfl | rfl | rfl
                                              · rcases f3 x21 with rfl | rfl | rfl
                                                · exact h58 rfl
                                                · exact h42 rfl
                                                · rcases f3 x10 with rfl | rfl | rfl
                                                  · rcases f3 x3 with rfl | rfl | rfl
                                                    · exact h14 rfl
                                                    · rcases f3 x9 with rfl | rfl | rfl
                                                      · exact h8 rfl
                                                      · exact h13 rfl
                                                      · exact h32 rfl
                                                    · exact h12 rfl
                                                  · exact h34 rfl
                                                  · exact h33 rfl
                                              · exact h60 rfl
                                              · exact h61 rfl
                                            · exact h46 rfl
                                            · exact h47 rfl
                                          · exact h44 rfl
                                        · exact h45 rfl
                                    · exact h17 rfl
                                · exact h19 rfl
                            · rcases f3 x9 with rfl | rfl | rfl
                              · exact h8 rfl
                              · exact h31 rfl
                              · rcases f3 x21 with rfl | rfl | rfl
                                · rcases f3 x24 with rfl | rfl | rfl
                                  · exact h58 rfl
                                  · rcases f3 x23 with rfl | rfl | rfl
                                    · rcases f3 x16 with rfl | rfl | rfl
                                      · exact h46 rfl
                                      · rcases f3 x30 with rfl | rfl | rfl
                                        · exact h3 rfl
                                        · exact h48 rfl
                                        · rcases f3 x22 with rfl | rfl | rfl
                                          · rcases f3 x11 with rfl | rfl | rfl
                                            · exact h36 rfl
                                            · rcases f3 x13 with rfl | rfl | rfl
                                              · exact h40 rfl
                                              · exact h35 rfl
                                              · rcases f3 x15 with rfl | rfl | rfl
                                                · exact h44 rfl
                                                · rcases f3 x3 with rfl | rfl | rfl
                                                  · rcases f3 x4 with rfl | rfl | rfl
                                                    · exact h12 rfl
                                                    · exact h18 rfl
                                                    · exact h17 rfl
                                                  · exact h15 rfl
                                                  · exact h13 rfl
                                                · exact h39 rfl
                                            · exact h37 rfl
                                          · exact h29 rfl
                                          · exact h59 rfl
                                      · exact h47 rfl
                                    · exact h60 rfl
                                    · rcases f3 x10 with rfl | rfl | rfl
                                      · exact h33 rfl
                                      · rcases f3 x3 with rfl | rfl | rfl
                                        · rcases f3 x15 with rfl | rfl | rfl
                                          · exact h15 rfl
                                          · rcases f3 x4 with rfl | rfl | rfl
                                            · exact h12 rfl
                                            · exact h18 rfl
                                            · rcases f3 x13 with rfl | rfl | rfl
                                              · rcases f3 x22 with rfl | rfl | rfl
                                                · exact h40 rfl
                                                · exact h29 rfl
                                                · rcases f3 x30 with rfl | rfl | rfl
                                                  · exact h3 rfl
                                                  · rcases f3 x11 with rfl | rfl | rfl
                                                    · exact h35 rfl
                                                    · exact h37 rfl
                                                    · exact h36 rfl
                                                  · exact h59 rfl
                                              · exact h39 rfl
                                              · exact h17 rfl
                                          · exact h44 rfl
                                        · exact h14 rfl
                                        · exact h13 rfl
                                      · exact h34 rfl
                                  · exact h61 rfl
                                · exact h42 rfl
                                · exact h32 rfl
                            · exact h54 rfl
                      · exact h41 rfl
                    · exact h11 rfl
                    · exact h10 rfl
                · exact h55 rfl
              · exact h53 rfl
            · exact h6 rfl
            · rcases f3 x7 with rfl | rfl | rfl
              · exact h24 rfl
              · rcases f3 x25 with rfl | rfl | rfl
                · rcases f3 x29 with rfl | rfl | rfl
                  · exact h62 rfl
                  · rcases f3 x6 with rfl | rfl | rfl
                    · exact h23 rfl
                    · exact h4 rfl
                    · rcases f3 x19 with rfl | rfl | rfl
                      · rcases f3 x5 with rfl | rfl | rfl
                        · exact h20 rfl
                        · rcases f3 x4 with rfl | rfl | rfl
                          · exact h18 rfl
                          · exact h16 rfl
                          · rcases f3 x28 with rfl | rfl | rfl
                            · exact h38 rfl
                            · rcases f3 x15 with rfl | rfl | rfl
                              · rcases f3 x13 with rfl | rfl | rfl
                                · exact h39 rfl
                                · rcases f3 x3 with rfl | rfl | rfl
                                  · exact h15 rfl
                                  · rcases f3 x9 with rfl | rfl | rfl
                                    · exact h31 rfl
                                    · exact h13 rfl
                                    · rcases f3 x2 with rfl | rfl | rfl
                                      · rcases f3 x14 with rfl | rfl | rfl
                                        · exact h9 rfl
                                        · rcases f3 x26 with rfl | rfl | rfl
                                          · exact h2 rfl
                                          · exact h43 rfl
                                          · rcases f3 x21 with rfl | rfl | rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · exact h33 rfl
                                              · exact h14 rfl
                                              · rcases f3 x23 with rfl | rfl | rfl
                                                · exact h44 rfl
                                                · rcases f3 x24 with rfl | rfl | rfl
                                                  · exact h58 rfl
                                                  · exact h60 rfl
                                                  · exact h61 rfl
                                                · exact h34 rfl
                                            · exact h42 rfl
                                            · exact h32 rfl
                                        · exact h41 rfl
                                      · exact h10 rfl
                                      · exact h8 rfl
                                  · exact h12 rfl
                                · exact h17 rfl
                              · exact h45 rfl
                              · rcases f3 x23 with rfl | rfl | rfl
                                · rcases f3 x14 with rfl | rfl | rfl
                                  · rcases f3 x2 with rfl | rfl | rfl
                                    · exact h9 rfl
                                    · exact h10 rfl
                                    · rcases f3 x9 with rfl | rfl | rfl
                                      · exact h31 rfl
                                      · rcases f3 x21 with rfl | rfl | rfl
                                        · exact h42 rfl
                                        · exact h32 rfl
                                        · rcases f3 x10 with rfl | rfl | rfl
                                          · exact h34 rfl
                                          · rcases f3 x24 with rfl | rfl | rfl
                                            · exact h60 rfl
                                            · rcases f3 x26 with rfl | rfl | rfl
                                              · exact h2 rfl
                                              · exact h61 rfl
                                              · rcases f3 x16 with rfl | rfl | rfl
                                                · exact h46 rfl
                                                · rcases f3 x30 with rfl | rfl | rfl
                                                  · exact h3 rfl
                                                  · exact h48 rfl
                                                  · rcases f3 x22 with rfl | rfl | rfl
                                                    · rcases f3 x13 with rfl | rfl | rfl
                                                      · exact h40 rfl
                                                      · rcases f3 x11 with rfl | rfl | rfl
                                                        · exact h36 rfl
                                                        · exact h35 rfl
                                                        · exact h37 rfl
                                                      · exact h17 rfl
                                                    · exact h21 rfl
                                                    · exact h59 rfl
                                                · exact h47 rfl
                                            · exact h58 rfl
                                          · exact h33 rfl
                                      · exact h8 rfl
                                  · rcases f3 x26 with rfl | rfl | rfl
                                    · exact h2 rfl
                                    · exact h43 rfl
                                    · rcases f3 x16 with rfl | rfl | rfl
                                      · exact h46 rfl
                                      · rcases f3 x30 with rfl | rfl | rfl
                                        · exact h3 rfl
                                        · exact h48 rfl
                                        · rcases f3 x22 with rfl | rfl | rfl
                                          · rcases f3 x13 with rfl | rfl | rfl
                                            · exact h40 rfl
                                            · rcases f3 x11 with rfl | rfl | rfl
                                              · exact h36 rfl
                                              · exact h35 rfl
                                              · exact h37 rfl
                                            · exact h17 rfl
                                          · exact h21 rfl
                                          · exact h59 rfl
                                      · exact h47 rfl
                                  · exact h41 rfl
                                · rcases f3 x14 with rfl | rfl | rfl
                                  · rcases f3 x2 with rfl | rfl | rfl
                                    · exact h9 rfl
                                    · exact h10 rfl
                                    · rcases f3 x9 with rfl | rfl | rfl
                                      · exact h31 rfl
                                      · rcases f3 x21 with rfl | rfl | rfl
                                        · exact h42 rfl
                                        · exact h32 rfl
                                        · rcases f3 x10 with rfl | rfl | rfl
                                          · rcases f3 x3 with rfl | rfl | rfl
                                            · exact h14 rfl
                                            · exact h13 rfl
                                            · exact h12 rfl
                                          · exact h34 rfl
                                          · exact h33 rfl
                                      · exact h8 rfl
                                  · rcases f3 x26 with rfl | rfl | rfl
                                    · exact h2 rfl
                                    · exact h43 rfl
                                    · rcases f3 x16 with rfl | rfl | rfl
                                      · rcases f3 x24 with rfl | rfl | rfl
                                        · rcases f3 x21 with rfl | rfl | rfl
                                          · exact h58 rfl
                                          · exact h42 rfl
                                          · rcases f3 x9 with rfl | rfl | rfl
                                            · exact h31 rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · rcases f3 x3 with rfl | rfl | rfl
                                                · exact h14 rfl
                                                · exact h13 rfl
                                                · exact h12 rfl
                                              · exact h34 rfl
                                              · exact h33 rfl
                                            · exact h32 rfl
                                        · exact h60 rfl
                                        · exact h61 rfl
                                      · exact h46 rfl
                                      · exact h47 rfl
                                  · exact h41 rfl
                                · exact h44 rfl
                            · exact h49 rfl
                        · exact h19 rfl
                      · exact h54 rfl
                      · exact h22 rfl
                  · exact h50 rfl
                · exact h26 rfl
                · exact h55 rfl
              · exact h25 rfl
          · exact h7 rfl
      · exact h30 rfl
      · exact h52 rfl
  · exact h28 rfl
  · rcases f3 x18 with rfl | rfl | rfl
    · exact h1 rfl
    · rcases f3 x7 with rfl | rfl | rfl
      · rcases f3 x27 with rfl | rfl | rfl
        · exact h27 rfl
        · exact h30 rfl
        · rcases f3 x17 with rfl | rfl | rfl
          · exact h25 rfl
          · rcases f3 x1 with rfl | rfl | rfl
            · rcases f3 x20 with rfl | rfl | rfl
              · exact h7 rfl
              · rcases f3 x25 with rfl | rfl | rfl
                · exact h26 rfl
                · exact h55 rfl
                · rcases f3 x29 with rfl | rfl | rfl
                  · rcases f3 x6 with rfl | rfl | rfl
                    · exact h4 rfl
                    · rcases f3 x19 with rfl | rfl | rfl
                      · exact h54 rfl
                      · exact h22 rfl
                      · rcases f3 x5 with rfl | rfl | rfl
                        · rcases f3 x22 with rfl | rfl | rfl
                          · exact h21 rfl
                          · exact h29 rfl
                          · rcases f3 x30 with rfl | rfl | rfl
                            · exact h3 rfl
                            · rcases f3 x4 with rfl | rfl | rfl
                              · exact h16 rfl
                              · rcases f3 x13 with rfl | rfl | rfl
                                · rcases f3 x28 with rfl | rfl | rfl
                                  · rcases f3 x11 with rfl | rfl | rfl
                                    · exact h35 rfl
                                    · exact h37 rfl
                                    · rcases f3 x23 with rfl | rfl | rfl
                                      · rcases f3 x16 with rfl | rfl | rfl
                                        · exact h46 rfl
                                        · exact h48 rfl
                                        · rcases f3 x26 with rfl | rfl | rfl
                                          · exact h2 rfl
                                          · rcases f3 x24 with rfl | rfl | rfl
                                            · exact h60 rfl
                                            · exact h61 rfl
                                            · rcases f3 x3 with rfl | rfl | rfl
                                              · rcases f3 x9 with rfl | rfl | rfl
                                                · exact h13 rfl
                                                · rcases f3 x21 with rfl | rfl | rfl
                                                  · rcases f3 x2 with rfl | rfl | rfl
                                                    · exact h10 rfl
                                                    · exact h8 rfl
                                                    · rcases f3 x14 with rfl | rfl | rfl
                                                      · exact h42 rfl
                                                      · exact h41 rfl
                                                      · exact h9 rfl
                                                  · exact h32 rfl
                                                  · exact h58 rfl
                                                · exact h31 rfl
                                              · exact h12 rfl
                                              · rcases f3 x10 with rfl | rfl | rfl
                                                · exact h34 rfl
                                                · rcases f3 x21 with rfl | rfl | rfl
                                                  · rcases f3 x14 with rfl | rfl | rfl
                                                    · exact h42 rfl
                                                    · exact h41 rfl
                                                    · rcases f3 x2 with rfl | rfl | rfl
                                                      · exact h10 rfl
                                                      · rcases f3 x9 with rfl | rfl | rfl
                                                        · exact h32 rfl
                                                        · exact h8 rfl
                                                        · exact h13 rfl
                                                      · exact h9 rfl
                                                  · exact h33 rfl
                                                  · exact h58 rfl
                                                · exact h14 rfl
                                          · exact h47 rfl
                                      · rcases f3 x15 with rfl | rfl | rfl
                                        · exact h39 rfl
                                        · exact h44 rfl
                                        · rcases f3 x3 with rfl | rfl | rfl
                                          · rcases f3 x9 with rfl | rfl | rfl
                                            · exact h13 rfl
                                            · rcases f3 x2 with rfl | rfl | rfl
                                              · exact h10 rfl
                                              · exact h8 rfl
                                              · rcases f3 x14 with rfl | rfl | rfl
                                                · rcases f3 x21 with rfl | rfl | rfl
                                                  · exact h42 rfl
                                                  · exact h32 rfl
                                                  · rcases f3 x10 with rfl | rfl | rfl
                                                    · exact h14 rfl
                                                    · exact h34 rfl
                                                    · exact h33 rfl
                                                · exact h41 rfl
                                                · exact h9 rfl
                                            · exact h31 rfl
                                          · exact h12 rfl
                                          · exact h15 rfl
                                      · exact h36 rfl
                                  · exact h49 rfl
                                  · exact h38 rfl
                                · exact h17 rfl
                                · exact h40 rfl
                              · exact h18 rfl
                            · exact h59 rfl
                        · exact h19 rfl
                        · exact h20 rfl
                    · exact h23 rfl
                  · exact h50 rfl
                  · exact h62 rfl
              · exact h56 rfl
            · exact h6 rfl
            · exact h5 rfl
          · rcases f3 x31 with rfl | rfl | rfl
            · rcases f3 x20 with rfl | rfl | rfl
              · exact h57 rfl
              · rcases f3 x25 with rfl | rfl | rfl
                · exact h26 rfl
                · exact h55 rfl
                · rcases f3 x1 with rfl | rfl | rfl
                  · rcases f3 x6 with rfl | rfl | rfl
                    · exact h4 rfl
                    · rcases f3 x5 with rfl | rfl | rfl
                      · rcases f3 x22 with rfl | rfl | rfl
                        · exact h21 rfl
                        · exact h29 rfl
                        · rcases f3 x30 with rfl | rfl | rfl
                          · exact h3 rfl
                          · rcases f3 x19 with rfl | rfl | rfl
                            · rcases f3 x29 with rfl | rfl | rfl
                              · exact h54 rfl
                              · rcases f3 x2 with rfl | rfl | rfl
                                · exact h11 rfl
                                · exact h10 rfl
                                · rcases f3 x14 with rfl | rfl | rfl
                                  · rcases f3 x9 with rfl | rfl | rfl
                                    · exact h31 rfl
                                    · rcases f3 x21 with rfl | rfl | rfl
                                      · exact h42 rfl
                                      · exact h32 rfl
                                      · rcases f3 x13 with rfl | rfl | rfl
                                        · rcases f3 x11 with rfl | rfl | rfl
                                          · exact h35 rfl
                                          · exact h37 rfl
                                          · rcases f3 x23 with rfl | rfl | rfl
                                            · rcases f3 x16 with rfl | rfl | rfl
                                              · exact h46 rfl
                                              · exact h48 rfl
                                              · rcases f3 x10 with rfl | rfl | rfl
                                                · exact h34 rfl
                                                · rcases f3 x26 with rfl | rfl | rfl
                                                  · exact h2 rfl
                                                  · rcases f3 x24 with rfl | rfl | rfl
                                                    · exact h60 rfl
                                                    · exact h61 rfl
                                                    · exact h58 rfl
                                                  · exact h47 rfl
                                                · exact h33 rfl
                                            · rcases f3 x15 with rfl | rfl | rfl
                                              · exact h39 rfl
                                              · exact h44 rfl
                                              · rcases f3 x3 with rfl | rfl | rfl
                                                · rcases f3 x10 with rfl | rfl | rfl
                                                  · exact h14 rfl
                                                  · exact h34 rfl
                                                  · exact h33 rfl
                                                · exact h13 rfl
                                                · exact h15 rfl
                                            · exact h36 rfl
                                        · rcases f3 x4 with rfl | rfl | rfl
                                          · exact h16 rfl
                                          · exact h17 rfl
                                          · rcases f3 x3 with rfl | rfl | rfl
                                            · rcases f3 x15 with rfl | rfl | rfl
                                              · exact h15 rfl
                                              · exact h39 rfl
                                              · rcases f3 x10 with rfl | rfl | rfl
                                                · exact h14 rfl
                                                · rcases f3 x23 with rfl | rfl | rfl
                                                  · rcases f3 x16 with rfl | rfl | rfl
                                                    · exact h46 rfl
                                                    · exact h48 rfl
                                                    · rcases f3 x26 with rfl | rfl | rfl
                                                      · exact h2 rfl
                                                      · rcases f3 x24 with rfl | rfl | rfl
                                                        · exact h60 rfl
                                                        · exact h61 rfl
                                                        · exact h58 rfl
                                                      · exact h47 rfl
                                                  · exact h34 rfl
                                                  · exact h44 rfl
                                                · exact h33 rfl
                                            · exact h13 rfl
                                            · exact h12 rfl
                                        · exact h40 rfl
                                    · exact h8 rfl
                                  · exact h41 rfl
                                  · exact h9 rfl
                              · exact h50 rfl
                            · exact h22 rfl
                            · rcases f3 x4 with rfl | rfl | rfl
                              · exact h16 rfl
                              · rcases f3 x13 with rfl | rfl | rfl
                                · rcases f3 x11 with rfl | rfl | rfl
                                  · exact h35 rfl
                                  · exact h37 rfl
                                  · rcases f3 x23 with rfl | rfl | rfl
                                    · rcases f3 x16 with rfl | rfl | rfl
                                      · exact h46 rfl
                                      · exact h48 rfl
                                      · rcases f3 x26 with rfl | rfl | rfl
                                        · exact h2 rfl
                                        · rcases f3 x24 with rfl | rfl | rfl
                                          · exact h60 rfl
                                          · exact h61 rfl
                                          · rcases f3 x3 with rfl | rfl | rfl
                                            · rcases f3 x9 with rfl | rfl | rfl
                                              · exact h13 rfl
                                              · rcases f3 x21 with rfl | rfl | rfl
                                                · rcases f3 x2 with rfl | rfl | rfl
                                                  · exact h11 rfl
                                                  · exact h8 rfl
                                                  · rcases f3 x14 with rfl | rfl | rfl
                                                    · exact h42 rfl
                                                    · exact h41 rfl
                                                    · exact h9 rfl
                                                · exact h32 rfl
                                                · exact h58 rfl
                                              · exact h31 rfl
                                            · exact h12 rfl
                                            · rcases f3 x15 with rfl | rfl | rfl
                                              · exact h39 rfl
                                              · rcases f3 x10 with rfl | rfl | rfl
                                                · exact h34 rfl
                                                · rcases f3 x21 with rfl | rfl | rfl
                                                  · rcases f3 x14 with rfl | rfl | rfl
                                                    · exact h42 rfl
                                                    · exact h41 rfl
                                                    · rcases f3 x2 with rfl | rfl | rfl
                                                      · exact h11 rfl
                                                      · rcases f3 x9 with rfl | rfl | rfl
                                                        · exact h32 rfl
                                                        · exact h8 rfl
                                                        · exact h13 rfl
                                                      · exact h9 rfl
                                                  · exact h33 rfl
                                                  · exact h58 rfl
                                                · exact h14 rfl
                                              · exact h15 rfl
                                        · exact h47 rfl
                                    · rcases f3 x15 with rfl | rfl | rfl
                                      · exact h39 rfl
                                      · exact h44 rfl
                                      · rcases f3 x3 with rfl | rfl | rfl
                                        · rcases f3 x9 with rfl | rfl | rfl
                                          · exact h13 rfl
                                          · rcases f3 x2 with rfl | rfl | rfl
                                            · exact h11 rfl
                                            · exact h8 rfl
                                            · rcases f3 x14 with rfl | rfl | rfl
                                              · rcases f3 x21 with rfl | rfl | rfl
                                                · exact h42 rfl
                                                · exact h32 rfl
                                                · rcases f3 x10 with rfl | rfl | rfl
                                                  · exact h14 rfl
                                                  · exact h34 rfl
                                                  · exact h33 rfl
                                              · exact h41 rfl
                                              · exact h9 rfl
                                          · exact h31 rfl
                                        · exact h12 rfl
                                        · exact h15 rfl
                                    · exact h36 rfl
                                · exact h17 rfl
                                · exact h40 rfl
                              · exact h18 rfl
                          · exact h59 rfl
                      · exact h19 rfl
                      · exact h20 rfl
                    · exact h23 rfl
                  · exact h7 rfl
                  · exact h5 rfl
              · exact h56 rfl
            · exact h53 rfl
            · exact h51 rfl
      · rcases f3 x17 with rfl | rfl | rfl
        · rcases f3 x31 with rfl | rfl | rfl
          · exact h51 rfl
          · exact h53 rfl
          · rcases f3 x1 with rfl | rfl | rfl
            · exact h6 rfl
            · rcases f3 x20 with rfl | rfl | rfl
              · rcases f3 x25 with rfl | rfl | rfl
                · exact h55 rfl
                · exact h26 rfl
                · rcases f3 x29 with rfl | rfl | rfl
                  · exact h50 rfl
                  · rcases f3 x6 with rfl | rfl | rfl
                    · rcases f3 x19 with rfl | rfl | rfl
                      · exact h22 rfl
                      · exact h54 rfl
                      · rcases f3 x2 with rfl | rfl | rfl
                        · rcases f3 x14 with rfl | rfl | rfl
                          · exact h9 rfl
                          · exact h41 rfl
                          · rcases f3 x26 with rfl | rfl | rfl
                            · exact h2 rfl
                            · rcases f3 x9 with rfl | rfl | rfl
                              · exact h8 rfl
                              · rcases f3 x21 with rfl | rfl | rfl
                                · rcases f3 x5 with rfl | rfl | rfl
                                  · exact h19 rfl
                                  · rcases f3 x4 with rfl | rfl | rfl
                                    · rcases f3 x3 with rfl | rfl | rfl
                                      · exact h12 rfl
                                      · exact h13 rfl
                                      · rcases f3 x10 with rfl | rfl | rfl
                                        · exact h33 rfl
                                        · rcases f3 x28 with rfl | rfl | rfl
                                          · exact h49 rfl
                                          · rcases f3 x15 with rfl | rfl | rfl
                                            · rcases f3 x23 with rfl | rfl | rfl
                                              · exact h44 rfl
                                              · exact h34 rfl
                                              · rcases f3 x24 with rfl | rfl | rfl
                                                · exact h58 rfl
                                                · exact h61 rfl
                                                · exact h60 rfl
                                            · exact h45 rfl
                                            · exact h15 rfl
                                          · exact h38 rfl
                                        · exact h14 rfl
                                    · exact h16 rfl
                                    · exact h18 rfl
                                  · exact h20 rfl
                                · exact h32 rfl
                                · exact h42 rfl
                              · exact h31 rfl
                            · exact h43 rfl
                        · exact h10 rfl
                        · exact h11 rfl
                    · exact h4 rfl
                    · exact h23 rfl
                  · exact h62 rfl
              · exact h7 rfl
              · exact h57 rfl
            · exact h5 rfl
        · exact h25 rfl
        · rcases f3 x31 with rfl | rfl | rfl
          · rcases f3 x25 with rfl | rfl | rfl
            · rcases f3 x29 with rfl | rfl | rfl
              · exact h62 rfl
              · rcases f3 x2 with rfl | rfl | rfl
                · exact h11 rfl
                · exact h10 rfl
                · rcases f3 x14 with rfl | rfl | rfl
                  · rcases f3 x19 with rfl | rfl | rfl
                    · rcases f3 x9 with rfl | rfl | rfl
                      · exact h31 rfl
                      · rcases f3 x21 with rfl | rfl | rfl
                        · exact h42 rfl
                        · exact h32 rfl
                        · rcases f3 x22 with rfl | rfl | rfl
                          · rcases f3 x5 with rfl | rfl | rfl
                            · exact h21 rfl
                            · rcases f3 x4 with rfl | rfl | rfl
                              · exact h18 rfl
                              · exact h16 rfl
                              · rcases f3 x13 with rfl | rfl | rfl
                                · exact h40 rfl
                                · rcases f3 x3 with rfl | rfl | rfl
                                  · rcases f3 x15 with rfl | rfl | rfl
                                    · exact h15 rfl
                                    · exact h39 rfl
                                    · rcases f3 x10 with rfl | rfl | rfl
                                      · exact h14 rfl
                                      · rcases f3 x23 with rfl | rfl | rfl
                                        · rcases f3 x11 with rfl | rfl | rfl
                                          · exact h36 rfl
                                          · exact h35 rfl
                                          · rcases f3 x30 with rfl | rfl | rfl
                                            · exact h3 rfl
                                            · rcases f3 x16 with rfl | rfl | rfl
                                              · exact h46 rfl
                                              · exact h48 rfl
                                              · rcases f3 x26 with rfl | rfl | rfl
                                                · exact h2 rfl
                                                · rcases f3 x24 with rfl | rfl | rfl
                                                  · exact h60 rfl
                                                  · exact h61 rfl
                                                  · exact h58 rfl
                                                · exact h47 rfl
                                            · exact h37 rfl
                                        · exact h34 rfl
                                        · exact h44 rfl
                                      · exact h33 rfl
                                  · exact h13 rfl
                                  · exact h12 rfl
                                · exact h17 rfl
                            · exact h20 rfl
                          · exact h29 rfl
                          · rcases f3 x30 with rfl | rfl | rfl
                            · exact h3 rfl
                            · rcases f3 x13 with rfl | rfl | rfl
                              · rcases f3 x11 with rfl | rfl | rfl
                                · exact h35 rfl
                                · exact h37 rfl
                                · rcases f3 x23 with rfl | rfl | rfl
                                  · rcases f3 x16 with rfl | rfl | rfl
                                    · exact h46 rfl
                                    · exact h48 rfl
                                    · rcases f3 x10 with rfl | rfl | rfl
                                      · exact h34 rfl
                                      · rcases f3 x26 with rfl | rfl | rfl
                                        · exact h2 rfl
                                        · rcases f3 x24 with rfl | rfl | rfl
                                          · exact h60 rfl
                                          · exact h61 rfl
                                          · exact h58 rfl
                                        · exact h47 rfl
                                      · exact h33 rfl
                                  · rcases f3 x15 with rfl | rfl | rfl
                                    · exact h39 rfl
                                    · exact h44 rfl
                                    · rcases f3 x3 with rfl | rfl | rfl
                                      · rcases f3 x10 with rfl | rfl | rfl
                                        · exact h14 rfl
                                        · exact h34 rfl
                                        · exact h33 rfl
                                      · exact h13 rfl
                                      · exact h15 rfl
                                  · exact h36 rfl
                              · rcases f3 x4 with rfl | rfl | rfl
                                · exact h18 rfl
                                · exact h17 rfl
                                · rcases f3 x3 with rfl | rfl | rfl
                                  · rcases f3 x15 with rfl | rfl | rfl
                                    · exact h15 rfl
                                    · exact h39 rfl
                                    · rcases f3 x10 with rfl | rfl | rfl
                                      · exact h14 rfl
                                      · rcases f3 x23 with rfl | rfl | rfl
                                        · rcases f3 x16 with rfl | rfl | rfl
                                          · exact h46 rfl
                                          · exact h48 rfl
                                          · rcases f3 x26 with rfl | rfl | rfl
                                            · exact h2 rfl
                                            · rcases f3 x24 with rfl | rfl | rfl
                                              · exact h60 rfl
                                              · exact h61 rfl
                                              · exact h58 rfl
                                            · exact h47 rfl
                                        · exact h34 rfl
                                        · exact h44 rfl
                                      · exact h33 rfl
                                  · exact h13 rfl
                                  · exact h12 rfl
                              · exact h40 rfl
                            · exact h59 rfl
                      · exact h8 rfl
                    · exact h54 rfl
                    · rcases f3 x6 with rfl | rfl | rfl
                      · exact h23 rfl
                      · rcases f3 x5 with rfl | rfl | rfl
                        · rcases f3 x22 with rfl | rfl | rfl
                          · exact h21 rfl
                          · exact h29 rfl
                          · rcases f3 x30 with rfl | rfl | rfl
                            · exact h3 rfl
                            · rcases f3 x4 with rfl | rfl | rfl
                              · exact h16 rfl
                              · rcases f3 x13 with rfl | rfl | rfl
                                · rcases f3 x11 with rfl | rfl | rfl
                                  · exact h35 rfl
                                  · exact h37 rfl
                                  · rcases f3 x1 with rfl | rfl | rfl
                                    · rcases f3 x23 with rfl | rfl | rfl
                                      · rcases f3 x16 with rfl | rfl | rfl
                                        · exact h46 rfl
                                        · exact h48 rfl
                                        · rcases f3 x26 with rfl | rfl | rfl
                                          · exact h2 rfl
                                          · rcases f3 x24 with rfl | rfl | rfl
                                            · exact h60 rfl
                                            · exact h61 rfl
                                            · rcases f3 x21 with rfl | rfl | rfl
                                              · exact h42 rfl
                                              · rcases f3 x10 with rfl | rfl | rfl
                                                · exact h34 rfl
                                                · exact h33 rfl
                                                · rcases f3 x3 with rfl | rfl | rfl
                                                  · rcases f3 x9 with rfl | rfl | rfl
                                                    · exact h13 rfl
                                                    · exact h32 rfl
                                                    · exact h8 rfl
                                                  · exact h12 rfl
                                                  · exact h14 rfl
                                              · exact h58 rfl
                                          · exact h47 rfl
                                      · rcases f3 x15 with rfl | rfl | rfl
                                        · exact h39 rfl
                                        · exact h44 rfl
                                        · rcases f3 x3 with rfl | rfl | rfl
                                          · rcases f3 x10 with rfl | rfl | rfl
                                            · exact h14 rfl
                                            · exact h34 rfl
                                            · rcases f3 x21 with rfl | rfl | rfl
                                              · exact h42 rfl
                                              · rcases f3 x9 with rfl | rfl | rfl
                                                · exact h13 rfl
                                                · exact h32 rfl
                                                · exact h8 rfl
                                              · exact h33 rfl
                                          · exact h12 rfl
                                          · exact h15 rfl
                                      · exact h36 rfl
                                    · exact h4 rfl
                                    · exact h5 rfl
                                · exact h17 rfl
                                · exact h40 rfl
                              · exact h18 rfl
                            · exact h59 rfl
                        · exact h19 rfl
                        · exact h20 rfl
                      · exact h22 rfl
                  · exact h41 rfl
                  · exact h9 rfl
              · exact h50 rfl
            · exact h26 rfl
            · rcases f3 x20 with rfl | rfl | rfl
              · exact h57 rfl
              · rcases f3 x1 with rfl | rfl | rfl
                · rcases f3 x6 with rfl | rfl | rfl
                  · exact h4 rfl
                  · rcases f3 x5 with rfl | rfl | rfl
                    · rcases f3 x22 with rfl | rfl | rfl
                      · exact h21 rfl
                      · exact h29 rfl
                      · rcases f3 x30 with rfl | rfl | rfl
                        · exact h3 rfl
                        · rcases f3 x19 with rfl | rfl | rfl
                          · rcases f3 x29 with rfl | rfl | rfl
                            · exact h54 rfl
                            · rcases f3 x2 with rfl | rfl | rfl
                              · exact h11 rfl
                              · exact h10 rfl
                              · rcases f3 x14 with rfl | rfl | rfl
                                · rcases f3 x9 with rfl | rfl | rfl
                                  · exact h31 rfl
                                  · rcases f3 x21 with rfl | rfl | rfl
                                    · exact h42 rfl
                                    · exact h32 rfl
                                    · rcases f3 x13 with rfl | rfl | rfl
                                      · rcases f3 x11 with rfl | rfl | rfl
                                        · exact h35 rfl
                                        · exact h37 rfl
                                        · rcases f3 x23 with rfl | rfl | rfl
                                          · rcases f3 x16 with rfl | rfl | rfl
                                            · exact h46 rfl
                                            · exact h48 rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · exact h34 rfl
                                              · rcases f3 x26 with rfl | rfl | rfl
                                                · exact h2 rfl
                                                · rcases f3 x24 with rfl | rfl | rfl
                                                  · exact h60 rfl
                                                  · exact h61 rfl
                                                  · exact h58 rfl
                                                · exact h47 rfl
                                              · exact h33 rfl
                                          · rcases f3 x15 with rfl | rfl | rfl
                                            · exact h39 rfl
                                            · exact h44 rfl
                                            · rcases f3 x3 with rfl | rfl | rfl
                                              · rcases f3 x10 with rfl | rfl | rfl
                                                · exact h14 rfl
                                                · exact h34 rfl
                                                · exact h33 rfl
                                              · exact h13 rfl
                                              · exact h15 rfl
                                          · exact h36 rfl
                                      · rcases f3 x4 with rfl | rfl | rfl
                                        · exact h16 rfl
                                        · exact h17 rfl
                                        · rcases f3 x3 with rfl | rfl | rfl
                                          · rcases f3 x15 with rfl | rfl | rfl
                                            · exact h15 rfl
                                            · exact h39 rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · exact h14 rfl
                                              · rcases f3 x23 with rfl | rfl | rfl
                                                · rcases f3 x16 with rfl | rfl | rfl
                                                  · exact h46 rfl
                                                  · exact h48 rfl
                                                  · rcases f3 x26 with rfl | rfl | rfl
                                                    · exact h2 rfl
                                                    · rcases f3 x24 with rfl | rfl | rfl
                                                      · exact h60 rfl
                                                      · exact h61 rfl
                                                      · exact h58 rfl
                                                    · exact h47 rfl
                                                · exact h34 rfl
                                                · exact h44 rfl
                                              · exact h33 rfl
                                          · exact h13 rfl
                                          · exact h12 rfl
                                      · exact h40 rfl
                                  · exact h8 rfl
                                · exact h41 rfl
                                · exact h9 rfl
                            · exact h50 rfl
                          · exact h22 rfl
                          · rcases f3 x4 with rfl | rfl | rfl
                            · exact h16 rfl
                            · rcases f3 x13 with rfl | rfl | rfl
                              · rcases f3 x11 with rfl | rfl | rfl
                                · exact h35 rfl
                                · exact h37 rfl
                                · rcases f3 x23 with rfl | rfl | rfl
                                  · rcases f3 x16 with rfl | rfl | rfl
                                    · exact h46 rfl
                                    · exact h48 rfl
                                    · rcases f3 x26 with rfl | rfl | rfl
                                      · exact h2 rfl
                                      · rcases f3 x24 with rfl | rfl | rfl
                                        · exact h60 rfl
                                        · exact h61 rfl
                                        · rcases f3 x3 with rfl | rfl | rfl
                                          · rcases f3 x9 with rfl | rfl | rfl
                                            · exact h13 rfl
                                            · rcases f3 x21 with rfl | rfl | rfl
                                              · rcases f3 x2 with rfl | rfl | rfl
                                                · exact h11 rfl
                                                · exact h8 rfl
                                                · rcases f3 x14 with rfl | rfl | rfl
                                                  · exact h42 rfl
                                                  · exact h41 rfl
                                                  · exact h9 rfl
                                              · exact h32 rfl
                                              · exact h58 rfl
                                            · exact h31 rfl
                                          · exact h12 rfl
                                          · rcases f3 x15 with rfl | rfl | rfl
                                            · exact h39 rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · exact h34 rfl
                                              · rcases f3 x21 with rfl | rfl | rfl
                                                · rcases f3 x14 with rfl | rfl | rfl
                                                  · exact h42 rfl
                                                  · exact h41 rfl
                                                  · rcases f3 x2 with rfl | rfl | rfl
                                                    · exact h11 rfl
                                                    · rcases f3 x9 with rfl | rfl | rfl
                                                      · exact h32 rfl
                                                      · exact h8 rfl
                                                      · exact h13 rfl
                                                    · exact h9 rfl
                                                · exact h33 rfl
                                                · exact h58 rfl
                                              · exact h14 rfl
                                            · exact h15 rfl
                                      · exact h47 rfl
                                  · rcases f3 x15 with rfl | rfl | rfl
                                    · exact h39 rfl
                                    · exact h44 rfl
                                    · rcases f3 x3 with rfl | rfl | rfl
                                      · rcases f3 x9 with rfl | rfl | rfl
                                        · exact h13 rfl
                                        · rcases f3 x2 with rfl | rfl | rfl
                                          · exact h11 rfl
                                          · exact h8 rfl
                                          · rcases f3 x14 with rfl | rfl | rfl
                                            · rcases f3 x21 with rfl | rfl | rfl
                                              · exact h42 rfl
                                              · exact h32 rfl
                                              · rcases f3 x10 with rfl | rfl | rfl
                                                · exact h14 rfl
                                                · exact h34 rfl
                                                · exact h33 rfl
                                            · exact h41 rfl
                                            · exact h9 rfl
                                        · exact h31 rfl
                                      · exact h12 rfl
                                      · exact h15 rfl
                                  · exact h36 rfl
                              · exact h17 rfl
                              · exact h40 rfl
                            · exact h18 rfl
                        · exact h59 rfl
                    · exact h19 rfl
                    · exact h20 rfl
                  · exact h23 rfl
                · exact h7 rfl
                · exact h5 rfl
              · exact h55 rfl
          · exact h53 rfl
          · exact h51 rfl
      · exact h24 rfl
    · rcases f3 x27 with rfl | rfl | rfl
      · rcases f3 x7 with rfl | rfl | rfl
        · exact h27 rfl
        · rcases f3 x17 with rfl | rfl | rfl
          · rcases f3 x31 with rfl | rfl | rfl
            · exact h51 rfl
            · rcases f3 x20 with rfl | rfl | rfl
              · exact h56 rfl
              · exact h57 rfl
              · rcases f3 x25 with rfl | rfl | rfl
                · rcases f3 x28 with rfl | rfl | rfl
                  · exact h49 rfl
                  · rcases f3 x1 with rfl | rfl | rfl
                    · exact h6 rfl
                    · rcases f3 x6 with rfl | rfl | rfl
                      · exact h23 rfl
                      · exact h4 rfl
                      · rcases f3 x15 with rfl | rfl | rfl
                        · rcases f3 x23 with rfl | rfl | rfl
                          · exact h44 rfl
                          · rcases f3 x19 with rfl | rfl | rfl
                            · rcases f3 x13 with rfl | rfl | rfl
                              · exact h39 rfl
                              · rcases f3 x4 with rfl | rfl | rfl
                                · exact h18 rfl
                                · exact h17 rfl
                                · rcases f3 x3 with rfl | rfl | rfl
                                  · exact h15 rfl
                                  · rcases f3 x9 with rfl | rfl | rfl
                                    · exact h31 rfl
                                    · exact h13 rfl
                                    · rcases f3 x2 with rfl | rfl | rfl
                                      · rcases f3 x14 with rfl | rfl | rfl
                                        · exact h9 rfl
                                        · rcases f3 x26 with rfl | rfl | rfl
                                          · exact h2 rfl
                                          · exact h43 rfl
                                          · rcases f3 x21 with rfl | rfl | rfl
                                            · rcases f3 x24 with rfl | rfl | rfl
                                              · exact h58 rfl
                                              · exact h60 rfl
                                              · exact h61 rfl
                                            · exact h42 rfl
                                            · exact h32 rfl
                                        · exact h41 rfl
                                      · exact h11 rfl
                                      · exact h8 rfl
                                  · exact h12 rfl
                              · rcases f3 x22 with rfl | rfl | rfl
                                · rcases f3 x4 with rfl | rfl | rfl
                                  · exact h18 rfl
                                  · rcases f3 x5 with rfl | rfl | rfl
                                    · exact h21 rfl
                                    · exact h16 rfl
                                    · exact h19 rfl
                                  · exact h17 rfl
                                · exact h29 rfl
                                · exact h40 rfl
                            · rcases f3 x29 with rfl | rfl | rfl
                              · exact h50 rfl
                              · exact h54 rfl
                              · rcases f3 x2 with rfl | rfl | rfl
                                · rcases f3 x14 with rfl | rfl | rfl
                                  · exact h9 rfl
                                  · rcases f3 x26 with rfl | rfl | rfl
                                    · exact h2 rfl
                                    · exact h43 rfl
                                    · rcases f3 x9 with rfl | rfl | rfl
                                      · exact h8 rfl
                                      · exact h31 rfl
                                      · rcases f3 x3 with rfl | rfl | rfl
                                        · exact h15 rfl
                                        · rcases f3 x21 with rfl | rfl | rfl
                                          · rcases f3 x24 with rfl | rfl | rfl
                                            · exact h58 rfl
                                            · exact h60 rfl
                                            · exact h61 rfl
                                          · exact h42 rfl
                                          · exact h32 rfl
                                        · exact h13 rfl
                                  · exact h41 rfl
                                · exact h11 rfl
                                · exact h10 rfl
                            · exact h22 rfl
                          · rcases f3 x19 with rfl | rfl | rfl
                            · rcases f3 x13 with rfl | rfl | rfl
                              · exact h39 rfl
                              · rcases f3 x4 with rfl | rfl | rfl
                                · exact h18 rfl
                                · exact h17 rfl
                                · rcases f3 x3 with rfl | rfl | rfl
                                  · exact h15 rfl
                                  · rcases f3 x9 with rfl | rfl | rfl
                                    · exact h31 rfl
                                    · exact h13 rfl
                                    · rcases f3 x2 with rfl | rfl | rfl
                                      · rcases f3 x14 with rfl | rfl | rfl
                                        · exact h9 rfl
                                        · rcases f3 x26 with rfl | rfl | rfl
                                          · exact h2 rfl
                                          · exact h43 rfl
                                          · rcases f3 x21 with rfl | rfl | rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · exact h33 rfl
                                              · exact h14 rfl
                                              · exact h34 rfl
                                            · exact h42 rfl
                                            · exact h32 rfl
                                        · exact h41 rfl
                                      · exact h11 rfl
                                      · exact h8 rfl
                                  · exact h12 rfl
                              · rcases f3 x22 with rfl | rfl | rfl
                                · rcases f3 x4 with rfl | rfl | rfl
                                  · exact h18 rfl
                                  · rcases f3 x5 with rfl | rfl | rfl
                                    · exact h21 rfl
                                    · exact h16 rfl
                                    · exact h19 rfl
                                  · exact h17 rfl
                                · exact h29 rfl
                                · exact h40 rfl
                            · rcases f3 x29 with rfl | rfl | rfl
                              · exact h50 rfl
                              · exact h54 rfl
                              · rcases f3 x2 with rfl | rfl | rfl
                                · rcases f3 x14 with rfl | rfl | rfl
                                  · exact h9 rfl
                                  · rcases f3 x26 with rfl | rfl | rfl
                                    · exact h2 rfl
                                    · exact h43 rfl
                                    · rcases f3 x9 with rfl | rfl | rfl
                                      · exact h8 rfl
                                      · exact h31 rfl
                                      · rcases f3 x3 with rfl | rfl | rfl
                                        · exact h15 rfl
                                        · rcases f3 x21 with rfl | rfl | rfl
                                          · rcases f3 x10 with rfl | rfl | rfl
                                            · exact h33 rfl
                                            · exact h14 rfl
                                            · exact h34 rfl
                                          · exact h42 rfl
                                          · exact h32 rfl
                                        · exact h13 rfl
                                  · exact h41 rfl
                                · exact h11 rfl
                                · exact h10 rfl
                            · exact h22 rfl
                        · exact h45 rfl
                        · rcases f3 x23 with rfl | rfl | rfl
                          · rcases f3 x19 with rfl | rfl | rfl
                            · rcases f3 x13 with rfl | rfl | rfl
                              · rcases f3 x22 with rfl | rfl | rfl
                                · exact h40 rfl
                                · exact h29 rfl
                                · rcases f3 x30 with rfl | rfl | rfl
                                  · exact h3 rfl
                                  · rcases f3 x16 with rfl | rfl | rfl
                                    · exact h46 rfl
                                    · exact h48 rfl
                                    · rcases f3 x26 with rfl | rfl | rfl
                                      · exact h2 rfl
                                      · rcases f3 x14 with rfl | rfl | rfl
                                        · rcases f3 x2 with rfl | rfl | rfl
                                          · exact h9 rfl
                                          · exact h11 rfl
                                          · rcases f3 x9 with rfl | rfl | rfl
                                            · exact h31 rfl
                                            · rcases f3 x3 with rfl | rfl | rfl
                                              · rcases f3 x21 with rfl | rfl | rfl
                                                · exact h42 rfl
                                                · exact h32 rfl
                                                · rcases f3 x24 with rfl | rfl | rfl
                                                  · exact h60 rfl
                                                  · exact h61 rfl
                                                  · exact h58 rfl
                                              · exact h13 rfl
                                              · exact h15 rfl
                                            · exact h8 rfl
                                        · exact h43 rfl
                                        · exact h41 rfl
                                      · exact h47 rfl
                                  · exact h59 rfl
                              · rcases f3 x4 with rfl | rfl | rfl
                                · exact h18 rfl
                                · exact h17 rfl
                                · rcases f3 x11 with rfl | rfl | rfl
                                  · exact h36 rfl
                                  · exact h35 rfl
                                  · rcases f3 x30 with rfl | rfl | rfl
                                    · exact h3 rfl
                                    · rcases f3 x16 with rfl | rfl | rfl
                                      · exact h46 rfl
                                      · exact h48 rfl
                                      · rcases f3 x26 with rfl | rfl | rfl
                                        · exact h2 rfl
                                        · rcases f3 x14 with rfl | rfl | rfl
                                          · rcases f3 x2 with rfl | rfl | rfl
                                            · exact h9 rfl
                                            · exact h11 rfl
                                            · rcases f3 x9 with rfl | rfl | rfl
                                              · exact h31 rfl
                                              · rcases f3 x21 with rfl | rfl | rfl
                                                · exact h42 rfl
                                                · exact h32 rfl
                                                · rcases f3 x24 with rfl | rfl | rfl
                                                  · exact h60 rfl
                                                  · exact h61 rfl
                                                  · exact h58 rfl
                                              · exact h8 rfl
                                          · exact h43 rfl
                                          · exact h41 rfl
                                        · exact h47 rfl
                                    · exact h37 rfl
                              · exact h39 rfl
                            · rcases f3 x29 with rfl | rfl | rfl
                              · exact h50 rfl
                              · exact h54 rfl
                              · rcases f3 x2 with rfl | rfl | rfl
                                · rcases f3 x14 with rfl | rfl | rfl
                                  · exact h9 rfl
                                  · rcases f3 x26 with rfl | rfl | rfl
                                    · exact h2 rfl
                                    · exact h43 rfl
                                    · rcases f3 x9 with rfl | rfl | rfl
                                      · exact h8 rfl
                                      · exact h31 rfl
                                      · rcases f3 x21 with rfl | rfl | rfl
                                        · rcases f3 x16 with rfl | rfl | rfl
                                          · exact h46 rfl
                                          · rcases f3 x30 with rfl | rfl | rfl
                                            · exact h3 rfl
                                            · exact h48 rfl
                                            · rcases f3 x22 with rfl | rfl | rfl
                                              · rcases f3 x13 with rfl | rfl | rfl
                                                · exact h40 rfl
                                                · rcases f3 x11 with rfl | rfl | rfl
                                                  · exact h36 rfl
                                                  · exact h35 rfl
                                                  · exact h37 rfl
                                                · exact h39 rfl
                                              · exact h29 rfl
                                              · exact h59 rfl
                                          · exact h47 rfl
                                        · exact h42 rfl
                                        · exact h32 rfl
                                  · exact h41 rfl
                                · exact h11 rfl
                                · exact h10 rfl
                            · exact h22 rfl
                          · rcases f3 x19 with rfl | rfl | rfl
                            · rcases f3 x13 with rfl | rfl | rfl
                              · rcases f3 x22 with rfl | rfl | rfl
                                · exact h40 rfl
                                · exact h29 rfl
                                · rcases f3 x30 with rfl | rfl | rfl
                                  · exact h3 rfl
                                  · rcases f3 x11 with rfl | rfl | rfl
                                    · exact h35 rfl
                                    · exact h36 rfl
                                    · rcases f3 x14 with rfl | rfl | rfl
                                      · rcases f3 x2 with rfl | rfl | rfl
                                        · exact h9 rfl
                                        · exact h11 rfl
                                        · rcases f3 x9 with rfl | rfl | rfl
                                          · exact h31 rfl
                                          · rcases f3 x3 with rfl | rfl | rfl
                                            · rcases f3 x21 with rfl | rfl | rfl
                                              · exact h42 rfl
                                              · exact h32 rfl
                                              · rcases f3 x10 with rfl | rfl | rfl
                                                · exact h14 rfl
                                                · exact h34 rfl
                                                · exact h33 rfl
                                            · exact h13 rfl
                                            · exact h15 rfl
                                          · exact h8 rfl
                                      · rcases f3 x26 with rfl | rfl | rfl
                                        · exact h2 rfl
                                        · exact h43 rfl
                                        · rcases f3 x24 with rfl | rfl | rfl
                                          · rcases f3 x21 with rfl | rfl | rfl
                                            · exact h58 rfl
                                            · exact h42 rfl
                                            · rcases f3 x9 with rfl | rfl | rfl
                                              · exact h31 rfl
                                              · rcases f3 x3 with rfl | rfl | rfl
                                                · rcases f3 x10 with rfl | rfl | rfl
                                                  · exact h14 rfl
                                                  · exact h34 rfl
                                                  · exact h33 rfl
                                                · exact h13 rfl
                                                · exact h15 rfl
                                              · exact h32 rfl
                                          · exact h60 rfl
                                          · exact h61 rfl
                                      · exact h41 rfl
                                  · exact h59 rfl
                              · rcases f3 x4 with rfl | rfl | rfl
                                · exact h18 rfl
                                · exact h17 rfl
                                · rcases f3 x14 with rfl | rfl | rfl
                                  · rcases f3 x2 with rfl | rfl | rfl
                                    · exact h9 rfl
                                    · exact h11 rfl
                                    · rcases f3 x9 with rfl | rfl | rfl
                                      · exact h31 rfl
                                      · rcases f3 x21 with rfl | rfl | rfl
                                        · exact h42 rfl
                                        · exact h32 rfl
                                        · rcases f3 x10 with rfl | rfl | rfl
                                          · rcases f3 x3 with rfl | rfl | rfl
                                            · exact h14 rfl
                                            · exact h13 rfl
                                            · exact h12 rfl
                                          · exact h34 rfl
                                          · exact h33 rfl
                                      · exact h8 rfl
                                  · rcases f3 x26 with rfl | rfl | rfl
                                    · exact h2 rfl
                                    · exact h43 rfl
                                    · rcases f3 x16 with rfl | rfl | rfl
                                      · rcases f3 x24 with rfl | rfl | rfl
                                        · rcases f3 x21 with rfl | rfl | rfl
                                          · exact h58 rfl
                                          · exact h42 rfl
                                          · rcases f3 x9 with rfl | rfl | rfl
                                            · exact h31 rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · rcases f3 x3 with rfl | rfl | rfl
                                                · exact h14 rfl
                                                · exact h13 rfl
                                                · exact h12 rfl
                                              · exact h34 rfl
                                              · exact h33 rfl
                                            · exact h32 rfl
                                        · exact h60 rfl
                                        · exact h61 rfl
                                      · exact h46 rfl
                                      · exact h47 rfl
                                  · exact h41 rfl
                              · exact h39 rfl
                            · rcases f3 x29 with rfl | rfl | rfl
                              · exact h50 rfl
                              · exact h54 rfl
                              · rcases f3 x2 with rfl | rfl | rfl
                                · rcases f3 x14 with rfl | rfl | rfl
                                  · exact h9 rfl
                                  · rcases f3 x26 with rfl | rfl | rfl
                                    · exact h2 rfl
                                    · exact h43 rfl
                                    · rcases f3 x9 with rfl | rfl | rfl
                                      · exact h8 rfl
                                      · exact h31 rfl
                                      · rcases f3 x21 with rfl | rfl | rfl
                                        · rcases f3 x24 with rfl | rfl | rfl
                                          · exact h58 rfl
                                          · exact h60 rfl
                                          · exact h61 rfl
                                        · exact h42 rfl
                                        · exact h32 rfl
                                  · exact h41 rfl
                                · exact h11 rfl
                                · exact h10 rfl
                            · exact h22 rfl
                          · exact h44 rfl
                    · exact h5 rfl
                  · exact h38 rfl
                · exact h26 rfl
                · exact h55 rfl
            · exact h53 rfl
          · exact h25 rfl
          · rcases f3 x25 with rfl | rfl | rfl
            · rcases f3 x29 with rfl | rfl | rfl
              · exact h62 rfl
              · rcases f3 x19 with rfl | rfl | rfl
                · rcases f3 x14 with rfl | rfl | rfl
                  · rcases f3 x2 with rfl | rfl | rfl
                    · exact h9 rfl
                    · exact h10 rfl
                    · rcases f3 x9 with rfl | rfl | rfl
                      · exact h31 rfl
                      · rcases f3 x21 with rfl | rfl | rfl
                        · exact h42 rfl
                        · exact h32 rfl
                        · rcases f3 x22 with rfl | rfl | rfl
                          · rcases f3 x5 with rfl | rfl | rfl
                            · exact h21 rfl
                            · rcases f3 x4 with rfl | rfl | rfl
                              · exact h18 rfl
                              · exact h16 rfl
                              · rcases f3 x13 with rfl | rfl | rfl
                                · exact h40 rfl
                                · rcases f3 x3 with rfl | rfl | rfl
                                  · rcases f3 x15 with rfl | rfl | rfl
                                    · exact h15 rfl
                                    · exact h39 rfl
                                    · rcases f3 x10 with rfl | rfl | rfl
                                      · exact h14 rfl
                                      · rcases f3 x23 with rfl | rfl | rfl
                                        · rcases f3 x11 with rfl | rfl | rfl
                                          · exact h36 rfl
                                          · exact h35 rfl
                                          · rcases f3 x30 with rfl | rfl | rfl
                                            · exact h3 rfl
                                            · rcases f3 x16 with rfl | rfl | rfl
                                              · exact h46 rfl
                                              · exact h48 rfl
                                              · rcases f3 x26 with rfl | rfl | rfl
                                                · exact h2 rfl
                                                · rcases f3 x24 with rfl | rfl | rfl
                                                  · exact h60 rfl
                                                  · exact h61 rfl
                                                  · exact h58 rfl
                                                · exact h47 rfl
                                            · exact h37 rfl
                                        · exact h34 rfl
                                        · exact h44 rfl
                                      · exact h33 rfl
                                  · exact h13 rfl
                                  · exact h12 rfl
                                · exact h17 rfl
                            · exact h20 rfl
                          · exact h29 rfl
                          · rcases f3 x30 with rfl | rfl | rfl
                            · exact h3 rfl
                            · rcases f3 x13 with rfl | rfl | rfl
                              · rcases f3 x11 with rfl | rfl | rfl
                                · exact h35 rfl
                                · exact h37 rfl
                                · rcases f3 x23 with rfl | rfl | rfl
                                  · rcases f3 x16 with rfl | rfl | rfl
                                    · exact h46 rfl
                                    · exact h48 rfl
                                    · rcases f3 x10 with rfl | rfl | rfl
                                      · exact h34 rfl
                                      · rcases f3 x26 with rfl | rfl | rfl
                                        · exact h2 rfl
                                        · rcases f3 x24 with rfl | rfl | rfl
                                          · exact h60 rfl
                                          · exact h61 rfl
                                          · exact h58 rfl
                                        · exact h47 rfl
                                      · exact h33 rfl
                                  · rcases f3 x15 with rfl | rfl | rfl
                                    · exact h39 rfl
                                    · exact h44 rfl
                                    · rcases f3 x3 with rfl | rfl | rfl
                                      · rcases f3 x10 with rfl | rfl | rfl
                                        · exact h14 rfl
                                        · exact h34 rfl
                                        · exact h33 rfl
                                      · exact h13 rfl
                                      · exact h15 rfl
                                  · exact h36 rfl
                              · rcases f3 x4 with rfl | rfl | rfl
                                · exact h18 rfl
                                · exact h17 rfl
                                · rcases f3 x3 with rfl | rfl | rfl
                                  · rcases f3 x15 with rfl | rfl | rfl
                                    · exact h15 rfl
                                    · exact h39 rfl
                                    · rcases f3 x10 with rfl | rfl | rfl
                                      · exact h14 rfl
                                      · rcases f3 x23 with rfl | rfl | rfl
                                        · rcases f3 x16 with rfl | rfl | rfl
                                          · exact h46 rfl
                                          · exact h48 rfl
                                          · rcases f3 x26 with rfl | rfl | rfl
                                            · exact h2 rfl
                                            · rcases f3 x24 with rfl | rfl | rfl
                                              · exact h60 rfl
                                              · exact h61 rfl
                                              · exact h58 rfl
                                            · exact h47 rfl
                                        · exact h34 rfl
                                        · exact h44 rfl
                                      · exact h33 rfl
                                  · exact h13 rfl
                                  · exact h12 rfl
                              · exact h40 rfl
                            · exact h59 rfl
                      · exact h8 rfl
                  · rcases f3 x26 with rfl | rfl | rfl
                    · exact h2 rfl
                    · exact h43 rfl
                    · rcases f3 x22 with rfl | rfl | rfl
                      · rcases f3 x5 with rfl | rfl | rfl
                        · exact h21 rfl
                        · rcases f3 x4 with rfl | rfl | rfl
                          · exact h18 rfl
                          · exact h16 rfl
                          · rcases f3 x13 with rfl | rfl | rfl
                            · exact h40 rfl
                            · rcases f3 x6 with rfl | rfl | rfl
                              · exact h22 rfl
                              · exact h19 rfl
                              · rcases f3 x15 with rfl | rfl | rfl
                                · rcases f3 x3 with rfl | rfl | rfl
                                  · exact h15 rfl
                                  · rcases f3 x9 with rfl | rfl | rfl
                                    · exact h31 rfl
                                    · exact h13 rfl
                                    · rcases f3 x21 with rfl | rfl | rfl
                                      · rcases f3 x10 with rfl | rfl | rfl
                                        · exact h33 rfl
                                        · exact h14 rfl
                                        · rcases f3 x23 with rfl | rfl | rfl
                                          · exact h44 rfl
                                          · rcases f3 x24 with rfl | rfl | rfl
                                            · exact h58 rfl
                                            · exact h60 rfl
                                            · exact h61 rfl
                                          · exact h34 rfl
                                      · exact h42 rfl
                                      · exact h32 rfl
                                  · exact h12 rfl
                                · exact h39 rfl
                                · rcases f3 x23 with rfl | rfl | rfl
                                  · rcases f3 x16 with rfl | rfl | rfl
                                    · exact h46 rfl
                                    · rcases f3 x11 with rfl | rfl | rfl
                                      · exact h36 rfl
                                      · exact h35 rfl
                                      · rcases f3 x30 with rfl | rfl | rfl
                                        · exact h3 rfl
                                        · exact h48 rfl
                                        · exact h37 rfl
                                    · exact h47 rfl
                                  · rcases f3 x16 with rfl | rfl | rfl
                                    · rcases f3 x24 with rfl | rfl | rfl
                                      · rcases f3 x21 with rfl | rfl | rfl
                                        · exact h58 rfl
                                        · exact h42 rfl
                                        · rcases f3 x9 with rfl | rfl | rfl
                                          · exact h31 rfl
                                          · rcases f3 x10 with rfl | rfl | rfl
                                            · rcases f3 x3 with rfl | rfl | rfl
                                              · exact h14 rfl
                                              · exact h13 rfl
                                              · exact h12 rfl
                                            · exact h34 rfl
                                            · exact h33 rfl
                                          · exact h32 rfl
                                      · exact h60 rfl
                                      · exact h61 rfl
                                    · exact h46 rfl
                                    · exact h47 rfl
                                  · exact h44 rfl
                            · exact h17 rfl
                        · exact h20 rfl
                      · exact h29 rfl
                      · rcases f3 x30 with rfl | rfl | rfl
                        · exact h3 rfl
                        · rcases f3 x16 with rfl | rfl | rfl
                          · rcases f3 x23 with rfl | rfl | rfl
                            · exact h46 rfl
                            · rcases f3 x24 with rfl | rfl | rfl
                              · rcases f3 x21 with rfl | rfl | rfl
                                · exact h58 rfl
                                · exact h42 rfl
                                · rcases f3 x9 with rfl | rfl | rfl
                                  · exact h31 rfl
                                  · rcases f3 x10 with rfl | rfl | rfl
                                    · rcases f3 x3 with rfl | rfl | rfl
                                      · exact h14 rfl
                                      · exact h13 rfl
                                      · rcases f3 x15 with rfl | rfl | rfl
                                        · rcases f3 x13 with rfl | rfl | rfl
                                          · exact h39 rfl
                                          · rcases f3 x4 with rfl | rfl | rfl
                                            · exact h18 rfl
                                            · exact h17 rfl
                                            · exact h12 rfl
                                          · exact h40 rfl
                                        · exact h44 rfl
                                        · exact h15 rfl
                                    · exact h34 rfl
                                    · exact h33 rfl
                                  · exact h32 rfl
                              · exact h60 rfl
                              · exact h61 rfl
                            · rcases f3 x11 with rfl | rfl | rfl
                              · rcases f3 x13 with rfl | rfl | rfl
                                · exact h35 rfl
                                · rcases f3 x15 with rfl | rfl | rfl
                                  · rcases f3 x4 with rfl | rfl | rfl
                                    · exact h18 rfl
                                    · exact h17 rfl
                                    · rcases f3 x3 with rfl | rfl | rfl
                                      · exact h15 rfl
                                      · rcases f3 x9 with rfl | rfl | rfl
                                        · exact h31 rfl
                                        · exact h13 rfl
                                        · rcases f3 x21 with rfl | rfl | rfl
                                          · rcases f3 x10 with rfl | rfl | rfl
                                            · exact h33 rfl
                                            · exact h14 rfl
                                            · exact h34 rfl
                                          · exact h42 rfl
                                          · exact h32 rfl
                                      · exact h12 rfl
                                  · exact h39 rfl
                                  · exact h44 rfl
                                · exact h40 rfl
                              · exact h37 rfl
                              · exact h36 rfl
                          · exact h48 rfl
                          · exact h47 rfl
                        · exact h59 rfl
                  · exact h41 rfl
                · exact h54 rfl
                · rcases f3 x6 with rfl | rfl | rfl
                  · exact h23 rfl
                  · rcases f3 x5 with rfl | rfl | rfl
                    · rcases f3 x22 with rfl | rfl | rfl
                      · exact h21 rfl
                      · exact h29 rfl
                      · rcases f3 x30 with rfl | rfl | rfl
                        · exact h3 rfl
                        · rcases f3 x4 with rfl | rfl | rfl
                          · exact h16 rfl
                          · rcases f3 x13 with rfl | rfl | rfl
                            · rcases f3 x11 with rfl | rfl | rfl
                              · exact h35 rfl
                              · exact h37 rfl
                              · rcases f3 x1 with rfl | rfl | rfl
                                · rcases f3 x23 with rfl | rfl | rfl
                                  · rcases f3 x16 with rfl | rfl | rfl
                                    · exact h46 rfl
                                    · exact h48 rfl
                                    · rcases f3 x26 with rfl | rfl | rfl
                                      · exact h2 rfl
                                      · rcases f3 x14 with rfl | rfl | rfl
                                        · rcases f3 x2 with rfl | rfl | rfl
                                          · exact h9 rfl
                                          · exact h10 rfl
                                          · rcases f3 x24 with rfl | rfl | rfl
                                            · exact h60 rfl
                                            · exact h61 rfl
                                            · rcases f3 x21 with rfl | rfl | rfl
                                              · exact h42 rfl
                                              · rcases f3 x10 with rfl | rfl | rfl
                                                · exact h34 rfl
                                                · exact h33 rfl
                                                · rcases f3 x3 with rfl | rfl | rfl
                                                  · rcases f3 x9 with rfl | rfl | rfl
                                                    · exact h13 rfl
                                                    · exact h32 rfl
                                                    · exact h8 rfl
                                                  · exact h12 rfl
                                                  · exact h14 rfl
                                              · exact h58 rfl
                                        · exact h43 rfl
                                        · exact h41 rfl
                                      · exact h47 rfl
                                  · rcases f3 x15 with rfl | rfl | rfl
                                    · exact h39 rfl
                                    · exact h44 rfl
                                    · rcases f3 x3 with rfl | rfl | rfl
                                      · rcases f3 x9 with rfl | rfl | rfl
                                        · exact h13 rfl
                                        · rcases f3 x10 with rfl | rfl | rfl
                                          · exact h14 rfl
                                          · exact h34 rfl
                                          · rcases f3 x21 with rfl | rfl | rfl
                                            · rcases f3 x14 with rfl | rfl | rfl
                                              · exact h42 rfl
                                              · rcases f3 x26 with rfl | rfl | rfl
                                                · exact h2 rfl
                                                · exact h43 rfl
                                                · rcases f3 x24 with rfl | rfl | rfl
                                                  · exact h58 rfl
                                                  · exact h60 rfl
                                                  · exact h61 rfl
                                              · exact h41 rfl
                                            · exact h32 rfl
                                            · exact h33 rfl
                                        · exact h31 rfl
                                      · exact h12 rfl
                                      · exact h15 rfl
                                  · exact h36 rfl
                                · exact h4 rfl
                                · exact h5 rfl
                            · exact h17 rfl
                            · exact h40 rfl
                          · exact h18 rfl
                        · exact h59 rfl
                    · exact h19 rfl
                    · exact h20 rfl
                  · exact h22 rfl
              · exact h50 rfl
            · exact h26 rfl
            · rcases f3 x20 with rfl | rfl | rfl
              · exact h56 rfl
              · rcases f3 x31 with rfl | rfl | rfl
                · rcases f3 x1 with rfl | rfl | rfl
                  · rcases f3 x6 with rfl | rfl | rfl
                    · exact h4 rfl
                    · rcases f3 x5 with rfl | rfl | rfl
                      · rcases f3 x22 with rfl | rfl | rfl
                        · exact h21 rfl
                        · exact h29 rfl
                        · rcases f3 x30 with rfl | rfl | rfl
                          · exact h3 rfl
                          · rcases f3 x19 with rfl | rfl | rfl
                            · rcases f3 x29 with rfl | rfl | rfl
                              · exact h54 rfl
                              · rcases f3 x2 with rfl | rfl | rfl
                                · exact h11 rfl
                                · exact h10 rfl
                                · rcases f3 x9 with rfl | rfl | rfl
                                  · exact h31 rfl
                                  · rcases f3 x13 with rfl | rfl | rfl
                                    · rcases f3 x11 with rfl | rfl | rfl
                                      · exact h35 rfl
                                      · exact h37 rfl
                                      · rcases f3 x23 with rfl | rfl | rfl
                                        · rcases f3 x16 with rfl | rfl | rfl
                                          · exact h46 rfl
                                          · exact h48 rfl
                                          · rcases f3 x26 with rfl | rfl | rfl
                                            · exact h2 rfl
                                            · rcases f3 x14 with rfl | rfl | rfl
                                              · rcases f3 x21 with rfl | rfl | rfl
                                                · exact h42 rfl
                                                · exact h32 rfl
                                                · rcases f3 x24 with rfl | rfl | rfl
                                                  · exact h60 rfl
                                                  · exact h61 rfl
                                                  · exact h58 rfl
                                              · exact h43 rfl
                                              · exact h9 rfl
                                            · exact h47 rfl
                                        · rcases f3 x15 with rfl | rfl | rfl
                                          · exact h39 rfl
                                          · exact h44 rfl
                                          · rcases f3 x3 with rfl | rfl | rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · exact h14 rfl
                                              · exact h34 rfl
                                              · rcases f3 x21 with rfl | rfl | rfl
                                                · rcases f3 x14 with rfl | rfl | rfl
                                                  · exact h42 rfl
                                                  · rcases f3 x26 with rfl | rfl | rfl
                                                    · exact h2 rfl
                                                    · exact h43 rfl
                                                    · rcases f3 x24 with rfl | rfl | rfl
                                                      · exact h58 rfl
                                                      · exact h60 rfl
                                                      · exact h61 rfl
                                                  · exact h9 rfl
                                                · exact h32 rfl
                                                · exact h33 rfl
                                            · exact h13 rfl
                                            · exact h15 rfl
                                        · exact h36 rfl
                                    · rcases f3 x4 with rfl | rfl | rfl
                                      · exact h16 rfl
                                      · exact h17 rfl
                                      · rcases f3 x3 with rfl | rfl | rfl
                                        · rcases f3 x15 with rfl | rfl | rfl
                                          · exact h15 rfl
                                          · exact h39 rfl
                                          · rcases f3 x23 with rfl | rfl | rfl
                                            · rcases f3 x16 with rfl | rfl | rfl
                                              · exact h46 rfl
                                              · exact h48 rfl
                                              · rcases f3 x26 with rfl | rfl | rfl
                                                · exact h2 rfl
                                                · rcases f3 x14 with rfl | rfl | rfl
                                                  · rcases f3 x21 with rfl | rfl | rfl
                                                    · exact h42 rfl
                                                    · exact h32 rfl
                                                    · rcases f3 x24 with rfl | rfl | rfl
                                                      · exact h60 rfl
                                                      · exact h61 rfl
                                                      · exact h58 rfl
                                                  · exact h43 rfl
                                                  · exact h9 rfl
                                                · exact h47 rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · exact h14 rfl
                                              · exact h34 rfl
                                              · rcases f3 x21 with rfl | rfl | rfl
                                                · rcases f3 x14 with rfl | rfl | rfl
                                                  · exact h42 rfl
                                                  · rcases f3 x26 with rfl | rfl | rfl
                                                    · exact h2 rfl
                                                    · exact h43 rfl
                                                    · rcases f3 x24 with rfl | rfl | rfl
                                                      · exact h58 rfl
                                                      · exact h60 rfl
                                                      · exact h61 rfl
                                                  · exact h9 rfl
                                                · exact h32 rfl
                                                · exact h33 rfl
                                            · exact h44 rfl
                                        · exact h13 rfl
                                        · exact h12 rfl
                                    · exact h40 rfl
                                  · exact h8 rfl
                              · exact h50 rfl
                            · exact h22 rfl
                            · rcases f3 x4 with rfl | rfl | rfl
                              · exact h16 rfl
                              · rcases f3 x13 with rfl | rfl | rfl
                                · rcases f3 x11 with rfl | rfl | rfl
                                  · exact h35 rfl
                                  · exact h37 rfl
                                  · rcases f3 x23 with rfl | rfl | rfl
                                    · rcases f3 x16 with rfl | rfl | rfl
                                      · exact h46 rfl
                                      · exact h48 rfl
                                      · rcases f3 x26 with rfl | rfl | rfl
                                        · exact h2 rfl
                                        · rcases f3 x14 with rfl | rfl | rfl
                                          · rcases f3 x24 with rfl | rfl | rfl
                                            · exact h60 rfl
                                            · exact h61 rfl
                                            · rcases f3 x21 with rfl | rfl | rfl
                                              · exact h42 rfl
                                              · rcases f3 x9 with rfl | rfl | rfl
                                                · rcases f3 x3 with rfl | rfl | rfl
                                                  · exact h13 rfl
                                                  · exact h12 rfl
                                                  · rcases f3 x10 with rfl | rfl | rfl
                                                    · exact h34 rfl
                                                    · exact h33 rfl
                                                    · exact h14 rfl
                                                · exact h32 rfl
                                                · exact h31 rfl
                                              · exact h58 rfl
                                          · exact h43 rfl
                                          · exact h41 rfl
                                        · exact h47 rfl
                                    · rcases f3 x15 with rfl | rfl | rfl
                                      · exact h39 rfl
                                      · exact h44 rfl
                                      · rcases f3 x3 with rfl | rfl | rfl
                                        · rcases f3 x9 with rfl | rfl | rfl
                                          · exact h13 rfl
                                          · rcases f3 x2 with rfl | rfl | rfl
                                            · exact h11 rfl
                                            · exact h8 rfl
                                            · rcases f3 x10 with rfl | rfl | rfl
                                              · exact h14 rfl
                                              · exact h34 rfl
                                              · rcases f3 x21 with rfl | rfl | rfl
                                                · rcases f3 x14 with rfl | rfl | rfl
                                                  · exact h42 rfl
                                                  · rcases f3 x26 with rfl | rfl | rfl
                                                    · exact h2 rfl
                                                    · exact h43 rfl
                                                    · rcases f3 x24 with rfl | rfl | rfl
                                                      · exact h58 rfl
                                                      · exact h60 rfl
                                                      · exact h61 rfl
                                                  · exact h9 rfl
                                                · exact h32 rfl
                                                · exact h33 rfl
                                          · exact h31 rfl
                                        · exact h12 rfl
                                        · exact h15 rfl
                                    · exact h36 rfl
                                · exact h17 rfl
                                · exact h40 rfl
                              · exact h18 rfl
                          · exact h59 rfl
                      · exact h19 rfl
                      · exact h20 rfl
                    · exact h23 rfl
                  · exact h7 rfl
                  · exact h5 rfl
                · exact h57 rfl
                · exact h51 rfl
              · exact h55 rfl
        · exact h24 rfl
      · exact h30 rfl
      · exact h52 rfl

theorem perm : ∀ a b : Fin 3, a ≠ b → ∃ s : Fin 3 → Fin 3, (∀ x y, s x = s y → x = y) ∧ s a = 0 ∧ s b = 1 := by decide

end PEqualNP.Outside.L_lib_27381_aux

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_27381 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 8), (0, 18), (0, 26), (0, 30), (1, 6), (1, 12), (1, 17), (1, 20), (2, 9), (2, 14), (2, 29), (2, 31), (3, 4), (3, 9), (3, 10), (3, 15), (4, 5), (4, 13), (4, 19), (5, 6), (5, 12), (5, 22), (6, 19), (6, 25), (7, 12), (7, 17), (7, 25), (7, 27), (8, 12), (8, 22), (8, 27), (9, 19), (9, 21), (10, 21), (10, 23), (11, 13), (11, 23), (11, 30), (12, 28), (13, 15), (13, 22), (14, 18), (14, 21), (14, 26), (15, 23), (15, 28), (16, 23), (16, 26), (16, 30), (17, 28), (17, 29), (17, 31), (18, 27), (18, 31), (19, 29), (20, 25), (20, 27), (20, 31), (21, 24), (22, 30), (23, 24), (24, 26), (25, 29)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, h⟩
  subst hE
  obtain ⟨s, hs, s0, s8⟩ := PEqualNP.Outside.L_lib_27381_aux.perm _ _ (h (0, 8) (by simp))
  exact PEqualNP.Outside.L_lib_27381_aux.core (s (col 0)) (s (col 1)) (s (col 2)) (s (col 3)) (s (col 4)) (s (col 5)) (s (col 6)) (s (col 7)) (s (col 8)) (s (col 9)) (s (col 10)) (s (col 11)) (s (col 12)) (s (col 13)) (s (col 14)) (s (col 15)) (s (col 16)) (s (col 17)) (s (col 18)) (s (col 19)) (s (col 20)) (s (col 21)) (s (col 22)) (s (col 23)) (s (col 24)) (s (col 25)) (s (col 26)) (s (col 27)) (s (col 28)) (s (col 29)) (s (col 30)) (s (col 31)) (fun q => h (0, 8) (by simp) (hs _ _ q)) (fun q => h (0, 18) (by simp) (hs _ _ q)) (fun q => h (0, 26) (by simp) (hs _ _ q)) (fun q => h (0, 30) (by simp) (hs _ _ q)) (fun q => h (1, 6) (by simp) (hs _ _ q)) (fun q => h (1, 12) (by simp) (hs _ _ q)) (fun q => h (1, 17) (by simp) (hs _ _ q)) (fun q => h (1, 20) (by simp) (hs _ _ q)) (fun q => h (2, 9) (by simp) (hs _ _ q)) (fun q => h (2, 14) (by simp) (hs _ _ q)) (fun q => h (2, 29) (by simp) (hs _ _ q)) (fun q => h (2, 31) (by simp) (hs _ _ q)) (fun q => h (3, 4) (by simp) (hs _ _ q)) (fun q => h (3, 9) (by simp) (hs _ _ q)) (fun q => h (3, 10) (by simp) (hs _ _ q)) (fun q => h (3, 15) (by simp) (hs _ _ q)) (fun q => h (4, 5) (by simp) (hs _ _ q)) (fun q => h (4, 13) (by simp) (hs _ _ q)) (fun q => h (4, 19) (by simp) (hs _ _ q)) (fun q => h (5, 6) (by simp) (hs _ _ q)) (fun q => h (5, 12) (by simp) (hs _ _ q)) (fun q => h (5, 22) (by simp) (hs _ _ q)) (fun q => h (6, 19) (by simp) (hs _ _ q)) (fun q => h (6, 25) (by simp) (hs _ _ q)) (fun q => h (7, 12) (by simp) (hs _ _ q)) (fun q => h (7, 17) (by simp) (hs _ _ q)) (fun q => h (7, 25) (by simp) (hs _ _ q)) (fun q => h (7, 27) (by simp) (hs _ _ q)) (fun q => h (8, 12) (by simp) (hs _ _ q)) (fun q => h (8, 22) (by simp) (hs _ _ q)) (fun q => h (8, 27) (by simp) (hs _ _ q)) (fun q => h (9, 19) (by simp) (hs _ _ q)) (fun q => h (9, 21) (by simp) (hs _ _ q)) (fun q => h (10, 21) (by simp) (hs _ _ q)) (fun q => h (10, 23) (by simp) (hs _ _ q)) (fun q => h (11, 13) (by simp) (hs _ _ q)) (fun q => h (11, 23) (by simp) (hs _ _ q)) (fun q => h (11, 30) (by simp) (hs _ _ q)) (fun q => h (12, 28) (by simp) (hs _ _ q)) (fun q => h (13, 15) (by simp) (hs _ _ q)) (fun q => h (13, 22) (by simp) (hs _ _ q)) (fun q => h (14, 18) (by simp) (hs _ _ q)) (fun q => h (14, 21) (by simp) (hs _ _ q)) (fun q => h (14, 26) (by simp) (hs _ _ q)) (fun q => h (15, 23) (by simp) (hs _ _ q)) (fun q => h (15, 28) (by simp) (hs _ _ q)) (fun q => h (16, 23) (by simp) (hs _ _ q)) (fun q => h (16, 26) (by simp) (hs _ _ q)) (fun q => h (16, 30) (by simp) (hs _ _ q)) (fun q => h (17, 28) (by simp) (hs _ _ q)) (fun q => h (17, 29) (by simp) (hs _ _ q)) (fun q => h (17, 31) (by simp) (hs _ _ q)) (fun q => h (18, 27) (by simp) (hs _ _ q)) (fun q => h (18, 31) (by simp) (hs _ _ q)) (fun q => h (19, 29) (by simp) (hs _ _ q)) (fun q => h (20, 25) (by simp) (hs _ _ q)) (fun q => h (20, 27) (by simp) (hs _ _ q)) (fun q => h (20, 31) (by simp) (hs _ _ q)) (fun q => h (21, 24) (by simp) (hs _ _ q)) (fun q => h (22, 30) (by simp) (hs _ _ q)) (fun q => h (23, 24) (by simp) (hs _ _ q)) (fun q => h (24, 26) (by simp) (hs _ _ q)) (fun q => h (25, 29) (by simp) (hs _ _ q)) s0 s8
