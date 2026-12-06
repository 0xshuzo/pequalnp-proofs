import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27207

theorem fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

end PEqualNP.Outside.L_lib_27207

theorem PEqualNP.Outside.L_lib_27207 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 12), (0, 13), (1, 5), (1, 6), (1, 9), (1, 10), (1, 15), (1, 16), (2, 3), (2, 8), (2, 19), (3, 4), (3, 18), (4, 10), (4, 19), (5, 12), (5, 17), (6, 7), (6, 14), (7, 10), (7, 12), (7, 13), (8, 10), (8, 18), (8, 19), (9, 11), (9, 20), (10, 18), (11, 14), (11, 16), (11, 17), (12, 20), (13, 14), (13, 16), (14, 15), (15, 17), (17, 20), (19, 20)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, h⟩
  subst hE
  have e0 : col 0 ≠ col 1 := h (0, 1) (by simp)
  have e1 : col 0 ≠ col 12 := h (0, 12) (by simp)
  have e2 : col 0 ≠ col 13 := h (0, 13) (by simp)
  have e3 : col 1 ≠ col 5 := h (1, 5) (by simp)
  have e4 : col 1 ≠ col 6 := h (1, 6) (by simp)
  have e5 : col 1 ≠ col 9 := h (1, 9) (by simp)
  have e6 : col 1 ≠ col 10 := h (1, 10) (by simp)
  have e7 : col 1 ≠ col 15 := h (1, 15) (by simp)
  have e8 : col 1 ≠ col 16 := h (1, 16) (by simp)
  have e9 : col 2 ≠ col 3 := h (2, 3) (by simp)
  have e10 : col 2 ≠ col 8 := h (2, 8) (by simp)
  have e11 : col 2 ≠ col 19 := h (2, 19) (by simp)
  have e12 : col 3 ≠ col 4 := h (3, 4) (by simp)
  have e13 : col 3 ≠ col 18 := h (3, 18) (by simp)
  have e14 : col 4 ≠ col 10 := h (4, 10) (by simp)
  have e15 : col 4 ≠ col 19 := h (4, 19) (by simp)
  have e16 : col 5 ≠ col 12 := h (5, 12) (by simp)
  have e17 : col 5 ≠ col 17 := h (5, 17) (by simp)
  have e18 : col 6 ≠ col 7 := h (6, 7) (by simp)
  have e19 : col 6 ≠ col 14 := h (6, 14) (by simp)
  have e20 : col 7 ≠ col 10 := h (7, 10) (by simp)
  have e21 : col 7 ≠ col 12 := h (7, 12) (by simp)
  have e22 : col 7 ≠ col 13 := h (7, 13) (by simp)
  have e23 : col 8 ≠ col 10 := h (8, 10) (by simp)
  have e24 : col 8 ≠ col 18 := h (8, 18) (by simp)
  have e25 : col 8 ≠ col 19 := h (8, 19) (by simp)
  have e26 : col 9 ≠ col 11 := h (9, 11) (by simp)
  have e27 : col 9 ≠ col 20 := h (9, 20) (by simp)
  have e28 : col 10 ≠ col 18 := h (10, 18) (by simp)
  have e29 : col 11 ≠ col 14 := h (11, 14) (by simp)
  have e30 : col 11 ≠ col 16 := h (11, 16) (by simp)
  have e31 : col 11 ≠ col 17 := h (11, 17) (by simp)
  have e32 : col 12 ≠ col 20 := h (12, 20) (by simp)
  have e33 : col 13 ≠ col 14 := h (13, 14) (by simp)
  have e34 : col 13 ≠ col 16 := h (13, 16) (by simp)
  have e35 : col 14 ≠ col 15 := h (14, 15) (by simp)
  have e36 : col 15 ≠ col 17 := h (15, 17) (by simp)
  have e37 : col 17 ≠ col 20 := h (17, 20) (by simp)
  have e38 : col 19 ≠ col 20 := h (19, 20) (by simp)
  clear h
  generalize col 0 = a0 at *
  generalize col 1 = a1 at *
  generalize col 2 = a2 at *
  generalize col 3 = a3 at *
  generalize col 4 = a4 at *
  generalize col 5 = a5 at *
  generalize col 6 = a6 at *
  generalize col 7 = a7 at *
  generalize col 8 = a8 at *
  generalize col 9 = a9 at *
  generalize col 10 = a10 at *
  generalize col 11 = a11 at *
  generalize col 12 = a12 at *
  generalize col 13 = a13 at *
  generalize col 14 = a14 at *
  generalize col 15 = a15 at *
  generalize col 16 = a16 at *
  generalize col 17 = a17 at *
  generalize col 18 = a18 at *
  generalize col 19 = a19 at *
  generalize col 20 = a20 at *
  rcases PEqualNP.Outside.L_lib_27207.fin3 a1 with rfl | rfl | rfl
  · rcases PEqualNP.Outside.L_lib_27207.fin3 a10 with rfl | rfl | rfl
    · exact e6 rfl
    · rcases PEqualNP.Outside.L_lib_27207.fin3 a7 with rfl | rfl | rfl
      · rcases PEqualNP.Outside.L_lib_27207.fin3 a8 with rfl | rfl | rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
          · exact e24 rfl
          · exact e28 rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
            · exact e21 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · exact e0 rfl
              · exact e1 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e22 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e3 rfl
                  · exact e16 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e8 rfl
                    · exact e34 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e29 rfl
                        · exact e33 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e31 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e7 rfl
                            · exact e36 rfl
                            · exact e35 rfl
                          · exact e17 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e37 rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e5 rfl
                            · exact e26 rfl
                            · exact e27 rfl
                        · exact e31 rfl
                        · exact e17 rfl
                      · exact e30 rfl
                · exact e2 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · exact e0 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e22 rfl
                · exact e2 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e3 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e8 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e29 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e31 rfl
                          · exact e17 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e7 rfl
                            · exact e35 rfl
                            · exact e36 rfl
                        · exact e33 rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e37 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e5 rfl
                            · exact e27 rfl
                            · exact e26 rfl
                          · exact e32 rfl
                        · exact e17 rfl
                        · exact e31 rfl
                    · exact e34 rfl
                  · exact e16 rfl
              · exact e1 rfl
        · exact e23 rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
            · exact e21 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · exact e0 rfl
              · exact e1 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e22 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e3 rfl
                  · exact e16 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e8 rfl
                    · exact e34 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e29 rfl
                        · exact e33 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e31 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e7 rfl
                            · exact e36 rfl
                            · exact e35 rfl
                          · exact e17 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e37 rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e5 rfl
                            · exact e26 rfl
                            · exact e27 rfl
                        · exact e31 rfl
                        · exact e17 rfl
                      · exact e30 rfl
                · exact e2 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · exact e0 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e22 rfl
                · exact e2 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e3 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e8 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e29 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e31 rfl
                          · exact e17 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e7 rfl
                            · exact e35 rfl
                            · exact e36 rfl
                        · exact e33 rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e37 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e5 rfl
                            · exact e27 rfl
                            · exact e26 rfl
                          · exact e32 rfl
                        · exact e17 rfl
                        · exact e31 rfl
                    · exact e34 rfl
                  · exact e16 rfl
              · exact e1 rfl
          · exact e28 rfl
          · exact e24 rfl
      · exact e20 rfl
      · rcases PEqualNP.Outside.L_lib_27207.fin3 a6 with rfl | rfl | rfl
        · exact e4 rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a8 with rfl | rfl | rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
            · exact e24 rfl
            · exact e28 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                  · exact e33 rfl
                  · exact e19 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                    · exact e7 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e31 rfl
                        · exact e36 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e25 rfl
                            · exact e38 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e12 rfl
                                  · exact e14 rfl
                                  · exact e15 rfl
                                · exact e9 rfl
                                · exact e13 rfl
                              · exact e11 rfl
                          · exact e37 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · exact e5 rfl
                        · exact e26 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e25 rfl
                            · exact e38 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e12 rfl
                                  · exact e14 rfl
                                  · exact e15 rfl
                                · exact e9 rfl
                                · exact e13 rfl
                              · exact e11 rfl
                          · exact e27 rfl
                      · exact e29 rfl
                    · exact e35 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                  · exact e0 rfl
                  · exact e2 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e8 rfl
                    · exact e34 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e29 rfl
                        · exact e19 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                          · exact e7 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · exact e31 rfl
                            · exact e36 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · exact e32 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                                · exact e25 rfl
                                · exact e38 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                                  · exact e10 rfl
                                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                      · exact e12 rfl
                                      · exact e14 rfl
                                      · exact e15 rfl
                                    · exact e9 rfl
                                    · exact e13 rfl
                                  · exact e11 rfl
                              · exact e37 rfl
                          · exact e35 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · exact e5 rfl
                        · exact e26 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e25 rfl
                            · exact e38 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e12 rfl
                                  · exact e14 rfl
                                  · exact e15 rfl
                                · exact e9 rfl
                                · exact e13 rfl
                              · exact e11 rfl
                          · exact e27 rfl
                      · exact e30 rfl
                · exact e22 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                · exact e0 rfl
                · exact e1 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e3 rfl
                  · exact e16 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                      · exact e33 rfl
                      · exact e19 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                        · exact e7 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                            · exact e31 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · exact e37 rfl
                              · exact e32 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                                · exact e5 rfl
                                · exact e26 rfl
                                · exact e27 rfl
                            · exact e29 rfl
                          · exact e36 rfl
                          · exact e17 rfl
                        · exact e35 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                      · exact e8 rfl
                      · exact e34 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                          · exact e29 rfl
                          · exact e19 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · exact e31 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                              · exact e7 rfl
                              · exact e36 rfl
                              · exact e35 rfl
                            · exact e17 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                            · exact e37 rfl
                            · exact e32 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                              · exact e5 rfl
                              · exact e26 rfl
                              · exact e27 rfl
                          · exact e31 rfl
                          · exact e17 rfl
                        · exact e30 rfl
                    · exact e2 rfl
              · exact e21 rfl
          · exact e23 rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                  · exact e33 rfl
                  · exact e19 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                    · exact e7 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e31 rfl
                        · exact e36 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e11 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e13 rfl
                                · exact e9 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e15 rfl
                                  · exact e14 rfl
                                  · exact e12 rfl
                              · exact e10 rfl
                            · exact e38 rfl
                            · exact e25 rfl
                          · exact e37 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · exact e5 rfl
                        · exact e26 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e11 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e13 rfl
                                · exact e9 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e15 rfl
                                  · exact e14 rfl
                                  · exact e12 rfl
                              · exact e10 rfl
                            · exact e38 rfl
                            · exact e25 rfl
                          · exact e27 rfl
                      · exact e29 rfl
                    · exact e35 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                  · exact e0 rfl
                  · exact e2 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e8 rfl
                    · exact e34 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e29 rfl
                        · exact e19 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                          · exact e7 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · exact e31 rfl
                            · exact e36 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · exact e32 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                                  · exact e11 rfl
                                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                    · exact e13 rfl
                                    · exact e9 rfl
                                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                      · exact e15 rfl
                                      · exact e14 rfl
                                      · exact e12 rfl
                                  · exact e10 rfl
                                · exact e38 rfl
                                · exact e25 rfl
                              · exact e37 rfl
                          · exact e35 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · exact e5 rfl
                        · exact e26 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e11 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e13 rfl
                                · exact e9 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e15 rfl
                                  · exact e14 rfl
                                  · exact e12 rfl
                              · exact e10 rfl
                            · exact e38 rfl
                            · exact e25 rfl
                          · exact e27 rfl
                      · exact e30 rfl
                · exact e22 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                · exact e0 rfl
                · exact e1 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e3 rfl
                  · exact e16 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                      · exact e33 rfl
                      · exact e19 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                        · exact e7 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                            · exact e31 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · exact e37 rfl
                              · exact e32 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                                · exact e5 rfl
                                · exact e26 rfl
                                · exact e27 rfl
                            · exact e29 rfl
                          · exact e36 rfl
                          · exact e17 rfl
                        · exact e35 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                      · exact e8 rfl
                      · exact e34 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                          · exact e29 rfl
                          · exact e19 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · exact e31 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                              · exact e7 rfl
                              · exact e36 rfl
                              · exact e35 rfl
                            · exact e17 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                            · exact e37 rfl
                            · exact e32 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                              · exact e5 rfl
                              · exact e26 rfl
                              · exact e27 rfl
                          · exact e31 rfl
                          · exact e17 rfl
                        · exact e30 rfl
                    · exact e2 rfl
              · exact e21 rfl
            · exact e28 rfl
            · exact e24 rfl
        · exact e18 rfl
    · rcases PEqualNP.Outside.L_lib_27207.fin3 a7 with rfl | rfl | rfl
      · rcases PEqualNP.Outside.L_lib_27207.fin3 a8 with rfl | rfl | rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
          · exact e24 rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
            · exact e21 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · exact e0 rfl
              · exact e1 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e22 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e3 rfl
                  · exact e16 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e8 rfl
                    · exact e34 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e29 rfl
                        · exact e33 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e31 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e7 rfl
                            · exact e36 rfl
                            · exact e35 rfl
                          · exact e17 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e37 rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e5 rfl
                            · exact e26 rfl
                            · exact e27 rfl
                        · exact e31 rfl
                        · exact e17 rfl
                      · exact e30 rfl
                · exact e2 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · exact e0 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e22 rfl
                · exact e2 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e3 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e8 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e29 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e31 rfl
                          · exact e17 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e7 rfl
                            · exact e35 rfl
                            · exact e36 rfl
                        · exact e33 rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e37 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e5 rfl
                            · exact e27 rfl
                            · exact e26 rfl
                          · exact e32 rfl
                        · exact e17 rfl
                        · exact e31 rfl
                    · exact e34 rfl
                  · exact e16 rfl
              · exact e1 rfl
          · exact e28 rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
            · exact e21 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · exact e0 rfl
              · exact e1 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e22 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e3 rfl
                  · exact e16 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e8 rfl
                    · exact e34 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e29 rfl
                        · exact e33 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e31 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e7 rfl
                            · exact e36 rfl
                            · exact e35 rfl
                          · exact e17 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e37 rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e5 rfl
                            · exact e26 rfl
                            · exact e27 rfl
                        · exact e31 rfl
                        · exact e17 rfl
                      · exact e30 rfl
                · exact e2 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · exact e0 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e22 rfl
                · exact e2 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e3 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e8 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e29 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e31 rfl
                          · exact e17 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e7 rfl
                            · exact e35 rfl
                            · exact e36 rfl
                        · exact e33 rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e37 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e5 rfl
                            · exact e27 rfl
                            · exact e26 rfl
                          · exact e32 rfl
                        · exact e17 rfl
                        · exact e31 rfl
                    · exact e34 rfl
                  · exact e16 rfl
              · exact e1 rfl
          · exact e24 rfl
          · exact e28 rfl
        · exact e23 rfl
      · rcases PEqualNP.Outside.L_lib_27207.fin3 a6 with rfl | rfl | rfl
        · exact e4 rfl
        · exact e18 rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a8 with rfl | rfl | rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
            · exact e24 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                  · exact e33 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                    · exact e7 rfl
                    · exact e35 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e31 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · exact e37 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e25 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e10 rfl
                              · exact e11 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e12 rfl
                                  · exact e15 rfl
                                  · exact e14 rfl
                                · exact e13 rfl
                                · exact e9 rfl
                            · exact e38 rfl
                        · exact e36 rfl
                      · exact e29 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · exact e5 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · exact e27 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e25 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e10 rfl
                              · exact e11 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e12 rfl
                                  · exact e15 rfl
                                  · exact e14 rfl
                                · exact e13 rfl
                                · exact e9 rfl
                            · exact e38 rfl
                        · exact e26 rfl
                  · exact e19 rfl
                · exact e22 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                  · exact e0 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e8 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e29 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                          · exact e7 rfl
                          · exact e35 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · exact e31 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · exact e32 rfl
                              · exact e37 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                                · exact e25 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                                  · exact e10 rfl
                                  · exact e11 rfl
                                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                      · exact e12 rfl
                                      · exact e15 rfl
                                      · exact e14 rfl
                                    · exact e13 rfl
                                    · exact e9 rfl
                                · exact e38 rfl
                            · exact e36 rfl
                        · exact e19 rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · exact e5 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · exact e27 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e25 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e10 rfl
                              · exact e11 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e12 rfl
                                  · exact e15 rfl
                                  · exact e14 rfl
                                · exact e13 rfl
                                · exact e9 rfl
                            · exact e38 rfl
                        · exact e26 rfl
                    · exact e34 rfl
                  · exact e2 rfl
              · exact e21 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                · exact e0 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e3 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                      · exact e33 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                        · exact e7 rfl
                        · exact e35 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                            · exact e31 rfl
                            · exact e29 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · exact e37 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                                · exact e5 rfl
                                · exact e27 rfl
                                · exact e26 rfl
                              · exact e32 rfl
                          · exact e17 rfl
                          · exact e36 rfl
                      · exact e19 rfl
                    · exact e2 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                      · exact e8 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                          · exact e29 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · exact e31 rfl
                            · exact e17 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                              · exact e7 rfl
                              · exact e35 rfl
                              · exact e36 rfl
                          · exact e19 rfl
                        · exact e30 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                            · exact e37 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                              · exact e5 rfl
                              · exact e27 rfl
                              · exact e26 rfl
                            · exact e32 rfl
                          · exact e17 rfl
                          · exact e31 rfl
                      · exact e34 rfl
                  · exact e16 rfl
                · exact e1 rfl
            · exact e28 rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                  · exact e33 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                    · exact e7 rfl
                    · exact e35 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e31 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · exact e37 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e11 rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e13 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e15 rfl
                                  · exact e12 rfl
                                  · exact e14 rfl
                                · exact e9 rfl
                            · exact e25 rfl
                            · exact e38 rfl
                        · exact e36 rfl
                      · exact e29 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · exact e5 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · exact e27 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e11 rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e13 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e15 rfl
                                  · exact e12 rfl
                                  · exact e14 rfl
                                · exact e9 rfl
                            · exact e25 rfl
                            · exact e38 rfl
                        · exact e26 rfl
                  · exact e19 rfl
                · exact e22 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                  · exact e0 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e8 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e29 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                          · exact e7 rfl
                          · exact e35 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · exact e31 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · exact e32 rfl
                              · exact e37 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                                  · exact e11 rfl
                                  · exact e10 rfl
                                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                    · exact e13 rfl
                                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                      · exact e15 rfl
                                      · exact e12 rfl
                                      · exact e14 rfl
                                    · exact e9 rfl
                                · exact e25 rfl
                                · exact e38 rfl
                            · exact e36 rfl
                        · exact e19 rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · exact e5 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · exact e27 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e11 rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e13 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e15 rfl
                                  · exact e12 rfl
                                  · exact e14 rfl
                                · exact e9 rfl
                            · exact e25 rfl
                            · exact e38 rfl
                        · exact e26 rfl
                    · exact e34 rfl
                  · exact e2 rfl
              · exact e21 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                · exact e0 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e3 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                      · exact e33 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                        · exact e7 rfl
                        · exact e35 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                            · exact e31 rfl
                            · exact e29 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · exact e37 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                                · exact e5 rfl
                                · exact e27 rfl
                                · exact e26 rfl
                              · exact e32 rfl
                          · exact e17 rfl
                          · exact e36 rfl
                      · exact e19 rfl
                    · exact e2 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                      · exact e8 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                          · exact e29 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · exact e31 rfl
                            · exact e17 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                              · exact e7 rfl
                              · exact e35 rfl
                              · exact e36 rfl
                          · exact e19 rfl
                        · exact e30 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                            · exact e37 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                              · exact e5 rfl
                              · exact e27 rfl
                              · exact e26 rfl
                            · exact e32 rfl
                          · exact e17 rfl
                          · exact e31 rfl
                      · exact e34 rfl
                  · exact e16 rfl
                · exact e1 rfl
            · exact e24 rfl
            · exact e28 rfl
          · exact e23 rfl
      · exact e20 rfl
  · rcases PEqualNP.Outside.L_lib_27207.fin3 a10 with rfl | rfl | rfl
    · rcases PEqualNP.Outside.L_lib_27207.fin3 a7 with rfl | rfl | rfl
      · exact e20 rfl
      · rcases PEqualNP.Outside.L_lib_27207.fin3 a8 with rfl | rfl | rfl
        · exact e23 rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
          · exact e28 rfl
          · exact e24 rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · exact e1 rfl
              · exact e0 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e16 rfl
                  · exact e3 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e34 rfl
                    · exact e8 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e31 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · exact e37 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e26 rfl
                            · exact e5 rfl
                            · exact e27 rfl
                        · exact e17 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e33 rfl
                        · exact e29 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e36 rfl
                            · exact e7 rfl
                            · exact e35 rfl
                          · exact e31 rfl
                          · exact e17 rfl
                      · exact e30 rfl
                · exact e22 rfl
                · exact e2 rfl
            · exact e21 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e2 rfl
                · exact e22 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · exact e31 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e35 rfl
                            · exact e7 rfl
                            · exact e36 rfl
                        · exact e29 rfl
                        · exact e33 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e17 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e27 rfl
                            · exact e5 rfl
                            · exact e26 rfl
                          · exact e37 rfl
                          · exact e32 rfl
                        · exact e31 rfl
                    · exact e8 rfl
                    · exact e34 rfl
                  · exact e3 rfl
                  · exact e16 rfl
              · exact e0 rfl
              · exact e1 rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
          · exact e28 rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · exact e1 rfl
              · exact e0 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e16 rfl
                  · exact e3 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e34 rfl
                    · exact e8 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e31 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · exact e37 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e26 rfl
                            · exact e5 rfl
                            · exact e27 rfl
                        · exact e17 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e33 rfl
                        · exact e29 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e36 rfl
                            · exact e7 rfl
                            · exact e35 rfl
                          · exact e31 rfl
                          · exact e17 rfl
                      · exact e30 rfl
                · exact e22 rfl
                · exact e2 rfl
            · exact e21 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e2 rfl
                · exact e22 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · exact e31 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e35 rfl
                            · exact e7 rfl
                            · exact e36 rfl
                        · exact e29 rfl
                        · exact e33 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e17 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e27 rfl
                            · exact e5 rfl
                            · exact e26 rfl
                          · exact e37 rfl
                          · exact e32 rfl
                        · exact e31 rfl
                    · exact e8 rfl
                    · exact e34 rfl
                  · exact e3 rfl
                  · exact e16 rfl
              · exact e0 rfl
              · exact e1 rfl
          · exact e24 rfl
      · rcases PEqualNP.Outside.L_lib_27207.fin3 a6 with rfl | rfl | rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a8 with rfl | rfl | rfl
          · exact e23 rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
            · exact e28 rfl
            · exact e24 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                · exact e1 rfl
                · exact e0 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e16 rfl
                  · exact e3 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                      · exact e34 rfl
                      · exact e8 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e31 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                            · exact e32 rfl
                            · exact e37 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                              · exact e26 rfl
                              · exact e5 rfl
                              · exact e27 rfl
                          · exact e17 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                          · exact e19 rfl
                          · exact e29 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                              · exact e36 rfl
                              · exact e7 rfl
                              · exact e35 rfl
                            · exact e31 rfl
                            · exact e17 rfl
                        · exact e30 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                      · exact e19 rfl
                      · exact e33 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e36 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · exact e32 rfl
                              · exact e37 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                                · exact e26 rfl
                                · exact e5 rfl
                                · exact e27 rfl
                            · exact e31 rfl
                            · exact e29 rfl
                          · exact e17 rfl
                        · exact e7 rfl
                        · exact e35 rfl
                    · exact e2 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                  · exact e2 rfl
                  · exact e0 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e34 rfl
                    · exact e8 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · exact e26 rfl
                        · exact e5 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e38 rfl
                            · exact e25 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e9 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e14 rfl
                                  · exact e12 rfl
                                  · exact e15 rfl
                                · exact e13 rfl
                              · exact e10 rfl
                              · exact e11 rfl
                          · exact e32 rfl
                          · exact e27 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e19 rfl
                        · exact e29 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · exact e36 rfl
                            · exact e31 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                                · exact e38 rfl
                                · exact e25 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                    · exact e9 rfl
                                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                      · exact e14 rfl
                                      · exact e12 rfl
                                      · exact e15 rfl
                                    · exact e13 rfl
                                  · exact e10 rfl
                                  · exact e11 rfl
                              · exact e32 rfl
                              · exact e37 rfl
                          · exact e7 rfl
                          · exact e35 rfl
                      · exact e30 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                  · exact e19 rfl
                  · exact e33 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · exact e26 rfl
                        · exact e5 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e38 rfl
                            · exact e25 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e9 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e14 rfl
                                  · exact e12 rfl
                                  · exact e15 rfl
                                · exact e13 rfl
                              · exact e10 rfl
                              · exact e11 rfl
                          · exact e32 rfl
                          · exact e27 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e36 rfl
                        · exact e31 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e38 rfl
                            · exact e25 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e9 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e14 rfl
                                  · exact e12 rfl
                                  · exact e15 rfl
                                · exact e13 rfl
                              · exact e10 rfl
                              · exact e11 rfl
                          · exact e32 rfl
                          · exact e37 rfl
                      · exact e29 rfl
                    · exact e7 rfl
                    · exact e35 rfl
                · exact e22 rfl
              · exact e21 rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
            · exact e28 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                · exact e1 rfl
                · exact e0 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e16 rfl
                  · exact e3 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                      · exact e34 rfl
                      · exact e8 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e31 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                            · exact e32 rfl
                            · exact e37 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                              · exact e26 rfl
                              · exact e5 rfl
                              · exact e27 rfl
                          · exact e17 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                          · exact e19 rfl
                          · exact e29 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                              · exact e36 rfl
                              · exact e7 rfl
                              · exact e35 rfl
                            · exact e31 rfl
                            · exact e17 rfl
                        · exact e30 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                      · exact e19 rfl
                      · exact e33 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e36 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · exact e32 rfl
                              · exact e37 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                                · exact e26 rfl
                                · exact e5 rfl
                                · exact e27 rfl
                            · exact e31 rfl
                            · exact e29 rfl
                          · exact e17 rfl
                        · exact e7 rfl
                        · exact e35 rfl
                    · exact e2 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                  · exact e2 rfl
                  · exact e0 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e34 rfl
                    · exact e8 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · exact e26 rfl
                        · exact e5 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e38 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e9 rfl
                                · exact e13 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e14 rfl
                                  · exact e15 rfl
                                  · exact e12 rfl
                              · exact e11 rfl
                              · exact e10 rfl
                            · exact e25 rfl
                          · exact e32 rfl
                          · exact e27 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e19 rfl
                        · exact e29 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · exact e36 rfl
                            · exact e31 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                                · exact e38 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                    · exact e9 rfl
                                    · exact e13 rfl
                                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                      · exact e14 rfl
                                      · exact e15 rfl
                                      · exact e12 rfl
                                  · exact e11 rfl
                                  · exact e10 rfl
                                · exact e25 rfl
                              · exact e32 rfl
                              · exact e37 rfl
                          · exact e7 rfl
                          · exact e35 rfl
                      · exact e30 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                  · exact e19 rfl
                  · exact e33 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · exact e26 rfl
                        · exact e5 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e38 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e9 rfl
                                · exact e13 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e14 rfl
                                  · exact e15 rfl
                                  · exact e12 rfl
                              · exact e11 rfl
                              · exact e10 rfl
                            · exact e25 rfl
                          · exact e32 rfl
                          · exact e27 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e36 rfl
                        · exact e31 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e38 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e9 rfl
                                · exact e13 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e14 rfl
                                  · exact e15 rfl
                                  · exact e12 rfl
                              · exact e11 rfl
                              · exact e10 rfl
                            · exact e25 rfl
                          · exact e32 rfl
                          · exact e37 rfl
                      · exact e29 rfl
                    · exact e7 rfl
                    · exact e35 rfl
                · exact e22 rfl
              · exact e21 rfl
            · exact e24 rfl
        · exact e4 rfl
        · exact e18 rfl
    · exact e6 rfl
    · rcases PEqualNP.Outside.L_lib_27207.fin3 a7 with rfl | rfl | rfl
      · rcases PEqualNP.Outside.L_lib_27207.fin3 a6 with rfl | rfl | rfl
        · exact e18 rfl
        · exact e4 rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a8 with rfl | rfl | rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
            · exact e24 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
              · exact e21 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e22 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                    · exact e35 rfl
                    · exact e7 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · exact e29 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e37 rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e25 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e10 rfl
                              · exact e11 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e12 rfl
                                  · exact e15 rfl
                                  · exact e14 rfl
                                · exact e13 rfl
                                · exact e9 rfl
                            · exact e38 rfl
                        · exact e31 rfl
                        · exact e36 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e27 rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e25 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e10 rfl
                              · exact e11 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e12 rfl
                                  · exact e15 rfl
                                  · exact e14 rfl
                                · exact e13 rfl
                                · exact e9 rfl
                            · exact e38 rfl
                        · exact e5 rfl
                        · exact e26 rfl
                  · exact e33 rfl
                  · exact e19 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                          · exact e35 rfl
                          · exact e7 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · exact e37 rfl
                              · exact e32 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                                · exact e25 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                                  · exact e10 rfl
                                  · exact e11 rfl
                                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                      · exact e12 rfl
                                      · exact e15 rfl
                                      · exact e14 rfl
                                    · exact e13 rfl
                                    · exact e9 rfl
                                · exact e38 rfl
                            · exact e31 rfl
                            · exact e36 rfl
                        · exact e29 rfl
                        · exact e19 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e27 rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e25 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e10 rfl
                              · exact e11 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e12 rfl
                                  · exact e15 rfl
                                  · exact e14 rfl
                                · exact e13 rfl
                                · exact e9 rfl
                            · exact e38 rfl
                        · exact e5 rfl
                        · exact e26 rfl
                    · exact e8 rfl
                    · exact e34 rfl
                  · exact e0 rfl
                  · exact e2 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                    · exact e2 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                        · exact e35 rfl
                        · exact e7 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                            · exact e29 rfl
                            · exact e31 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                                · exact e27 rfl
                                · exact e5 rfl
                                · exact e26 rfl
                              · exact e37 rfl
                              · exact e32 rfl
                          · exact e36 rfl
                      · exact e33 rfl
                      · exact e19 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                        · exact e30 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · exact e17 rfl
                            · exact e31 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                              · exact e35 rfl
                              · exact e7 rfl
                              · exact e36 rfl
                          · exact e29 rfl
                          · exact e19 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                              · exact e27 rfl
                              · exact e5 rfl
                              · exact e26 rfl
                            · exact e37 rfl
                            · exact e32 rfl
                          · exact e31 rfl
                      · exact e8 rfl
                      · exact e34 rfl
                  · exact e3 rfl
                  · exact e16 rfl
                · exact e0 rfl
                · exact e1 rfl
            · exact e28 rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
              · exact e21 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e22 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                    · exact e35 rfl
                    · exact e7 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · exact e29 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e37 rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e11 rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e13 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e15 rfl
                                  · exact e12 rfl
                                  · exact e14 rfl
                                · exact e9 rfl
                            · exact e25 rfl
                            · exact e38 rfl
                        · exact e31 rfl
                        · exact e36 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e27 rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e11 rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e13 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e15 rfl
                                  · exact e12 rfl
                                  · exact e14 rfl
                                · exact e9 rfl
                            · exact e25 rfl
                            · exact e38 rfl
                        · exact e5 rfl
                        · exact e26 rfl
                  · exact e33 rfl
                  · exact e19 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                          · exact e35 rfl
                          · exact e7 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · exact e37 rfl
                              · exact e32 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                                  · exact e11 rfl
                                  · exact e10 rfl
                                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                    · exact e13 rfl
                                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                      · exact e15 rfl
                                      · exact e12 rfl
                                      · exact e14 rfl
                                    · exact e9 rfl
                                · exact e25 rfl
                                · exact e38 rfl
                            · exact e31 rfl
                            · exact e36 rfl
                        · exact e29 rfl
                        · exact e19 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e27 rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e11 rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e13 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e15 rfl
                                  · exact e12 rfl
                                  · exact e14 rfl
                                · exact e9 rfl
                            · exact e25 rfl
                            · exact e38 rfl
                        · exact e5 rfl
                        · exact e26 rfl
                    · exact e8 rfl
                    · exact e34 rfl
                  · exact e0 rfl
                  · exact e2 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                    · exact e2 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                        · exact e35 rfl
                        · exact e7 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                            · exact e29 rfl
                            · exact e31 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                                · exact e27 rfl
                                · exact e5 rfl
                                · exact e26 rfl
                              · exact e37 rfl
                              · exact e32 rfl
                          · exact e36 rfl
                      · exact e33 rfl
                      · exact e19 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                        · exact e30 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · exact e17 rfl
                            · exact e31 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                              · exact e35 rfl
                              · exact e7 rfl
                              · exact e36 rfl
                          · exact e29 rfl
                          · exact e19 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                              · exact e27 rfl
                              · exact e5 rfl
                              · exact e26 rfl
                            · exact e37 rfl
                            · exact e32 rfl
                          · exact e31 rfl
                      · exact e8 rfl
                      · exact e34 rfl
                  · exact e3 rfl
                  · exact e16 rfl
                · exact e0 rfl
                · exact e1 rfl
            · exact e24 rfl
            · exact e28 rfl
          · exact e23 rfl
      · rcases PEqualNP.Outside.L_lib_27207.fin3 a8 with rfl | rfl | rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
          · exact e24 rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · exact e1 rfl
              · exact e0 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e16 rfl
                  · exact e3 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e34 rfl
                    · exact e8 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e31 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · exact e37 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e26 rfl
                            · exact e5 rfl
                            · exact e27 rfl
                        · exact e17 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e33 rfl
                        · exact e29 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e36 rfl
                            · exact e7 rfl
                            · exact e35 rfl
                          · exact e31 rfl
                          · exact e17 rfl
                      · exact e30 rfl
                · exact e22 rfl
                · exact e2 rfl
            · exact e21 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e2 rfl
                · exact e22 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · exact e31 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e35 rfl
                            · exact e7 rfl
                            · exact e36 rfl
                        · exact e29 rfl
                        · exact e33 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e17 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e27 rfl
                            · exact e5 rfl
                            · exact e26 rfl
                          · exact e37 rfl
                          · exact e32 rfl
                        · exact e31 rfl
                    · exact e8 rfl
                    · exact e34 rfl
                  · exact e3 rfl
                  · exact e16 rfl
              · exact e0 rfl
              · exact e1 rfl
          · exact e28 rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · exact e1 rfl
              · exact e0 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e16 rfl
                  · exact e3 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e34 rfl
                    · exact e8 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e31 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · exact e37 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e26 rfl
                            · exact e5 rfl
                            · exact e27 rfl
                        · exact e17 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e33 rfl
                        · exact e29 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e36 rfl
                            · exact e7 rfl
                            · exact e35 rfl
                          · exact e31 rfl
                          · exact e17 rfl
                      · exact e30 rfl
                · exact e22 rfl
                · exact e2 rfl
            · exact e21 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e2 rfl
                · exact e22 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · exact e31 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e35 rfl
                            · exact e7 rfl
                            · exact e36 rfl
                        · exact e29 rfl
                        · exact e33 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e17 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e27 rfl
                            · exact e5 rfl
                            · exact e26 rfl
                          · exact e37 rfl
                          · exact e32 rfl
                        · exact e31 rfl
                    · exact e8 rfl
                    · exact e34 rfl
                  · exact e3 rfl
                  · exact e16 rfl
              · exact e0 rfl
              · exact e1 rfl
          · exact e24 rfl
          · exact e28 rfl
        · exact e23 rfl
      · exact e20 rfl
  · rcases PEqualNP.Outside.L_lib_27207.fin3 a10 with rfl | rfl | rfl
    · rcases PEqualNP.Outside.L_lib_27207.fin3 a7 with rfl | rfl | rfl
      · exact e20 rfl
      · rcases PEqualNP.Outside.L_lib_27207.fin3 a6 with rfl | rfl | rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a8 with rfl | rfl | rfl
          · exact e23 rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
            · exact e28 rfl
            · exact e24 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                · exact e1 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e16 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                      · exact e34 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e31 rfl
                          · exact e17 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                            · exact e32 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                              · exact e26 rfl
                              · exact e27 rfl
                              · exact e5 rfl
                            · exact e37 rfl
                        · exact e30 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                          · exact e19 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                              · exact e36 rfl
                              · exact e35 rfl
                              · exact e7 rfl
                            · exact e17 rfl
                            · exact e31 rfl
                          · exact e29 rfl
                      · exact e8 rfl
                    · exact e2 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                      · exact e19 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e36 rfl
                          · exact e17 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · exact e32 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                                · exact e26 rfl
                                · exact e27 rfl
                                · exact e5 rfl
                              · exact e37 rfl
                            · exact e29 rfl
                            · exact e31 rfl
                        · exact e35 rfl
                        · exact e7 rfl
                      · exact e33 rfl
                  · exact e3 rfl
                · exact e0 rfl
              · exact e21 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                  · exact e2 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e34 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · exact e26 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e38 rfl
                            · exact e25 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e9 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e14 rfl
                                  · exact e12 rfl
                                  · exact e15 rfl
                                · exact e13 rfl
                              · exact e10 rfl
                              · exact e11 rfl
                          · exact e27 rfl
                          · exact e32 rfl
                        · exact e5 rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e19 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · exact e36 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                                · exact e38 rfl
                                · exact e25 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                    · exact e9 rfl
                                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                      · exact e14 rfl
                                      · exact e12 rfl
                                      · exact e15 rfl
                                    · exact e13 rfl
                                  · exact e10 rfl
                                  · exact e11 rfl
                              · exact e37 rfl
                              · exact e32 rfl
                            · exact e31 rfl
                          · exact e35 rfl
                          · exact e7 rfl
                        · exact e29 rfl
                    · exact e8 rfl
                  · exact e0 rfl
                · exact e22 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                  · exact e19 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · exact e26 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e38 rfl
                            · exact e25 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e9 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e14 rfl
                                  · exact e12 rfl
                                  · exact e15 rfl
                                · exact e13 rfl
                              · exact e10 rfl
                              · exact e11 rfl
                          · exact e27 rfl
                          · exact e32 rfl
                        · exact e5 rfl
                      · exact e29 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e36 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e38 rfl
                            · exact e25 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e9 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e14 rfl
                                  · exact e12 rfl
                                  · exact e15 rfl
                                · exact e13 rfl
                              · exact e10 rfl
                              · exact e11 rfl
                          · exact e37 rfl
                          · exact e32 rfl
                        · exact e31 rfl
                    · exact e35 rfl
                    · exact e7 rfl
                  · exact e33 rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
            · exact e28 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                · exact e1 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e16 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                      · exact e34 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e31 rfl
                          · exact e17 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                            · exact e32 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                              · exact e26 rfl
                              · exact e27 rfl
                              · exact e5 rfl
                            · exact e37 rfl
                        · exact e30 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                          · exact e19 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                              · exact e36 rfl
                              · exact e35 rfl
                              · exact e7 rfl
                            · exact e17 rfl
                            · exact e31 rfl
                          · exact e29 rfl
                      · exact e8 rfl
                    · exact e2 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                      · exact e19 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e36 rfl
                          · exact e17 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · exact e32 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                                · exact e26 rfl
                                · exact e27 rfl
                                · exact e5 rfl
                              · exact e37 rfl
                            · exact e29 rfl
                            · exact e31 rfl
                        · exact e35 rfl
                        · exact e7 rfl
                      · exact e33 rfl
                  · exact e3 rfl
                · exact e0 rfl
              · exact e21 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                  · exact e2 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e34 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · exact e26 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e38 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e9 rfl
                                · exact e13 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e14 rfl
                                  · exact e15 rfl
                                  · exact e12 rfl
                              · exact e11 rfl
                              · exact e10 rfl
                            · exact e25 rfl
                          · exact e27 rfl
                          · exact e32 rfl
                        · exact e5 rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e19 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · exact e36 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                                · exact e38 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                    · exact e9 rfl
                                    · exact e13 rfl
                                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                      · exact e14 rfl
                                      · exact e15 rfl
                                      · exact e12 rfl
                                  · exact e11 rfl
                                  · exact e10 rfl
                                · exact e25 rfl
                              · exact e37 rfl
                              · exact e32 rfl
                            · exact e31 rfl
                          · exact e35 rfl
                          · exact e7 rfl
                        · exact e29 rfl
                    · exact e8 rfl
                  · exact e0 rfl
                · exact e22 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                  · exact e19 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · exact e26 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e38 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e9 rfl
                                · exact e13 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e14 rfl
                                  · exact e15 rfl
                                  · exact e12 rfl
                              · exact e11 rfl
                              · exact e10 rfl
                            · exact e25 rfl
                          · exact e27 rfl
                          · exact e32 rfl
                        · exact e5 rfl
                      · exact e29 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e36 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e38 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e9 rfl
                                · exact e13 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e14 rfl
                                  · exact e15 rfl
                                  · exact e12 rfl
                              · exact e11 rfl
                              · exact e10 rfl
                            · exact e25 rfl
                          · exact e37 rfl
                          · exact e32 rfl
                        · exact e31 rfl
                    · exact e35 rfl
                    · exact e7 rfl
                  · exact e33 rfl
            · exact e24 rfl
        · exact e18 rfl
        · exact e4 rfl
      · rcases PEqualNP.Outside.L_lib_27207.fin3 a8 with rfl | rfl | rfl
        · exact e23 rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
          · exact e28 rfl
          · exact e24 rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · exact e1 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e16 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e34 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e31 rfl
                        · exact e17 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e26 rfl
                            · exact e27 rfl
                            · exact e5 rfl
                          · exact e37 rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e33 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e36 rfl
                            · exact e35 rfl
                            · exact e7 rfl
                          · exact e17 rfl
                          · exact e31 rfl
                        · exact e29 rfl
                    · exact e8 rfl
                  · exact e3 rfl
                · exact e2 rfl
                · exact e22 rfl
              · exact e0 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e2 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e17 rfl
                        · exact e31 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e27 rfl
                            · exact e26 rfl
                            · exact e5 rfl
                          · exact e32 rfl
                          · exact e37 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e35 rfl
                            · exact e36 rfl
                            · exact e7 rfl
                          · exact e31 rfl
                        · exact e33 rfl
                        · exact e29 rfl
                    · exact e34 rfl
                    · exact e8 rfl
                  · exact e16 rfl
                  · exact e3 rfl
                · exact e22 rfl
              · exact e1 rfl
              · exact e0 rfl
            · exact e21 rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
          · exact e28 rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · exact e1 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e16 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e34 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e31 rfl
                        · exact e17 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e26 rfl
                            · exact e27 rfl
                            · exact e5 rfl
                          · exact e37 rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e33 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e36 rfl
                            · exact e35 rfl
                            · exact e7 rfl
                          · exact e17 rfl
                          · exact e31 rfl
                        · exact e29 rfl
                    · exact e8 rfl
                  · exact e3 rfl
                · exact e2 rfl
                · exact e22 rfl
              · exact e0 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e2 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e17 rfl
                        · exact e31 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e27 rfl
                            · exact e26 rfl
                            · exact e5 rfl
                          · exact e32 rfl
                          · exact e37 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e35 rfl
                            · exact e36 rfl
                            · exact e7 rfl
                          · exact e31 rfl
                        · exact e33 rfl
                        · exact e29 rfl
                    · exact e34 rfl
                    · exact e8 rfl
                  · exact e16 rfl
                  · exact e3 rfl
                · exact e22 rfl
              · exact e1 rfl
              · exact e0 rfl
            · exact e21 rfl
          · exact e24 rfl
    · rcases PEqualNP.Outside.L_lib_27207.fin3 a7 with rfl | rfl | rfl
      · rcases PEqualNP.Outside.L_lib_27207.fin3 a6 with rfl | rfl | rfl
        · exact e18 rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a8 with rfl | rfl | rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
            · exact e24 rfl
            · exact e28 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
              · exact e21 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                    · exact e2 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                        · exact e30 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · exact e31 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                              · exact e27 rfl
                              · exact e26 rfl
                              · exact e5 rfl
                            · exact e32 rfl
                            · exact e37 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · exact e17 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                              · exact e35 rfl
                              · exact e36 rfl
                              · exact e7 rfl
                            · exact e31 rfl
                          · exact e19 rfl
                          · exact e29 rfl
                      · exact e34 rfl
                      · exact e8 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                        · exact e35 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · exact e36 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                            · exact e29 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                                · exact e27 rfl
                                · exact e26 rfl
                                · exact e5 rfl
                              · exact e32 rfl
                              · exact e37 rfl
                            · exact e31 rfl
                        · exact e7 rfl
                      · exact e19 rfl
                      · exact e33 rfl
                  · exact e16 rfl
                  · exact e3 rfl
                · exact e1 rfl
                · exact e0 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e22 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e27 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e25 rfl
                            · exact e38 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e12 rfl
                                  · exact e14 rfl
                                  · exact e15 rfl
                                · exact e9 rfl
                                · exact e13 rfl
                              · exact e11 rfl
                          · exact e32 rfl
                        · exact e26 rfl
                        · exact e5 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                          · exact e35 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · exact e37 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                                · exact e25 rfl
                                · exact e38 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                                  · exact e10 rfl
                                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                      · exact e12 rfl
                                      · exact e14 rfl
                                      · exact e15 rfl
                                    · exact e9 rfl
                                    · exact e13 rfl
                                  · exact e11 rfl
                              · exact e32 rfl
                            · exact e36 rfl
                            · exact e31 rfl
                          · exact e7 rfl
                        · exact e19 rfl
                        · exact e29 rfl
                    · exact e34 rfl
                    · exact e8 rfl
                  · exact e2 rfl
                  · exact e0 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                    · exact e35 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · exact e29 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e27 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e25 rfl
                            · exact e38 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e12 rfl
                                  · exact e14 rfl
                                  · exact e15 rfl
                                · exact e9 rfl
                                · exact e13 rfl
                              · exact e11 rfl
                          · exact e32 rfl
                        · exact e26 rfl
                        · exact e5 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e37 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · exact e25 rfl
                            · exact e38 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e12 rfl
                                  · exact e14 rfl
                                  · exact e15 rfl
                                · exact e9 rfl
                                · exact e13 rfl
                              · exact e11 rfl
                          · exact e32 rfl
                        · exact e36 rfl
                        · exact e31 rfl
                    · exact e7 rfl
                  · exact e19 rfl
                  · exact e33 rfl
          · exact e23 rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
              · exact e21 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                    · exact e2 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                        · exact e30 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · exact e31 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                              · exact e27 rfl
                              · exact e26 rfl
                              · exact e5 rfl
                            · exact e32 rfl
                            · exact e37 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · exact e17 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                              · exact e35 rfl
                              · exact e36 rfl
                              · exact e7 rfl
                            · exact e31 rfl
                          · exact e19 rfl
                          · exact e29 rfl
                      · exact e34 rfl
                      · exact e8 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                        · exact e35 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · exact e36 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                            · exact e29 rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                                · exact e27 rfl
                                · exact e26 rfl
                                · exact e5 rfl
                              · exact e32 rfl
                              · exact e37 rfl
                            · exact e31 rfl
                        · exact e7 rfl
                      · exact e19 rfl
                      · exact e33 rfl
                  · exact e16 rfl
                  · exact e3 rfl
                · exact e1 rfl
                · exact e0 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e22 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e27 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e11 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e13 rfl
                                · exact e9 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e15 rfl
                                  · exact e14 rfl
                                  · exact e12 rfl
                              · exact e10 rfl
                            · exact e38 rfl
                            · exact e25 rfl
                          · exact e32 rfl
                        · exact e26 rfl
                        · exact e5 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                          · exact e35 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                              · exact e37 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                                  · exact e11 rfl
                                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                    · exact e13 rfl
                                    · exact e9 rfl
                                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                      · exact e15 rfl
                                      · exact e14 rfl
                                      · exact e12 rfl
                                  · exact e10 rfl
                                · exact e38 rfl
                                · exact e25 rfl
                              · exact e32 rfl
                            · exact e36 rfl
                            · exact e31 rfl
                          · exact e7 rfl
                        · exact e19 rfl
                        · exact e29 rfl
                    · exact e34 rfl
                    · exact e8 rfl
                  · exact e2 rfl
                  · exact e0 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                    · exact e35 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · exact e29 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e27 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e11 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e13 rfl
                                · exact e9 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e15 rfl
                                  · exact e14 rfl
                                  · exact e12 rfl
                              · exact e10 rfl
                            · exact e38 rfl
                            · exact e25 rfl
                          · exact e32 rfl
                        · exact e26 rfl
                        · exact e5 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e37 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a19 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27207.fin3 a2 with rfl | rfl | rfl
                              · exact e11 rfl
                              · rcases PEqualNP.Outside.L_lib_27207.fin3 a3 with rfl | rfl | rfl
                                · exact e13 rfl
                                · exact e9 rfl
                                · rcases PEqualNP.Outside.L_lib_27207.fin3 a4 with rfl | rfl | rfl
                                  · exact e15 rfl
                                  · exact e14 rfl
                                  · exact e12 rfl
                              · exact e10 rfl
                            · exact e38 rfl
                            · exact e25 rfl
                          · exact e32 rfl
                        · exact e36 rfl
                        · exact e31 rfl
                    · exact e7 rfl
                  · exact e19 rfl
                  · exact e33 rfl
            · exact e28 rfl
            · exact e24 rfl
        · exact e4 rfl
      · exact e20 rfl
      · rcases PEqualNP.Outside.L_lib_27207.fin3 a8 with rfl | rfl | rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
          · exact e24 rfl
          · exact e28 rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · exact e1 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e16 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e34 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e31 rfl
                        · exact e17 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e26 rfl
                            · exact e27 rfl
                            · exact e5 rfl
                          · exact e37 rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e33 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e36 rfl
                            · exact e35 rfl
                            · exact e7 rfl
                          · exact e17 rfl
                          · exact e31 rfl
                        · exact e29 rfl
                    · exact e8 rfl
                  · exact e3 rfl
                · exact e2 rfl
                · exact e22 rfl
              · exact e0 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e2 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e17 rfl
                        · exact e31 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e27 rfl
                            · exact e26 rfl
                            · exact e5 rfl
                          · exact e32 rfl
                          · exact e37 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e35 rfl
                            · exact e36 rfl
                            · exact e7 rfl
                          · exact e31 rfl
                        · exact e33 rfl
                        · exact e29 rfl
                    · exact e34 rfl
                    · exact e8 rfl
                  · exact e16 rfl
                  · exact e3 rfl
                · exact e22 rfl
              · exact e1 rfl
              · exact e0 rfl
            · exact e21 rfl
        · exact e23 rfl
        · rcases PEqualNP.Outside.L_lib_27207.fin3 a18 with rfl | rfl | rfl
          · rcases PEqualNP.Outside.L_lib_27207.fin3 a12 with rfl | rfl | rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · exact e1 rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · exact e16 rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · exact e34 rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e31 rfl
                        · exact e17 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · exact e32 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e26 rfl
                            · exact e27 rfl
                            · exact e5 rfl
                          · exact e37 rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · exact e33 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e36 rfl
                            · exact e35 rfl
                            · exact e7 rfl
                          · exact e17 rfl
                          · exact e31 rfl
                        · exact e29 rfl
                    · exact e8 rfl
                  · exact e3 rfl
                · exact e2 rfl
                · exact e22 rfl
              · exact e0 rfl
            · rcases PEqualNP.Outside.L_lib_27207.fin3 a0 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27207.fin3 a13 with rfl | rfl | rfl
                · exact e2 rfl
                · rcases PEqualNP.Outside.L_lib_27207.fin3 a5 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27207.fin3 a16 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27207.fin3 a11 with rfl | rfl | rfl
                      · exact e30 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                        · exact e17 rfl
                        · exact e31 rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a20 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a9 with rfl | rfl | rfl
                            · exact e27 rfl
                            · exact e26 rfl
                            · exact e5 rfl
                          · exact e32 rfl
                          · exact e37 rfl
                      · rcases PEqualNP.Outside.L_lib_27207.fin3 a14 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27207.fin3 a17 with rfl | rfl | rfl
                          · exact e17 rfl
                          · rcases PEqualNP.Outside.L_lib_27207.fin3 a15 with rfl | rfl | rfl
                            · exact e35 rfl
                            · exact e36 rfl
                            · exact e7 rfl
                          · exact e31 rfl
                        · exact e33 rfl
                        · exact e29 rfl
                    · exact e34 rfl
                    · exact e8 rfl
                  · exact e16 rfl
                  · exact e3 rfl
                · exact e22 rfl
              · exact e1 rfl
              · exact e0 rfl
            · exact e21 rfl
          · exact e28 rfl
          · exact e24 rfl
    · exact e6 rfl
