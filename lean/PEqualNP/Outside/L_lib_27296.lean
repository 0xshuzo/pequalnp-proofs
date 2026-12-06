import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27296

theorem fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

end PEqualNP.Outside.L_lib_27296

theorem PEqualNP.Outside.L_lib_27296 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 8), (0, 15), (0, 23), (1, 3), (1, 9), (1, 25), (2, 10), (2, 11), (2, 14), (2, 25), (3, 8), (3, 13), (3, 17), (3, 23), (4, 8), (4, 11), (4, 13), (4, 15), (4, 19), (4, 20), (5, 6), (5, 9), (5, 23), (5, 25), (6, 8), (6, 17), (6, 18), (7, 10), (7, 16), (7, 22), (7, 24), (8, 9), (9, 16), (10, 11), (10, 16), (10, 24), (11, 19), (11, 22), (12, 13), (12, 15), (12, 16), (12, 19), (13, 19), (13, 21), (13, 25), (14, 16), (14, 17), (14, 22), (14, 24), (15, 17), (15, 18), (16, 21), (16, 25), (17, 20), (18, 23), (19, 21), (20, 23), (21, 22)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, h⟩
  subst hE
  have e0 : col 0 ≠ col 8 := h (0, 8) (by simp)
  have e1 : col 0 ≠ col 15 := h (0, 15) (by simp)
  have e2 : col 0 ≠ col 23 := h (0, 23) (by simp)
  have e3 : col 1 ≠ col 3 := h (1, 3) (by simp)
  have e4 : col 1 ≠ col 9 := h (1, 9) (by simp)
  have e5 : col 1 ≠ col 25 := h (1, 25) (by simp)
  have e6 : col 2 ≠ col 10 := h (2, 10) (by simp)
  have e7 : col 2 ≠ col 11 := h (2, 11) (by simp)
  have e8 : col 2 ≠ col 14 := h (2, 14) (by simp)
  have e9 : col 2 ≠ col 25 := h (2, 25) (by simp)
  have e10 : col 3 ≠ col 8 := h (3, 8) (by simp)
  have e11 : col 3 ≠ col 13 := h (3, 13) (by simp)
  have e12 : col 3 ≠ col 17 := h (3, 17) (by simp)
  have e13 : col 3 ≠ col 23 := h (3, 23) (by simp)
  have e14 : col 4 ≠ col 8 := h (4, 8) (by simp)
  have e15 : col 4 ≠ col 11 := h (4, 11) (by simp)
  have e16 : col 4 ≠ col 13 := h (4, 13) (by simp)
  have e17 : col 4 ≠ col 15 := h (4, 15) (by simp)
  have e18 : col 4 ≠ col 19 := h (4, 19) (by simp)
  have e19 : col 4 ≠ col 20 := h (4, 20) (by simp)
  have e20 : col 5 ≠ col 6 := h (5, 6) (by simp)
  have e21 : col 5 ≠ col 9 := h (5, 9) (by simp)
  have e22 : col 5 ≠ col 23 := h (5, 23) (by simp)
  have e23 : col 5 ≠ col 25 := h (5, 25) (by simp)
  have e24 : col 6 ≠ col 8 := h (6, 8) (by simp)
  have e25 : col 6 ≠ col 17 := h (6, 17) (by simp)
  have e26 : col 6 ≠ col 18 := h (6, 18) (by simp)
  have e27 : col 7 ≠ col 10 := h (7, 10) (by simp)
  have e28 : col 7 ≠ col 16 := h (7, 16) (by simp)
  have e29 : col 7 ≠ col 22 := h (7, 22) (by simp)
  have e30 : col 7 ≠ col 24 := h (7, 24) (by simp)
  have e31 : col 8 ≠ col 9 := h (8, 9) (by simp)
  have e32 : col 9 ≠ col 16 := h (9, 16) (by simp)
  have e33 : col 10 ≠ col 11 := h (10, 11) (by simp)
  have e34 : col 10 ≠ col 16 := h (10, 16) (by simp)
  have e35 : col 10 ≠ col 24 := h (10, 24) (by simp)
  have e36 : col 11 ≠ col 19 := h (11, 19) (by simp)
  have e37 : col 11 ≠ col 22 := h (11, 22) (by simp)
  have e38 : col 12 ≠ col 13 := h (12, 13) (by simp)
  have e39 : col 12 ≠ col 15 := h (12, 15) (by simp)
  have e40 : col 12 ≠ col 16 := h (12, 16) (by simp)
  have e41 : col 12 ≠ col 19 := h (12, 19) (by simp)
  have e42 : col 13 ≠ col 19 := h (13, 19) (by simp)
  have e43 : col 13 ≠ col 21 := h (13, 21) (by simp)
  have e44 : col 13 ≠ col 25 := h (13, 25) (by simp)
  have e45 : col 14 ≠ col 16 := h (14, 16) (by simp)
  have e46 : col 14 ≠ col 17 := h (14, 17) (by simp)
  have e47 : col 14 ≠ col 22 := h (14, 22) (by simp)
  have e48 : col 14 ≠ col 24 := h (14, 24) (by simp)
  have e49 : col 15 ≠ col 17 := h (15, 17) (by simp)
  have e50 : col 15 ≠ col 18 := h (15, 18) (by simp)
  have e51 : col 16 ≠ col 21 := h (16, 21) (by simp)
  have e52 : col 16 ≠ col 25 := h (16, 25) (by simp)
  have e53 : col 17 ≠ col 20 := h (17, 20) (by simp)
  have e54 : col 18 ≠ col 23 := h (18, 23) (by simp)
  have e55 : col 19 ≠ col 21 := h (19, 21) (by simp)
  have e56 : col 20 ≠ col 23 := h (20, 23) (by simp)
  have e57 : col 21 ≠ col 22 := h (21, 22) (by simp)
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
  generalize col 21 = a21 at *
  generalize col 22 = a22 at *
  generalize col 23 = a23 at *
  generalize col 24 = a24 at *
  generalize col 25 = a25 at *
  rcases PEqualNP.Outside.L_lib_27296.fin3 a16 with rfl | rfl | rfl
  · rcases PEqualNP.Outside.L_lib_27296.fin3 a10 with rfl | rfl | rfl
    · exact e34 rfl
    · rcases PEqualNP.Outside.L_lib_27296.fin3 a7 with rfl | rfl | rfl
      · exact e28 rfl
      · exact e27 rfl
      · rcases PEqualNP.Outside.L_lib_27296.fin3 a24 with rfl | rfl | rfl
        · rcases PEqualNP.Outside.L_lib_27296.fin3 a11 with rfl | rfl | rfl
          · rcases PEqualNP.Outside.L_lib_27296.fin3 a2 with rfl | rfl | rfl
            · exact e7 rfl
            · exact e6 rfl
            · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
              · exact e45 rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a22 with rfl | rfl | rfl
                · exact e37 rfl
                · exact e47 rfl
                · exact e29 rfl
              · exact e8 rfl
          · exact e33 rfl
          · rcases PEqualNP.Outside.L_lib_27296.fin3 a2 with rfl | rfl | rfl
            · rcases PEqualNP.Outside.L_lib_27296.fin3 a4 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a19 with rfl | rfl | rfl
                · exact e18 rfl
                · rcases PEqualNP.Outside.L_lib_27296.fin3 a13 with rfl | rfl | rfl
                  · exact e16 rfl
                  · exact e42 rfl
                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a12 with rfl | rfl | rfl
                    · exact e40 rfl
                    · exact e41 rfl
                    · exact e38 rfl
                · exact e36 rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a19 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27296.fin3 a13 with rfl | rfl | rfl
                  · exact e42 rfl
                  · exact e16 rfl
                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a25 with rfl | rfl | rfl
                    · exact e9 rfl
                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a12 with rfl | rfl | rfl
                      · exact e40 rfl
                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a21 with rfl | rfl | rfl
                        · exact e51 rfl
                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a22 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a3 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a8 with rfl | rfl | rfl
                              · exact e10 rfl
                              · exact e14 rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a9 with rfl | rfl | rfl
                                · exact e32 rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a1 with rfl | rfl | rfl
                                  · exact e3 rfl
                                  · exact e4 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                    · exact e8 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · exact e12 rfl
                                      · exact e46 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                          · exact e1 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e13 rfl
                                            · exact e2 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                                · exact e20 rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e50 rfl
                                                  · exact e26 rfl
                                                  · exact e54 rfl
                                                · exact e24 rfl
                                              · exact e21 rfl
                                              · exact e22 rfl
                                          · exact e0 rfl
                                        · exact e17 rfl
                                        · exact e49 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · exact e12 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                          · exact e20 rfl
                                          · exact e21 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e13 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                                · exact e1 rfl
                                                · exact e17 rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e26 rfl
                                                  · exact e54 rfl
                                                  · exact e50 rfl
                                              · exact e2 rfl
                                              · exact e0 rfl
                                            · exact e22 rfl
                                        · exact e25 rfl
                                        · exact e24 rfl
                                      · exact e46 rfl
                                · exact e31 rfl
                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a8 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                · exact e8 rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · exact e49 rfl
                                    · exact e12 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                      · exact e24 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                        · exact e50 rfl
                                        · exact e26 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                            · exact e56 rfl
                                            · exact e19 rfl
                                            · exact e53 rfl
                                          · exact e13 rfl
                                          · exact e54 rfl
                                      · exact e25 rfl
                                  · exact e17 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                      · exact e0 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                        · exact e53 rfl
                                        · exact e19 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                            · exact e22 rfl
                                            · exact e23 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                              · exact e24 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                · exact e54 rfl
                                                · exact e26 rfl
                                                · exact e50 rfl
                                              · exact e20 rfl
                                          · exact e2 rfl
                                          · exact e56 rfl
                                      · exact e1 rfl
                                    · exact e12 rfl
                                    · exact e49 rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                    · exact e49 rfl
                                    · exact e17 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                      · exact e0 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                        · exact e53 rfl
                                        · exact e19 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                            · exact e22 rfl
                                            · exact e23 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                              · exact e24 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                · exact e54 rfl
                                                · exact e26 rfl
                                                · exact e50 rfl
                                              · exact e20 rfl
                                          · exact e2 rfl
                                          · exact e56 rfl
                                      · exact e1 rfl
                                  · exact e12 rfl
                                  · exact e46 rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a9 with rfl | rfl | rfl
                                · exact e32 rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                  · exact e8 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · exact e49 rfl
                                      · exact e12 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                        · exact e1 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e56 rfl
                                            · exact e2 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                                · exact e20 rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e50 rfl
                                                  · exact e26 rfl
                                                  · exact e54 rfl
                                                · exact e24 rfl
                                              · exact e21 rfl
                                              · exact e22 rfl
                                          · exact e19 rfl
                                          · exact e53 rfl
                                        · exact e0 rfl
                                    · exact e17 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · exact e25 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e54 rfl
                                            · exact e13 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                              · exact e53 rfl
                                              · exact e19 rfl
                                              · exact e56 rfl
                                          · exact e26 rfl
                                          · exact e50 rfl
                                        · exact e24 rfl
                                      · exact e12 rfl
                                      · exact e49 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                      · exact e49 rfl
                                      · exact e17 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · exact e25 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e54 rfl
                                            · exact e13 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                              · exact e53 rfl
                                              · exact e19 rfl
                                              · exact e56 rfl
                                          · exact e26 rfl
                                          · exact e50 rfl
                                        · exact e24 rfl
                                    · exact e12 rfl
                                    · exact e46 rfl
                                · exact e31 rfl
                            · exact e11 rfl
                          · exact e57 rfl
                          · exact e29 rfl
                        · exact e43 rfl
                      · exact e38 rfl
                    · exact e44 rfl
                · exact e18 rfl
                · exact e36 rfl
              · exact e15 rfl
            · exact e6 rfl
            · exact e7 rfl
        · exact e35 rfl
        · exact e30 rfl
    · rcases PEqualNP.Outside.L_lib_27296.fin3 a7 with rfl | rfl | rfl
      · exact e28 rfl
      · rcases PEqualNP.Outside.L_lib_27296.fin3 a24 with rfl | rfl | rfl
        · rcases PEqualNP.Outside.L_lib_27296.fin3 a11 with rfl | rfl | rfl
          · rcases PEqualNP.Outside.L_lib_27296.fin3 a2 with rfl | rfl | rfl
            · exact e7 rfl
            · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
              · exact e45 rfl
              · exact e8 rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a22 with rfl | rfl | rfl
                · exact e37 rfl
                · exact e29 rfl
                · exact e47 rfl
            · exact e6 rfl
          · rcases PEqualNP.Outside.L_lib_27296.fin3 a2 with rfl | rfl | rfl
            · rcases PEqualNP.Outside.L_lib_27296.fin3 a4 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a19 with rfl | rfl | rfl
                · exact e18 rfl
                · exact e36 rfl
                · rcases PEqualNP.Outside.L_lib_27296.fin3 a13 with rfl | rfl | rfl
                  · exact e16 rfl
                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a12 with rfl | rfl | rfl
                    · exact e40 rfl
                    · exact e38 rfl
                    · exact e41 rfl
                  · exact e42 rfl
              · exact e15 rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a19 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27296.fin3 a13 with rfl | rfl | rfl
                  · exact e42 rfl
                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a25 with rfl | rfl | rfl
                    · exact e9 rfl
                    · exact e44 rfl
                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a12 with rfl | rfl | rfl
                      · exact e40 rfl
                      · exact e38 rfl
                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a21 with rfl | rfl | rfl
                        · exact e51 rfl
                        · exact e43 rfl
                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a22 with rfl | rfl | rfl
                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a3 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a8 with rfl | rfl | rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a9 with rfl | rfl | rfl
                                · exact e32 rfl
                                · exact e31 rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a1 with rfl | rfl | rfl
                                  · exact e3 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                    · exact e8 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · exact e12 rfl
                                      · exact e46 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                          · exact e20 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e13 rfl
                                            · exact e22 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                                · exact e1 rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e26 rfl
                                                  · exact e50 rfl
                                                  · exact e54 rfl
                                                · exact e17 rfl
                                              · exact e0 rfl
                                              · exact e2 rfl
                                          · exact e21 rfl
                                        · exact e24 rfl
                                        · exact e25 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · exact e12 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                          · exact e1 rfl
                                          · exact e0 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e13 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                                · exact e20 rfl
                                                · exact e24 rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e50 rfl
                                                  · exact e54 rfl
                                                  · exact e26 rfl
                                              · exact e22 rfl
                                              · exact e21 rfl
                                            · exact e2 rfl
                                        · exact e49 rfl
                                        · exact e17 rfl
                                      · exact e46 rfl
                                  · exact e4 rfl
                              · exact e14 rfl
                            · exact e11 rfl
                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a8 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                · exact e8 rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                    · exact e49 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                      · exact e0 rfl
                                      · exact e1 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                        · exact e53 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                            · exact e22 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                              · exact e24 rfl
                                              · exact e20 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                · exact e54 rfl
                                                · exact e50 rfl
                                                · exact e26 rfl
                                            · exact e23 rfl
                                          · exact e56 rfl
                                          · exact e2 rfl
                                        · exact e19 rfl
                                    · exact e17 rfl
                                  · exact e46 rfl
                                  · exact e12 rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · exact e49 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                      · exact e24 rfl
                                      · exact e25 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                        · exact e50 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                            · exact e56 rfl
                                            · exact e53 rfl
                                            · exact e19 rfl
                                          · exact e54 rfl
                                          · exact e13 rfl
                                        · exact e26 rfl
                                    · exact e12 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                      · exact e0 rfl
                                      · exact e1 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                        · exact e53 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                            · exact e22 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                              · exact e24 rfl
                                              · exact e20 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                · exact e54 rfl
                                                · exact e50 rfl
                                                · exact e26 rfl
                                            · exact e23 rfl
                                          · exact e56 rfl
                                          · exact e2 rfl
                                        · exact e19 rfl
                                    · exact e49 rfl
                                    · exact e12 rfl
                                  · exact e17 rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a9 with rfl | rfl | rfl
                                · exact e32 rfl
                                · exact e31 rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                  · exact e8 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                      · exact e49 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · exact e25 rfl
                                        · exact e24 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e54 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                              · exact e53 rfl
                                              · exact e56 rfl
                                              · exact e19 rfl
                                            · exact e13 rfl
                                          · exact e50 rfl
                                          · exact e26 rfl
                                      · exact e17 rfl
                                    · exact e46 rfl
                                    · exact e12 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · exact e49 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                        · exact e1 rfl
                                        · exact e0 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e56 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                                · exact e20 rfl
                                                · exact e24 rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e50 rfl
                                                  · exact e54 rfl
                                                  · exact e26 rfl
                                              · exact e22 rfl
                                              · exact e21 rfl
                                            · exact e2 rfl
                                          · exact e53 rfl
                                          · exact e19 rfl
                                      · exact e12 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · exact e25 rfl
                                        · exact e24 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e54 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                              · exact e53 rfl
                                              · exact e56 rfl
                                              · exact e19 rfl
                                            · exact e13 rfl
                                          · exact e50 rfl
                                          · exact e26 rfl
                                      · exact e49 rfl
                                      · exact e12 rfl
                                    · exact e17 rfl
                              · exact e10 rfl
                          · exact e29 rfl
                          · exact e57 rfl
                  · exact e16 rfl
                · exact e36 rfl
                · exact e18 rfl
            · exact e7 rfl
            · exact e6 rfl
          · exact e33 rfl
        · exact e30 rfl
        · exact e35 rfl
      · exact e27 rfl
  · rcases PEqualNP.Outside.L_lib_27296.fin3 a10 with rfl | rfl | rfl
    · rcases PEqualNP.Outside.L_lib_27296.fin3 a7 with rfl | rfl | rfl
      · exact e27 rfl
      · exact e28 rfl
      · rcases PEqualNP.Outside.L_lib_27296.fin3 a24 with rfl | rfl | rfl
        · exact e35 rfl
        · rcases PEqualNP.Outside.L_lib_27296.fin3 a11 with rfl | rfl | rfl
          · exact e33 rfl
          · rcases PEqualNP.Outside.L_lib_27296.fin3 a2 with rfl | rfl | rfl
            · exact e6 rfl
            · exact e7 rfl
            · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a22 with rfl | rfl | rfl
                · exact e47 rfl
                · exact e37 rfl
                · exact e29 rfl
              · exact e45 rfl
              · exact e8 rfl
          · rcases PEqualNP.Outside.L_lib_27296.fin3 a2 with rfl | rfl | rfl
            · exact e6 rfl
            · rcases PEqualNP.Outside.L_lib_27296.fin3 a4 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a19 with rfl | rfl | rfl
                · exact e18 rfl
                · rcases PEqualNP.Outside.L_lib_27296.fin3 a13 with rfl | rfl | rfl
                  · exact e16 rfl
                  · exact e42 rfl
                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a25 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a12 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a21 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a22 with rfl | rfl | rfl
                          · exact e57 rfl
                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a3 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a8 with rfl | rfl | rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                  · exact e17 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · exact e12 rfl
                                    · exact e49 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                        · exact e26 rfl
                                        · exact e50 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · exact e13 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                            · exact e19 rfl
                                            · exact e56 rfl
                                            · exact e53 rfl
                                          · exact e54 rfl
                                      · exact e24 rfl
                                      · exact e25 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · exact e12 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                        · exact e19 rfl
                                        · exact e53 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · exact e2 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                            · exact e23 rfl
                                            · exact e22 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                · exact e26 rfl
                                                · exact e54 rfl
                                                · exact e50 rfl
                                              · exact e24 rfl
                                              · exact e20 rfl
                                          · exact e56 rfl
                                      · exact e0 rfl
                                      · exact e1 rfl
                                    · exact e49 rfl
                                · exact e8 rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                  · exact e12 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                    · exact e17 rfl
                                    · exact e49 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                        · exact e19 rfl
                                        · exact e53 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · exact e2 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                            · exact e23 rfl
                                            · exact e22 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                · exact e26 rfl
                                                · exact e54 rfl
                                                · exact e50 rfl
                                              · exact e24 rfl
                                              · exact e20 rfl
                                          · exact e56 rfl
                                      · exact e0 rfl
                                      · exact e1 rfl
                                  · exact e46 rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a9 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                    · exact e17 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · exact e12 rfl
                                      · exact e49 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                          · exact e19 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e2 rfl
                                            · exact e56 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                              · exact e21 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e26 rfl
                                                  · exact e50 rfl
                                                  · exact e54 rfl
                                                · exact e20 rfl
                                                · exact e24 rfl
                                              · exact e22 rfl
                                          · exact e53 rfl
                                        · exact e1 rfl
                                        · exact e0 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · exact e12 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                          · exact e26 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e13 rfl
                                            · exact e54 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                              · exact e19 rfl
                                              · exact e53 rfl
                                              · exact e56 rfl
                                          · exact e50 rfl
                                        · exact e25 rfl
                                        · exact e24 rfl
                                      · exact e49 rfl
                                  · exact e8 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · exact e12 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                      · exact e17 rfl
                                      · exact e49 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                          · exact e26 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e13 rfl
                                            · exact e54 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                              · exact e19 rfl
                                              · exact e53 rfl
                                              · exact e56 rfl
                                          · exact e50 rfl
                                        · exact e25 rfl
                                        · exact e24 rfl
                                    · exact e46 rfl
                                · exact e32 rfl
                                · exact e31 rfl
                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a8 with rfl | rfl | rfl
                              · exact e14 rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a9 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a1 with rfl | rfl | rfl
                                  · exact e4 rfl
                                  · exact e3 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · exact e46 rfl
                                      · exact e12 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                        · exact e17 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e2 rfl
                                            · exact e13 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                              · exact e21 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e26 rfl
                                                  · exact e50 rfl
                                                  · exact e54 rfl
                                                · exact e20 rfl
                                                · exact e24 rfl
                                              · exact e22 rfl
                                          · exact e1 rfl
                                          · exact e0 rfl
                                        · exact e49 rfl
                                    · exact e8 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · exact e25 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                          · exact e21 rfl
                                          · exact e20 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                              · exact e2 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                                · exact e17 rfl
                                                · exact e1 rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e54 rfl
                                                  · exact e26 rfl
                                                  · exact e50 rfl
                                              · exact e0 rfl
                                            · exact e13 rfl
                                            · exact e22 rfl
                                        · exact e24 rfl
                                      · exact e12 rfl
                                      · exact e46 rfl
                                · exact e32 rfl
                                · exact e31 rfl
                            · exact e11 rfl
                          · exact e29 rfl
                        · exact e51 rfl
                        · exact e43 rfl
                      · exact e40 rfl
                      · exact e38 rfl
                    · exact e9 rfl
                    · exact e44 rfl
                · exact e36 rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a19 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27296.fin3 a13 with rfl | rfl | rfl
                  · exact e42 rfl
                  · exact e16 rfl
                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a12 with rfl | rfl | rfl
                    · exact e41 rfl
                    · exact e40 rfl
                    · exact e38 rfl
                · exact e18 rfl
                · exact e36 rfl
              · exact e15 rfl
            · exact e7 rfl
        · exact e30 rfl
    · exact e34 rfl
    · rcases PEqualNP.Outside.L_lib_27296.fin3 a7 with rfl | rfl | rfl
      · rcases PEqualNP.Outside.L_lib_27296.fin3 a24 with rfl | rfl | rfl
        · exact e30 rfl
        · rcases PEqualNP.Outside.L_lib_27296.fin3 a11 with rfl | rfl | rfl
          · rcases PEqualNP.Outside.L_lib_27296.fin3 a2 with rfl | rfl | rfl
            · exact e7 rfl
            · rcases PEqualNP.Outside.L_lib_27296.fin3 a4 with rfl | rfl | rfl
              · exact e15 rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a19 with rfl | rfl | rfl
                · exact e36 rfl
                · exact e18 rfl
                · rcases PEqualNP.Outside.L_lib_27296.fin3 a13 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a12 with rfl | rfl | rfl
                    · exact e38 rfl
                    · exact e40 rfl
                    · exact e41 rfl
                  · exact e16 rfl
                  · exact e42 rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a19 with rfl | rfl | rfl
                · exact e36 rfl
                · rcases PEqualNP.Outside.L_lib_27296.fin3 a13 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a25 with rfl | rfl | rfl
                    · exact e44 rfl
                    · exact e9 rfl
                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a12 with rfl | rfl | rfl
                      · exact e38 rfl
                      · exact e40 rfl
                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a21 with rfl | rfl | rfl
                        · exact e43 rfl
                        · exact e51 rfl
                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a22 with rfl | rfl | rfl
                          · exact e29 rfl
                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a3 with rfl | rfl | rfl
                            · exact e11 rfl
                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a8 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a9 with rfl | rfl | rfl
                                · exact e31 rfl
                                · exact e32 rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a1 with rfl | rfl | rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · exact e46 rfl
                                      · exact e12 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · exact e24 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e22 rfl
                                            · exact e13 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                              · exact e0 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e50 rfl
                                                  · exact e26 rfl
                                                  · exact e54 rfl
                                                · exact e1 rfl
                                                · exact e17 rfl
                                              · exact e2 rfl
                                          · exact e20 rfl
                                          · exact e21 rfl
                                        · exact e25 rfl
                                    · exact e8 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                        · exact e49 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                          · exact e0 rfl
                                          · exact e1 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                              · exact e22 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                                · exact e24 rfl
                                                · exact e20 rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e54 rfl
                                                  · exact e50 rfl
                                                  · exact e26 rfl
                                              · exact e21 rfl
                                            · exact e13 rfl
                                            · exact e2 rfl
                                        · exact e17 rfl
                                      · exact e12 rfl
                                      · exact e46 rfl
                                  · exact e3 rfl
                                  · exact e4 rfl
                              · exact e10 rfl
                              · exact e14 rfl
                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a8 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a9 with rfl | rfl | rfl
                                · exact e31 rfl
                                · exact e32 rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · exact e46 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · exact e24 rfl
                                        · exact e25 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                          · exact e50 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                              · exact e56 rfl
                                              · exact e53 rfl
                                              · exact e19 rfl
                                            · exact e54 rfl
                                            · exact e13 rfl
                                          · exact e26 rfl
                                      · exact e49 rfl
                                      · exact e17 rfl
                                    · exact e12 rfl
                                  · exact e8 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · exact e49 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · exact e24 rfl
                                        · exact e25 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                          · exact e50 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                              · exact e56 rfl
                                              · exact e53 rfl
                                              · exact e19 rfl
                                            · exact e54 rfl
                                            · exact e13 rfl
                                          · exact e26 rfl
                                      · exact e12 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                        · exact e0 rfl
                                        · exact e1 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                          · exact e53 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                              · exact e22 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                                · exact e24 rfl
                                                · exact e20 rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e54 rfl
                                                  · exact e50 rfl
                                                  · exact e26 rfl
                                              · exact e21 rfl
                                            · exact e56 rfl
                                            · exact e2 rfl
                                          · exact e19 rfl
                                      · exact e49 rfl
                                      · exact e12 rfl
                                    · exact e17 rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                  · exact e46 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                      · exact e1 rfl
                                      · exact e0 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · exact e56 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                              · exact e20 rfl
                                              · exact e24 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                · exact e50 rfl
                                                · exact e54 rfl
                                                · exact e26 rfl
                                            · exact e22 rfl
                                            · exact e23 rfl
                                          · exact e2 rfl
                                        · exact e53 rfl
                                        · exact e19 rfl
                                    · exact e49 rfl
                                    · exact e17 rfl
                                  · exact e12 rfl
                                · exact e8 rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · exact e49 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                      · exact e1 rfl
                                      · exact e0 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · exact e56 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                              · exact e20 rfl
                                              · exact e24 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                · exact e50 rfl
                                                · exact e54 rfl
                                                · exact e26 rfl
                                            · exact e22 rfl
                                            · exact e23 rfl
                                          · exact e2 rfl
                                        · exact e53 rfl
                                        · exact e19 rfl
                                    · exact e12 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                      · exact e25 rfl
                                      · exact e24 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · exact e54 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                            · exact e53 rfl
                                            · exact e56 rfl
                                            · exact e19 rfl
                                          · exact e13 rfl
                                        · exact e50 rfl
                                        · exact e26 rfl
                                    · exact e49 rfl
                                    · exact e12 rfl
                                  · exact e17 rfl
                              · exact e10 rfl
                          · exact e57 rfl
                  · exact e42 rfl
                  · exact e16 rfl
                · exact e18 rfl
            · exact e6 rfl
          · rcases PEqualNP.Outside.L_lib_27296.fin3 a2 with rfl | rfl | rfl
            · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
              · exact e8 rfl
              · exact e45 rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a22 with rfl | rfl | rfl
                · exact e29 rfl
                · exact e37 rfl
                · exact e47 rfl
            · exact e7 rfl
            · exact e6 rfl
          · exact e33 rfl
        · exact e35 rfl
      · exact e28 rfl
      · exact e27 rfl
  · rcases PEqualNP.Outside.L_lib_27296.fin3 a10 with rfl | rfl | rfl
    · rcases PEqualNP.Outside.L_lib_27296.fin3 a7 with rfl | rfl | rfl
      · exact e27 rfl
      · rcases PEqualNP.Outside.L_lib_27296.fin3 a24 with rfl | rfl | rfl
        · exact e35 rfl
        · exact e30 rfl
        · rcases PEqualNP.Outside.L_lib_27296.fin3 a11 with rfl | rfl | rfl
          · exact e33 rfl
          · rcases PEqualNP.Outside.L_lib_27296.fin3 a2 with rfl | rfl | rfl
            · exact e6 rfl
            · exact e7 rfl
            · rcases PEqualNP.Outside.L_lib_27296.fin3 a4 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a19 with rfl | rfl | rfl
                · exact e18 rfl
                · exact e36 rfl
                · rcases PEqualNP.Outside.L_lib_27296.fin3 a13 with rfl | rfl | rfl
                  · exact e16 rfl
                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a25 with rfl | rfl | rfl
                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a12 with rfl | rfl | rfl
                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a21 with rfl | rfl | rfl
                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a22 with rfl | rfl | rfl
                          · exact e57 rfl
                          · exact e29 rfl
                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a3 with rfl | rfl | rfl
                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a8 with rfl | rfl | rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a9 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                    · exact e17 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · exact e12 rfl
                                      · exact e49 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                          · exact e26 rfl
                                          · exact e50 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e13 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                              · exact e19 rfl
                                              · exact e56 rfl
                                              · exact e53 rfl
                                            · exact e54 rfl
                                        · exact e24 rfl
                                        · exact e25 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · exact e12 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                          · exact e19 rfl
                                          · exact e53 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e2 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                              · exact e21 rfl
                                              · exact e22 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e26 rfl
                                                  · exact e54 rfl
                                                  · exact e50 rfl
                                                · exact e24 rfl
                                                · exact e20 rfl
                                            · exact e56 rfl
                                        · exact e0 rfl
                                        · exact e1 rfl
                                      · exact e49 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · exact e12 rfl
                                    · exact e46 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                      · exact e17 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                          · exact e26 rfl
                                          · exact e50 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e13 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                              · exact e19 rfl
                                              · exact e56 rfl
                                              · exact e53 rfl
                                            · exact e54 rfl
                                        · exact e24 rfl
                                        · exact e25 rfl
                                      · exact e49 rfl
                                  · exact e8 rfl
                                · exact e31 rfl
                                · exact e32 rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                  · exact e17 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · exact e12 rfl
                                    · exact e49 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                        · exact e19 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · exact e2 rfl
                                          · exact e56 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                            · exact e23 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                · exact e26 rfl
                                                · exact e50 rfl
                                                · exact e54 rfl
                                              · exact e20 rfl
                                              · exact e24 rfl
                                            · exact e22 rfl
                                        · exact e53 rfl
                                      · exact e1 rfl
                                      · exact e0 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · exact e12 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                        · exact e26 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · exact e13 rfl
                                          · exact e54 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                            · exact e19 rfl
                                            · exact e53 rfl
                                            · exact e56 rfl
                                        · exact e50 rfl
                                      · exact e25 rfl
                                      · exact e24 rfl
                                    · exact e49 rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                  · exact e12 rfl
                                  · exact e46 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                    · exact e17 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                        · exact e19 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · exact e2 rfl
                                          · exact e56 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                            · exact e23 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                · exact e26 rfl
                                                · exact e50 rfl
                                                · exact e54 rfl
                                              · exact e20 rfl
                                              · exact e24 rfl
                                            · exact e22 rfl
                                        · exact e53 rfl
                                      · exact e1 rfl
                                      · exact e0 rfl
                                    · exact e49 rfl
                                · exact e8 rfl
                            · exact e11 rfl
                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a8 with rfl | rfl | rfl
                              · exact e14 rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a9 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a1 with rfl | rfl | rfl
                                  · exact e4 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · exact e46 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                        · exact e17 rfl
                                        · exact e49 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e2 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                              · exact e21 rfl
                                              · exact e22 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e26 rfl
                                                  · exact e54 rfl
                                                  · exact e50 rfl
                                                · exact e24 rfl
                                                · exact e20 rfl
                                            · exact e13 rfl
                                          · exact e0 rfl
                                          · exact e1 rfl
                                      · exact e12 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · exact e25 rfl
                                        · exact e24 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                          · exact e21 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                              · exact e2 rfl
                                              · exact e0 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                                · exact e17 rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e54 rfl
                                                  · exact e50 rfl
                                                  · exact e26 rfl
                                                · exact e1 rfl
                                            · exact e22 rfl
                                            · exact e13 rfl
                                          · exact e20 rfl
                                      · exact e46 rfl
                                      · exact e12 rfl
                                    · exact e8 rfl
                                  · exact e3 rfl
                                · exact e31 rfl
                                · exact e32 rfl
                              · exact e10 rfl
                        · exact e43 rfl
                        · exact e51 rfl
                      · exact e38 rfl
                      · exact e40 rfl
                    · exact e44 rfl
                    · exact e9 rfl
                  · exact e42 rfl
              · exact e15 rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a19 with rfl | rfl | rfl
                · rcases PEqualNP.Outside.L_lib_27296.fin3 a13 with rfl | rfl | rfl
                  · exact e42 rfl
                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a12 with rfl | rfl | rfl
                    · exact e41 rfl
                    · exact e38 rfl
                    · exact e40 rfl
                  · exact e16 rfl
                · exact e36 rfl
                · exact e18 rfl
          · rcases PEqualNP.Outside.L_lib_27296.fin3 a2 with rfl | rfl | rfl
            · exact e6 rfl
            · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a22 with rfl | rfl | rfl
                · exact e47 rfl
                · exact e29 rfl
                · exact e37 rfl
              · exact e8 rfl
              · exact e45 rfl
            · exact e7 rfl
      · exact e28 rfl
    · rcases PEqualNP.Outside.L_lib_27296.fin3 a7 with rfl | rfl | rfl
      · rcases PEqualNP.Outside.L_lib_27296.fin3 a24 with rfl | rfl | rfl
        · exact e30 rfl
        · exact e35 rfl
        · rcases PEqualNP.Outside.L_lib_27296.fin3 a11 with rfl | rfl | rfl
          · rcases PEqualNP.Outside.L_lib_27296.fin3 a2 with rfl | rfl | rfl
            · exact e7 rfl
            · exact e6 rfl
            · rcases PEqualNP.Outside.L_lib_27296.fin3 a4 with rfl | rfl | rfl
              · exact e15 rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a19 with rfl | rfl | rfl
                · exact e36 rfl
                · exact e18 rfl
                · rcases PEqualNP.Outside.L_lib_27296.fin3 a13 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a25 with rfl | rfl | rfl
                    · exact e44 rfl
                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a12 with rfl | rfl | rfl
                      · exact e38 rfl
                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a21 with rfl | rfl | rfl
                        · exact e43 rfl
                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a22 with rfl | rfl | rfl
                          · exact e29 rfl
                          · exact e57 rfl
                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a3 with rfl | rfl | rfl
                            · exact e11 rfl
                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a8 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a9 with rfl | rfl | rfl
                                · exact e31 rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · exact e46 rfl
                                    · exact e12 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · exact e24 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                          · exact e50 rfl
                                          · exact e26 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                              · exact e56 rfl
                                              · exact e19 rfl
                                              · exact e53 rfl
                                            · exact e13 rfl
                                            · exact e54 rfl
                                        · exact e25 rfl
                                      · exact e17 rfl
                                      · exact e49 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · exact e49 rfl
                                      · exact e12 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · exact e24 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                          · exact e50 rfl
                                          · exact e26 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                              · exact e56 rfl
                                              · exact e19 rfl
                                              · exact e53 rfl
                                            · exact e13 rfl
                                            · exact e54 rfl
                                        · exact e25 rfl
                                    · exact e17 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                        · exact e0 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                          · exact e53 rfl
                                          · exact e19 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                              · exact e22 rfl
                                              · exact e21 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                                · exact e24 rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e54 rfl
                                                  · exact e26 rfl
                                                  · exact e50 rfl
                                                · exact e20 rfl
                                            · exact e2 rfl
                                            · exact e56 rfl
                                        · exact e1 rfl
                                      · exact e12 rfl
                                      · exact e49 rfl
                                  · exact e8 rfl
                                · exact e32 rfl
                              · exact e10 rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                  · exact e46 rfl
                                  · exact e12 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                      · exact e1 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · exact e56 rfl
                                          · exact e2 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                              · exact e20 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                · exact e50 rfl
                                                · exact e26 rfl
                                                · exact e54 rfl
                                              · exact e24 rfl
                                            · exact e23 rfl
                                            · exact e22 rfl
                                        · exact e19 rfl
                                        · exact e53 rfl
                                      · exact e0 rfl
                                    · exact e17 rfl
                                    · exact e49 rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · exact e49 rfl
                                    · exact e12 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                      · exact e1 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · exact e56 rfl
                                          · exact e2 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                              · exact e20 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                · exact e50 rfl
                                                · exact e26 rfl
                                                · exact e54 rfl
                                              · exact e24 rfl
                                            · exact e23 rfl
                                            · exact e22 rfl
                                        · exact e19 rfl
                                        · exact e53 rfl
                                      · exact e0 rfl
                                  · exact e17 rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                      · exact e25 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                          · exact e54 rfl
                                          · exact e13 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a20 with rfl | rfl | rfl
                                            · exact e53 rfl
                                            · exact e19 rfl
                                            · exact e56 rfl
                                        · exact e26 rfl
                                        · exact e50 rfl
                                      · exact e24 rfl
                                    · exact e12 rfl
                                    · exact e49 rfl
                                · exact e8 rfl
                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a8 with rfl | rfl | rfl
                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a9 with rfl | rfl | rfl
                                · exact e31 rfl
                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a1 with rfl | rfl | rfl
                                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · exact e46 rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                        · exact e24 rfl
                                        · exact e25 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · exact e22 rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                              · exact e0 rfl
                                              · exact e2 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e50 rfl
                                                  · exact e54 rfl
                                                  · exact e26 rfl
                                                · exact e17 rfl
                                                · exact e1 rfl
                                            · exact e13 rfl
                                          · exact e21 rfl
                                          · exact e20 rfl
                                      · exact e12 rfl
                                    · rcases PEqualNP.Outside.L_lib_27296.fin3 a17 with rfl | rfl | rfl
                                      · rcases PEqualNP.Outside.L_lib_27296.fin3 a15 with rfl | rfl | rfl
                                        · exact e49 rfl
                                        · exact e17 rfl
                                        · rcases PEqualNP.Outside.L_lib_27296.fin3 a0 with rfl | rfl | rfl
                                          · exact e0 rfl
                                          · rcases PEqualNP.Outside.L_lib_27296.fin3 a23 with rfl | rfl | rfl
                                            · rcases PEqualNP.Outside.L_lib_27296.fin3 a5 with rfl | rfl | rfl
                                              · exact e22 rfl
                                              · exact e21 rfl
                                              · rcases PEqualNP.Outside.L_lib_27296.fin3 a6 with rfl | rfl | rfl
                                                · exact e24 rfl
                                                · rcases PEqualNP.Outside.L_lib_27296.fin3 a18 with rfl | rfl | rfl
                                                  · exact e54 rfl
                                                  · exact e26 rfl
                                                  · exact e50 rfl
                                                · exact e20 rfl
                                            · exact e2 rfl
                                            · exact e13 rfl
                                          · exact e1 rfl
                                      · exact e46 rfl
                                      · exact e12 rfl
                                    · exact e8 rfl
                                  · exact e4 rfl
                                  · exact e3 rfl
                                · exact e32 rfl
                              · exact e14 rfl
                              · exact e10 rfl
                        · exact e51 rfl
                      · exact e40 rfl
                    · exact e9 rfl
                  · exact e16 rfl
                  · exact e42 rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a19 with rfl | rfl | rfl
                · exact e36 rfl
                · rcases PEqualNP.Outside.L_lib_27296.fin3 a13 with rfl | rfl | rfl
                  · rcases PEqualNP.Outside.L_lib_27296.fin3 a12 with rfl | rfl | rfl
                    · exact e38 rfl
                    · exact e41 rfl
                    · exact e40 rfl
                  · exact e42 rfl
                  · exact e16 rfl
                · exact e18 rfl
          · exact e33 rfl
          · rcases PEqualNP.Outside.L_lib_27296.fin3 a2 with rfl | rfl | rfl
            · rcases PEqualNP.Outside.L_lib_27296.fin3 a14 with rfl | rfl | rfl
              · exact e8 rfl
              · rcases PEqualNP.Outside.L_lib_27296.fin3 a22 with rfl | rfl | rfl
                · exact e29 rfl
                · exact e47 rfl
                · exact e37 rfl
              · exact e45 rfl
            · exact e6 rfl
            · exact e7 rfl
      · exact e27 rfl
      · exact e28 rfl
    · exact e34 rfl
