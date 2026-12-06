import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_27298 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 7), (0, 9), (0, 10), (0, 22), (0, 25), (1, 3), (1, 6), (1, 12), (1, 17), (1, 25), (2, 8), (2, 16), (2, 17), (2, 18), (2, 20), (3, 5), (3, 8), (3, 14), (3, 16), (3, 24), (4, 5), (4, 6), (4, 10), (4, 11), (4, 12), (4, 15), (4, 24), (5, 17), (5, 18), (5, 23), (5, 25), (6, 13), (6, 14), (7, 8), (7, 14), (7, 16), (8, 21), (8, 22), (9, 19), (9, 20), (10, 14), (10, 19), (11, 19), (11, 20), (11, 23), (11, 25), (12, 18), (12, 19), (12, 20), (12, 23), (13, 16), (13, 17), (13, 24), (14, 22), (15, 18), (15, 19), (15, 20), (15, 23), (18, 21), (18, 24), (20, 21), (20, 22), (24, 25)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E he
  subst E
  rintro ⟨col, proper⟩
  have e0_2 : col 0 ≠ col 2 := proper (0, 2) (by decide +kernel)
  have e0_9 : col 0 ≠ col 9 := proper (0, 9) (by decide +kernel)
  have e0_10 : col 0 ≠ col 10 := proper (0, 10) (by decide +kernel)
  have e0_25 : col 0 ≠ col 25 := proper (0, 25) (by decide +kernel)
  have e1_3 : col 1 ≠ col 3 := proper (1, 3) (by decide +kernel)
  have e1_6 : col 1 ≠ col 6 := proper (1, 6) (by decide +kernel)
  have e1_12 : col 1 ≠ col 12 := proper (1, 12) (by decide +kernel)
  have e1_17 : col 1 ≠ col 17 := proper (1, 17) (by decide +kernel)
  have e1_25 : col 1 ≠ col 25 := proper (1, 25) (by decide +kernel)
  have e2_8 : col 2 ≠ col 8 := proper (2, 8) (by decide +kernel)
  have e2_16 : col 2 ≠ col 16 := proper (2, 16) (by decide +kernel)
  have e2_17 : col 2 ≠ col 17 := proper (2, 17) (by decide +kernel)
  have e2_18 : col 2 ≠ col 18 := proper (2, 18) (by decide +kernel)
  have e2_20 : col 2 ≠ col 20 := proper (2, 20) (by decide +kernel)
  have e3_5 : col 3 ≠ col 5 := proper (3, 5) (by decide +kernel)
  have e3_8 : col 3 ≠ col 8 := proper (3, 8) (by decide +kernel)
  have e3_14 : col 3 ≠ col 14 := proper (3, 14) (by decide +kernel)
  have e3_16 : col 3 ≠ col 16 := proper (3, 16) (by decide +kernel)
  have e3_24 : col 3 ≠ col 24 := proper (3, 24) (by decide +kernel)
  have e4_5 : col 4 ≠ col 5 := proper (4, 5) (by decide +kernel)
  have e4_6 : col 4 ≠ col 6 := proper (4, 6) (by decide +kernel)
  have e4_10 : col 4 ≠ col 10 := proper (4, 10) (by decide +kernel)
  have e4_12 : col 4 ≠ col 12 := proper (4, 12) (by decide +kernel)
  have e4_24 : col 4 ≠ col 24 := proper (4, 24) (by decide +kernel)
  have e5_17 : col 5 ≠ col 17 := proper (5, 17) (by decide +kernel)
  have e5_18 : col 5 ≠ col 18 := proper (5, 18) (by decide +kernel)
  have e6_13 : col 6 ≠ col 13 := proper (6, 13) (by decide +kernel)
  have e6_14 : col 6 ≠ col 14 := proper (6, 14) (by decide +kernel)
  have e8_22 : col 8 ≠ col 22 := proper (8, 22) (by decide +kernel)
  have e9_19 : col 9 ≠ col 19 := proper (9, 19) (by decide +kernel)
  have e9_20 : col 9 ≠ col 20 := proper (9, 20) (by decide +kernel)
  have e10_14 : col 10 ≠ col 14 := proper (10, 14) (by decide +kernel)
  have e10_19 : col 10 ≠ col 19 := proper (10, 19) (by decide +kernel)
  have e12_18 : col 12 ≠ col 18 := proper (12, 18) (by decide +kernel)
  have e12_19 : col 12 ≠ col 19 := proper (12, 19) (by decide +kernel)
  have e12_20 : col 12 ≠ col 20 := proper (12, 20) (by decide +kernel)
  have e13_16 : col 13 ≠ col 16 := proper (13, 16) (by decide +kernel)
  have e13_17 : col 13 ≠ col 17 := proper (13, 17) (by decide +kernel)
  have e13_24 : col 13 ≠ col 24 := proper (13, 24) (by decide +kernel)
  have e14_22 : col 14 ≠ col 22 := proper (14, 22) (by decide +kernel)
  have e18_24 : col 18 ≠ col 24 := proper (18, 24) (by decide +kernel)
  have e20_22 : col 20 ≠ col 22 := proper (20, 22) (by decide +kernel)
  have e24_25 : col 24 ≠ col 25 := proper (24, 25) (by decide +kernel)
  have paletteExists : ∀ a b : Fin 3, a ≠ b →
      ∃ c : Fin 3, ∀ v : Fin 3, v = a ∨ v = b ∨ v = c := by decide +kernel
  obtain ⟨third, palette⟩ := paletteExists (col 1) (col 17) e1_17
  have h1 : col 1 = col 1 := rfl
  have h17 : col 17 = col 17 := rfl
  rcases palette (col 3) with h3 | h3 | h3
  · exact e1_3 (h1.trans h3.symm)
  · rcases palette (col 2) with h2 | h2 | h2
    · rcases palette (col 8) with h8 | h8 | h8
      · exact e2_8 (h2.trans h8.symm)
      · exact e3_8 (h3.trans h8.symm)
      · rcases palette (col 16) with h16 | h16 | h16
        · exact e2_16 (h2.trans h16.symm)
        · exact e3_16 (h3.trans h16.symm)
        · rcases palette (col 13) with h13 | h13 | h13
          · rcases palette (col 24) with h24 | h24 | h24
            · exact e13_24 (h13.trans h24.symm)
            · exact e3_24 (h3.trans h24.symm)
            · rcases palette (col 18) with h18 | h18 | h18
              · exact e2_18 (h2.trans h18.symm)
              · rcases palette (col 12) with h12 | h12 | h12
                · exact e1_12 (h1.trans h12.symm)
                · exact e12_18 (h12.trans h18.symm)
                · rcases palette (col 20) with h20 | h20 | h20
                  · exact e2_20 (h2.trans h20.symm)
                  · rcases palette (col 25) with h25 | h25 | h25
                    · exact e1_25 (h1.trans h25.symm)
                    · rcases palette (col 0) with h0 | h0 | h0
                      · exact e0_2 (h0.trans h2.symm)
                      · exact e0_25 (h0.trans h25.symm)
                      · rcases palette (col 9) with h9 | h9 | h9
                        · rcases palette (col 19) with h19 | h19 | h19
                          · exact e9_19 (h9.trans h19.symm)
                          · rcases palette (col 10) with h10 | h10 | h10
                            · rcases palette (col 4) with h4 | h4 | h4
                              · exact e4_10 (h4.trans h10.symm)
                              · rcases palette (col 14) with h14 | h14 | h14
                                · exact e10_14 (h10.trans h14.symm)
                                · exact e3_14 (h3.trans h14.symm)
                                · rcases palette (col 6) with h6 | h6 | h6
                                  · exact e6_13 (h6.trans h13.symm)
                                  · exact e4_6 (h4.trans h6.symm)
                                  · exact e6_14 (h6.trans h14.symm)
                              · exact e4_24 (h4.trans h24.symm)
                            · exact e10_19 (h10.trans h19.symm)
                            · exact e0_10 (h0.trans h10.symm)
                          · exact e12_19 (h12.trans h19.symm)
                        · exact e9_20 (h9.trans h20.symm)
                        · exact e0_9 (h0.trans h9.symm)
                    · exact e24_25 (h24.trans h25.symm)
                  · exact e12_20 (h12.trans h20.symm)
              · exact e18_24 (h18.trans h24.symm)
          · exact e13_17 (h13.trans h17.symm)
          · exact e13_16 (h13.trans h16.symm)
    · exact e2_17 (h2.trans h17.symm)
    · rcases palette (col 8) with h8 | h8 | h8
      · rcases palette (col 16) with h16 | h16 | h16
        · rcases palette (col 13) with h13 | h13 | h13
          · exact e13_16 (h13.trans h16.symm)
          · exact e13_17 (h13.trans h17.symm)
          · rcases palette (col 24) with h24 | h24 | h24
            · rcases palette (col 18) with h18 | h18 | h18
              · exact e18_24 (h18.trans h24.symm)
              · rcases palette (col 12) with h12 | h12 | h12
                · exact e1_12 (h1.trans h12.symm)
                · exact e12_18 (h12.trans h18.symm)
                · rcases palette (col 4) with h4 | h4 | h4
                  · exact e4_24 (h4.trans h24.symm)
                  · rcases palette (col 6) with h6 | h6 | h6
                    · exact e1_6 (h1.trans h6.symm)
                    · exact e4_6 (h4.trans h6.symm)
                    · exact e6_13 (h6.trans h13.symm)
                  · exact e4_12 (h4.trans h12.symm)
              · exact e2_18 (h2.trans h18.symm)
            · exact e3_24 (h3.trans h24.symm)
            · exact e13_24 (h13.trans h24.symm)
        · exact e3_16 (h3.trans h16.symm)
        · exact e2_16 (h2.trans h16.symm)
      · exact e3_8 (h3.trans h8.symm)
      · exact e2_8 (h2.trans h8.symm)
  · rcases palette (col 5) with h5 | h5 | h5
    · rcases palette (col 4) with h4 | h4 | h4
      · exact e4_5 (h4.trans h5.symm)
      · rcases palette (col 12) with h12 | h12 | h12
        · exact e1_12 (h1.trans h12.symm)
        · exact e4_12 (h4.trans h12.symm)
        · rcases palette (col 18) with h18 | h18 | h18
          · exact e5_18 (h5.trans h18.symm)
          · rcases palette (col 6) with h6 | h6 | h6
            · exact e1_6 (h1.trans h6.symm)
            · exact e4_6 (h4.trans h6.symm)
            · rcases palette (col 24) with h24 | h24 | h24
              · rcases palette (col 13) with h13 | h13 | h13
                · exact e13_24 (h13.trans h24.symm)
                · exact e13_17 (h13.trans h17.symm)
                · exact e6_13 (h6.trans h13.symm)
              · exact e18_24 (h18.trans h24.symm)
              · exact e3_24 (h3.trans h24.symm)
          · exact e12_18 (h12.trans h18.symm)
      · rcases palette (col 12) with h12 | h12 | h12
        · exact e1_12 (h1.trans h12.symm)
        · rcases palette (col 18) with h18 | h18 | h18
          · exact e5_18 (h5.trans h18.symm)
          · exact e12_18 (h12.trans h18.symm)
          · rcases palette (col 2) with h2 | h2 | h2
            · rcases palette (col 20) with h20 | h20 | h20
              · exact e2_20 (h2.trans h20.symm)
              · exact e12_20 (h12.trans h20.symm)
              · rcases palette (col 8) with h8 | h8 | h8
                · exact e2_8 (h2.trans h8.symm)
                · rcases palette (col 6) with h6 | h6 | h6
                  · exact e1_6 (h1.trans h6.symm)
                  · rcases palette (col 14) with h14 | h14 | h14
                    · rcases palette (col 22) with h22 | h22 | h22
                      · exact e14_22 (h14.trans h22.symm)
                      · exact e8_22 (h8.trans h22.symm)
                      · exact e20_22 (h20.trans h22.symm)
                    · exact e6_14 (h6.trans h14.symm)
                    · exact e3_14 (h3.trans h14.symm)
                  · exact e4_6 (h4.trans h6.symm)
                · exact e3_8 (h3.trans h8.symm)
            · exact e2_17 (h2.trans h17.symm)
            · exact e2_18 (h2.trans h18.symm)
        · exact e4_12 (h4.trans h12.symm)
    · exact e5_17 (h5.trans h17.symm)
    · exact e3_5 (h3.trans h5.symm)
