import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26325 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 3), (2, 4), (2, 6), (2, 7), (3, 4), (3, 5), (3, 9), (4, 5), (4, 8), (5, 9), (6, 7), (7, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have e_0_5 : col 0 ≠ col 5 := hcol (0, 5) (by simp)
  have e_0_6 : col 0 ≠ col 6 := hcol (0, 6) (by simp)
  have e_0_8 : col 0 ≠ col 8 := hcol (0, 8) (by simp)
  have e_1_7 : col 1 ≠ col 7 := hcol (1, 7) (by simp)
  have e_1_8 : col 1 ≠ col 8 := hcol (1, 8) (by simp)
  have e_1_9 : col 1 ≠ col 9 := hcol (1, 9) (by simp)
  have e_2_3 : col 2 ≠ col 3 := hcol (2, 3) (by simp)
  have e_2_4 : col 2 ≠ col 4 := hcol (2, 4) (by simp)
  have e_2_6 : col 2 ≠ col 6 := hcol (2, 6) (by simp)
  have e_2_7 : col 2 ≠ col 7 := hcol (2, 7) (by simp)
  have e_3_4 : col 3 ≠ col 4 := hcol (3, 4) (by simp)
  have e_3_5 : col 3 ≠ col 5 := hcol (3, 5) (by simp)
  have e_3_9 : col 3 ≠ col 9 := hcol (3, 9) (by simp)
  have e_4_5 : col 4 ≠ col 5 := hcol (4, 5) (by simp)
  have e_4_8 : col 4 ≠ col 8 := hcol (4, 8) (by simp)
  have e_5_9 : col 5 ≠ col 9 := hcol (5, 9) (by simp)
  have e_6_7 : col 6 ≠ col 7 := hcol (6, 7) (by simp)
  have e_7_9 : col 7 ≠ col 9 := hcol (7, 9) (by simp)
  rcases fin3 (col 2) with c2 | c2 | c2
  · rcases fin3 (col 3) with c3 | c3 | c3
    · exact e_2_3 (c2.trans c3.symm)
    · rcases fin3 (col 4) with c4 | c4 | c4
      · exact e_2_4 (c2.trans c4.symm)
      · exact e_3_4 (c3.trans c4.symm)
      · rcases fin3 (col 5) with c5 | c5 | c5
        · rcases fin3 (col 9) with c9 | c9 | c9
          · exact e_5_9 (c5.trans c9.symm)
          · exact e_3_9 (c3.trans c9.symm)
          · rcases fin3 (col 7) with c7 | c7 | c7
            · exact e_2_7 (c2.trans c7.symm)
            · rcases fin3 (col 1) with c1 | c1 | c1
              · rcases fin3 (col 6) with c6 | c6 | c6
                · exact e_2_6 (c2.trans c6.symm)
                · exact e_6_7 (c6.trans c7.symm)
                · rcases fin3 (col 0) with c0 | c0 | c0
                  · exact e_0_5 (c0.trans c5.symm)
                  · rcases fin3 (col 8) with c8 | c8 | c8
                    · exact e_1_8 (c1.trans c8.symm)
                    · exact e_0_8 (c0.trans c8.symm)
                    · exact e_4_8 (c4.trans c8.symm)
                  · exact e_0_6 (c0.trans c6.symm)
              · exact e_1_7 (c1.trans c7.symm)
              · exact e_1_9 (c1.trans c9.symm)
            · exact e_7_9 (c7.trans c9.symm)
        · exact e_3_5 (c3.trans c5.symm)
        · exact e_4_5 (c4.trans c5.symm)
    · rcases fin3 (col 4) with c4 | c4 | c4
      · exact e_2_4 (c2.trans c4.symm)
      · rcases fin3 (col 5) with c5 | c5 | c5
        · rcases fin3 (col 9) with c9 | c9 | c9
          · exact e_5_9 (c5.trans c9.symm)
          · rcases fin3 (col 7) with c7 | c7 | c7
            · exact e_2_7 (c2.trans c7.symm)
            · exact e_7_9 (c7.trans c9.symm)
            · rcases fin3 (col 1) with c1 | c1 | c1
              · rcases fin3 (col 6) with c6 | c6 | c6
                · exact e_2_6 (c2.trans c6.symm)
                · rcases fin3 (col 0) with c0 | c0 | c0
                  · exact e_0_5 (c0.trans c5.symm)
                  · exact e_0_6 (c0.trans c6.symm)
                  · rcases fin3 (col 8) with c8 | c8 | c8
                    · exact e_1_8 (c1.trans c8.symm)
                    · exact e_4_8 (c4.trans c8.symm)
                    · exact e_0_8 (c0.trans c8.symm)
                · exact e_6_7 (c6.trans c7.symm)
              · exact e_1_9 (c1.trans c9.symm)
              · exact e_1_7 (c1.trans c7.symm)
          · exact e_3_9 (c3.trans c9.symm)
        · exact e_4_5 (c4.trans c5.symm)
        · exact e_3_5 (c3.trans c5.symm)
      · exact e_3_4 (c3.trans c4.symm)
  · rcases fin3 (col 3) with c3 | c3 | c3
    · rcases fin3 (col 4) with c4 | c4 | c4
      · exact e_3_4 (c3.trans c4.symm)
      · exact e_2_4 (c2.trans c4.symm)
      · rcases fin3 (col 5) with c5 | c5 | c5
        · exact e_3_5 (c3.trans c5.symm)
        · rcases fin3 (col 9) with c9 | c9 | c9
          · exact e_3_9 (c3.trans c9.symm)
          · exact e_5_9 (c5.trans c9.symm)
          · rcases fin3 (col 7) with c7 | c7 | c7
            · rcases fin3 (col 1) with c1 | c1 | c1
              · exact e_1_7 (c1.trans c7.symm)
              · rcases fin3 (col 6) with c6 | c6 | c6
                · exact e_6_7 (c6.trans c7.symm)
                · exact e_2_6 (c2.trans c6.symm)
                · rcases fin3 (col 0) with c0 | c0 | c0
                  · rcases fin3 (col 8) with c8 | c8 | c8
                    · exact e_0_8 (c0.trans c8.symm)
                    · exact e_1_8 (c1.trans c8.symm)
                    · exact e_4_8 (c4.trans c8.symm)
                  · exact e_0_5 (c0.trans c5.symm)
                  · exact e_0_6 (c0.trans c6.symm)
              · exact e_1_9 (c1.trans c9.symm)
            · exact e_2_7 (c2.trans c7.symm)
            · exact e_7_9 (c7.trans c9.symm)
        · exact e_4_5 (c4.trans c5.symm)
    · exact e_2_3 (c2.trans c3.symm)
    · rcases fin3 (col 4) with c4 | c4 | c4
      · rcases fin3 (col 5) with c5 | c5 | c5
        · exact e_4_5 (c4.trans c5.symm)
        · rcases fin3 (col 9) with c9 | c9 | c9
          · rcases fin3 (col 7) with c7 | c7 | c7
            · exact e_7_9 (c7.trans c9.symm)
            · exact e_2_7 (c2.trans c7.symm)
            · rcases fin3 (col 1) with c1 | c1 | c1
              · exact e_1_9 (c1.trans c9.symm)
              · rcases fin3 (col 6) with c6 | c6 | c6
                · rcases fin3 (col 0) with c0 | c0 | c0
                  · exact e_0_6 (c0.trans c6.symm)
                  · exact e_0_5 (c0.trans c5.symm)
                  · rcases fin3 (col 8) with c8 | c8 | c8
                    · exact e_4_8 (c4.trans c8.symm)
                    · exact e_1_8 (c1.trans c8.symm)
                    · exact e_0_8 (c0.trans c8.symm)
                · exact e_2_6 (c2.trans c6.symm)
                · exact e_6_7 (c6.trans c7.symm)
              · exact e_1_7 (c1.trans c7.symm)
          · exact e_5_9 (c5.trans c9.symm)
          · exact e_3_9 (c3.trans c9.symm)
        · exact e_3_5 (c3.trans c5.symm)
      · exact e_2_4 (c2.trans c4.symm)
      · exact e_3_4 (c3.trans c4.symm)
  · rcases fin3 (col 3) with c3 | c3 | c3
    · rcases fin3 (col 4) with c4 | c4 | c4
      · exact e_3_4 (c3.trans c4.symm)
      · rcases fin3 (col 5) with c5 | c5 | c5
        · exact e_3_5 (c3.trans c5.symm)
        · exact e_4_5 (c4.trans c5.symm)
        · rcases fin3 (col 9) with c9 | c9 | c9
          · exact e_3_9 (c3.trans c9.symm)
          · rcases fin3 (col 7) with c7 | c7 | c7
            · rcases fin3 (col 1) with c1 | c1 | c1
              · exact e_1_7 (c1.trans c7.symm)
              · exact e_1_9 (c1.trans c9.symm)
              · rcases fin3 (col 6) with c6 | c6 | c6
                · exact e_6_7 (c6.trans c7.symm)
                · rcases fin3 (col 0) with c0 | c0 | c0
                  · rcases fin3 (col 8) with c8 | c8 | c8
                    · exact e_0_8 (c0.trans c8.symm)
                    · exact e_4_8 (c4.trans c8.symm)
                    · exact e_1_8 (c1.trans c8.symm)
                  · exact e_0_6 (c0.trans c6.symm)
                  · exact e_0_5 (c0.trans c5.symm)
                · exact e_2_6 (c2.trans c6.symm)
            · exact e_7_9 (c7.trans c9.symm)
            · exact e_2_7 (c2.trans c7.symm)
          · exact e_5_9 (c5.trans c9.symm)
      · exact e_2_4 (c2.trans c4.symm)
    · rcases fin3 (col 4) with c4 | c4 | c4
      · rcases fin3 (col 5) with c5 | c5 | c5
        · exact e_4_5 (c4.trans c5.symm)
        · exact e_3_5 (c3.trans c5.symm)
        · rcases fin3 (col 9) with c9 | c9 | c9
          · rcases fin3 (col 7) with c7 | c7 | c7
            · exact e_7_9 (c7.trans c9.symm)
            · rcases fin3 (col 1) with c1 | c1 | c1
              · exact e_1_9 (c1.trans c9.symm)
              · exact e_1_7 (c1.trans c7.symm)
              · rcases fin3 (col 6) with c6 | c6 | c6
                · rcases fin3 (col 0) with c0 | c0 | c0
                  · exact e_0_6 (c0.trans c6.symm)
                  · rcases fin3 (col 8) with c8 | c8 | c8
                    · exact e_4_8 (c4.trans c8.symm)
                    · exact e_0_8 (c0.trans c8.symm)
                    · exact e_1_8 (c1.trans c8.symm)
                  · exact e_0_5 (c0.trans c5.symm)
                · exact e_6_7 (c6.trans c7.symm)
                · exact e_2_6 (c2.trans c6.symm)
            · exact e_2_7 (c2.trans c7.symm)
          · exact e_3_9 (c3.trans c9.symm)
          · exact e_5_9 (c5.trans c9.symm)
      · exact e_3_4 (c3.trans c4.symm)
      · exact e_2_4 (c2.trans c4.symm)
    · exact e_2_3 (c2.trans c3.symm)

