import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26293 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 5), (0, 7), (1, 3), (1, 4), (1, 6), (1, 8), (1, 9), (2, 3), (2, 5), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 9), (5, 6), (6, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro E rfl ⟨col, proper⟩
  have third : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c = d := by
    decide
  have h02 : col 0 ≠ col 2 := proper (0, 2) (by decide)
  have h05 : col 0 ≠ col 5 := proper (0, 5) (by decide)
  have h07 : col 0 ≠ col 7 := proper (0, 7) (by decide)
  have h13 : col 1 ≠ col 3 := proper (1, 3) (by decide)
  have h14 : col 1 ≠ col 4 := proper (1, 4) (by decide)
  have h16 : col 1 ≠ col 6 := proper (1, 6) (by decide)
  have h18 : col 1 ≠ col 8 := proper (1, 8) (by decide)
  have h19 : col 1 ≠ col 9 := proper (1, 9) (by decide)
  have h23 : col 2 ≠ col 3 := proper (2, 3) (by decide)
  have h25 : col 2 ≠ col 5 := proper (2, 5) (by decide)
  have h27 : col 2 ≠ col 7 := proper (2, 7) (by decide)
  have h28 : col 2 ≠ col 8 := proper (2, 8) (by decide)
  have h34 : col 3 ≠ col 4 := proper (3, 4) (by decide)
  have h37 : col 3 ≠ col 7 := proper (3, 7) (by decide)
  have h38 : col 3 ≠ col 8 := proper (3, 8) (by decide)
  have h49 : col 4 ≠ col 9 := proper (4, 9) (by decide)
  have h56 : col 5 ≠ col 6 := proper (5, 6) (by decide)
  have h69 : col 6 ≠ col 9 := proper (6, 9) (by decide)
  have forced1 : col 2 = col 1 := third _ _ _ _ h38 (Ne.symm h23) (Ne.symm h28) (Ne.symm h13) (Ne.symm h18)
  have edge1_0_1 : col 0 ≠ col 1 := by simpa only [forced1] using h02
  have edge1_1_5 : col 1 ≠ col 5 := by simpa only [forced1] using h25
  have edge1_1_7 : col 1 ≠ col 7 := by simpa only [forced1] using h27
  have forced2 : col 7 = col 5 := third _ _ _ _ edge1_0_1 h07 edge1_1_7 h05 edge1_1_5
  have edge2_3_5 : col 3 ≠ col 5 := by simpa only [forced2] using h37
  have forced3 : col 3 = col 0 := third _ _ _ _ edge1_1_5 h13 (Ne.symm edge2_3_5) (Ne.symm edge1_0_1) (Ne.symm h05)
  have edge3_0_4 : col 0 ≠ col 4 := by simpa only [forced3] using h34
  have forced4 : col 5 = col 4 := third _ _ _ _ edge1_0_1 h05 edge1_1_5 edge3_0_4 h14
  have edge4_4_6 : col 4 ≠ col 6 := by simpa only [forced4] using h56
  have forced6 : col 6 = col 1 := third _ _ _ _ h49 edge4_4_6 (Ne.symm h69) (Ne.symm h14) (Ne.symm h19)
  exact h16 forced6.symm
