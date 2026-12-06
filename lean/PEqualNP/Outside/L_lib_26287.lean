import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26287 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 4), (0, 6), (0, 7), (0, 9), (1, 2), (1, 3), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 8), (3, 9), (4, 6), (5, 6), (5, 7), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst E
  rintro ⟨col, hcol⟩
  have h0_1 : col 0 ≠ col 1 := hcol (0,1) (by simp)
  have h0_4 : col 0 ≠ col 4 := hcol (0,4) (by simp)
  have h0_6 : col 0 ≠ col 6 := hcol (0,6) (by simp)
  have h0_7 : col 0 ≠ col 7 := hcol (0,7) (by simp)
  have h0_9 : col 0 ≠ col 9 := hcol (0,9) (by simp)
  have h1_2 : col 1 ≠ col 2 := hcol (1,2) (by simp)
  have h1_3 : col 1 ≠ col 3 := hcol (1,3) (by simp)
  have h2_3 : col 2 ≠ col 3 := hcol (2,3) (by simp)
  have h2_4 : col 2 ≠ col 4 := hcol (2,4) (by simp)
  have h2_7 : col 2 ≠ col 7 := hcol (2,7) (by simp)
  have h2_8 : col 2 ≠ col 8 := hcol (2,8) (by simp)
  have h3_5 : col 3 ≠ col 5 := hcol (3,5) (by simp)
  have h3_8 : col 3 ≠ col 8 := hcol (3,8) (by simp)
  have h3_9 : col 3 ≠ col 9 := hcol (3,9) (by simp)
  have h4_6 : col 4 ≠ col 6 := hcol (4,6) (by simp)
  have h5_6 : col 5 ≠ col 6 := hcol (5,6) (by simp)
  have h5_7 : col 5 ≠ col 7 := hcol (5,7) (by simp)
  have h8_9 : col 8 ≠ col 9 := hcol (8,9) (by simp)
  omega
