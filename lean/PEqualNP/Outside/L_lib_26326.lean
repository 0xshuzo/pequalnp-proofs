import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26326 :
  ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 4), (0, 6), (0, 7), (0, 8), (1, 3), (1, 8), (1, 9), (2, 3), (2, 4), (2, 5), (3, 6), (4, 6), (4, 8), (5, 7), (5, 9), (6, 7), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro E rfl ⟨col,proper⟩
  have e01 : col 0 ≠ col 1 := proper (0, 1) (by decide)
  have e04 : col 0 ≠ col 4 := proper (0, 4) (by decide)
  have e06 : col 0 ≠ col 6 := proper (0, 6) (by decide)
  have e07 : col 0 ≠ col 7 := proper (0, 7) (by decide)
  have e08 : col 0 ≠ col 8 := proper (0, 8) (by decide)
  have e13 : col 1 ≠ col 3 := proper (1, 3) (by decide)
  have e18 : col 1 ≠ col 8 := proper (1, 8) (by decide)
  have e19 : col 1 ≠ col 9 := proper (1, 9) (by decide)
  have e23 : col 2 ≠ col 3 := proper (2, 3) (by decide)
  have e24 : col 2 ≠ col 4 := proper (2, 4) (by decide)
  have e25 : col 2 ≠ col 5 := proper (2, 5) (by decide)
  have e36 : col 3 ≠ col 6 := proper (3, 6) (by decide)
  have e46 : col 4 ≠ col 6 := proper (4, 6) (by decide)
  have e48 : col 4 ≠ col 8 := proper (4, 8) (by decide)
  have e57 : col 5 ≠ col 7 := proper (5, 7) (by decide)
  have e59 : col 5 ≠ col 9 := proper (5, 9) (by decide)
  have e67 : col 6 ≠ col 7 := proper (6, 7) (by decide)
  have e89 : col 8 ≠ col 9 := proper (8, 9) (by decide)

  have third : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide
  have v4 := third _ _ _ _ e08 e04.symm e48 e01.symm e18
  rw [v4] at e46 e24
  have v6 := third _ _ _ _ e01 e06.symm e46.symm e08.symm e18.symm
  rw [v6] at e67 e36
  have v7 := third _ _ _ _ e08 e07.symm e67.symm e01.symm e18
  rw [v7] at e57
  have v9 := third _ _ _ _ e18 e19.symm e89.symm e01 e08
  rw [v9] at e59
  have v5 := third _ _ _ _ e01 e59 e57 e08.symm e18.symm
  rw [v5] at e25
  have v3 := third _ _ _ _ e18 e13.symm e36 e01 e08
  have v2 := third _ _ _ _ e18 e24 e25 e01 e08
  exact e23 (v2.trans v3.symm)
