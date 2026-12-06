import Mathlib.Data.Fintype.Fin

namespace PEqualNP.Outside.L_lib_26343

private theorem remaining : ∀ a b c x : Fin 3,
    a ≠ b → c ≠ a → c ≠ b → x ≠ a → x ≠ b → x = c := by
  decide +kernel

end PEqualNP.Outside.L_lib_26343

theorem PEqualNP.Outside.L_lib_26343 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 5), (1, 6), (1, 8), (2, 5), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst E
  rintro ⟨col, edge⟩
  have remaining := PEqualNP.Outside.L_lib_26343.remaining
  have h01 : col 0 ≠ col 1 := edge (0, 1) (by decide)
  have h04 : col 0 ≠ col 4 := edge (0, 4) (by decide)
  have h14 : col 1 ≠ col 4 := edge (1, 4) (by decide)
  have h5 : col 5 = col 4 :=
    remaining _ _ _ _ h01 h04.symm h14.symm
      (edge (0, 5) (by decide)).symm (edge (1, 5) (by decide)).symm
  have h6 : col 6 = col 4 :=
    remaining _ _ _ _ h01 h04.symm h14.symm
      (edge (0, 6) (by decide)).symm (edge (1, 6) (by decide)).symm
  have h7 : col 7 = col 1 :=
    remaining _ _ _ _ h04 h01.symm h14
      (edge (0, 7) (by decide)).symm (edge (4, 7) (by decide)).symm
  have h8 : col 8 = col 0 :=
    remaining _ _ _ _ h14 h01 h04
      (edge (1, 8) (by decide)).symm (edge (4, 8) (by decide)).symm
  have h2 : col 2 = col 0 :=
    remaining _ _ _ _ h14 h01 h04
      (by simpa only [h7] using edge (2, 7) (by decide))
      (by simpa only [h5] using edge (2, 5) (by decide))
  have h3 : col 3 = col 1 :=
    remaining _ _ _ _ h04 h01.symm h14
      (by simpa only [h8] using edge (3, 8) (by decide))
      (by simpa only [h6] using edge (3, 6) (by decide))
  have h9 : col 9 = col 4 :=
    remaining _ _ _ _ h01 h04.symm h14.symm
      (by simpa only [h2] using (edge (2, 9) (by decide)).symm)
      (by simpa only [h3] using (edge (3, 9) (by decide)).symm)
  exact edge (4, 9) (by decide) h9.symm
