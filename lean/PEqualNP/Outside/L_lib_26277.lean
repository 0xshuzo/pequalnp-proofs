import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26277

private theorem remaining : ∀ a b c x : Fin 3,
    a ≠ b → c ≠ a → c ≠ b → x ≠ a → x ≠ b → x = c := by
  decide +kernel

end PEqualNP.Outside.L_lib_26277

theorem PEqualNP.Outside.L_lib_26277 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 5), (0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 3), (2, 4), (2, 5), (2, 7), (3, 4), (3, 6), (3, 8), (3, 9), (4, 5), (4, 9), (6, 7), (6, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst E
  rintro ⟨col, edge⟩
  have h23 : col 2 ≠ col 3 := edge (2, 3) (by decide)
  have h24 : col 2 ≠ col 4 := edge (2, 4) (by decide)
  have h34 : col 3 ≠ col 4 := edge (3, 4) (by decide)
  have h5 : col 5 = col 3 :=
    PEqualNP.Outside.L_lib_26277.remaining _ _ _ _ h24 h23.symm h34
      (edge (2, 5) (by decide)).symm (edge (4, 5) (by decide)).symm
  have h9 : col 9 = col 2 :=
    PEqualNP.Outside.L_lib_26277.remaining _ _ _ _ h34 h23 h24
      (edge (3, 9) (by decide)).symm (edge (4, 9) (by decide)).symm
  have h6 : col 6 = col 4 :=
    PEqualNP.Outside.L_lib_26277.remaining _ _ _ _ h23.symm h34.symm h24.symm
      (edge (3, 6) (by decide)).symm
      (by simpa only [h9] using edge (6, 9) (by decide))
  have h7 : col 7 = col 3 :=
    PEqualNP.Outside.L_lib_26277.remaining _ _ _ _ h24 h23.symm h34
      (edge (2, 7) (by decide)).symm
      (by simpa only [h6] using (edge (6, 7) (by decide)).symm)
  have h0 : col 0 = col 2 :=
    PEqualNP.Outside.L_lib_26277.remaining _ _ _ _ h34 h23 h24
      (by simpa only [h5] using edge (0, 5) (by decide))
      (by simpa only [h6] using edge (0, 6) (by decide))
  have h1 : col 1 = col 4 :=
    PEqualNP.Outside.L_lib_26277.remaining _ _ _ _ h23.symm h34.symm h24.symm
      (by simpa only [h7] using edge (1, 7) (by decide))
      (by simpa only [h9] using edge (1, 9) (by decide))
  have h8 : col 8 = col 3 :=
    PEqualNP.Outside.L_lib_26277.remaining _ _ _ _ h24 h23.symm h34
      (by simpa only [h0] using (edge (0, 8) (by decide)).symm)
      (by simpa only [h1] using (edge (1, 8) (by decide)).symm)
  exact edge (3, 8) (by decide) h8.symm
