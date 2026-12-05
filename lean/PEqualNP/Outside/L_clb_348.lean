import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_348 :
    ((Finset.univ : Finset (Finset (Fin 8))).filter
      (fun S => S.card = 4 ∧ ({0, 1} : Finset (Fin 8)) ⊆ S ∧ ({2, 3} : Finset (Fin 8)) ⊆ S)).card = 1 := by
  decide
