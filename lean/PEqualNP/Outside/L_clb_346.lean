import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_346 :
    (((Finset.univ : Finset (Equiv.Perm (Fin 4))).image (fun σ => (Finset.univ : Finset (Fin 4)).image (fun i => ({σ i, σ (i + 1)} : Finset (Fin 4))))).filter (fun c => ({0, 1} : Finset (Fin 4)) ∉ c ∧ ({2, 3} : Finset (Fin 4)) ∉ c)).card = 1 := by
  intros
  decide
