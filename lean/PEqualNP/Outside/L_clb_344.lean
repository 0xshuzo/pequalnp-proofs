import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_344 :
    (((Finset.univ : Finset (Equiv.Perm (Fin 4))).image (fun σ => (Finset.univ : Finset (Fin 4)).image (fun i => ({σ i, σ (i + 1)} : Finset (Fin 4))))).filter (fun c => ({0, 1} : Finset (Fin 4)) ∈ c)).card = 2 := by
  intros
  decide
