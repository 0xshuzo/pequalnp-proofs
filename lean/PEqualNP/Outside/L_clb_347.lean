import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_347 :
  (((Finset.univ : Finset (Equiv.Perm (Fin 4))).image (fun σ => (Finset.univ : Finset (Fin 4)).image (fun i => ({σ i, σ (i + 1)} : Finset (Fin 4))))).filter (fun c => ({0, 1} : Finset (Fin 4)) ∈ c ∧ ({2, 3} : Finset (Fin 4)) ∈ c)).image
      (fun c => c \ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))))
    = ({{{1, 2}, {0, 3}}, {{1, 3}, {0, 2}}} : Finset (Finset (Finset (Fin 4)))) := by
  decide +kernel
