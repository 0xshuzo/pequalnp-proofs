import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_364 :
((Finset.univ : Finset (Fin 3 × Fin 4)).filter (fun x => x.2.val < (![3, 3, 0] : Fin 3 → ℕ) x.1)) \ ((Finset.univ : Finset (Fin 3 × Fin 4)).filter (fun x => x.2.val < (![4, 1, 1] : Fin 3 → ℕ) x.1)) = ({(1, 1), (1, 2)} : Finset (Fin 3 × Fin 4))
∧ ((Finset.univ : Finset (Fin 3 × Fin 4)).filter (fun x => x.2.val < (![4, 1, 1] : Fin 3 → ℕ) x.1)) \ ((Finset.univ : Finset (Fin 3 × Fin 4)).filter (fun x => x.2.val < (![3, 3, 0] : Fin 3 → ℕ) x.1)) = ({(0, 3), (2, 0)} : Finset (Fin 3 × Fin 4)) := by
  decide +kernel
