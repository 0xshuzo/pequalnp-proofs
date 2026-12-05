import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_350 :
    ∀ S : Finset (Fin 6), S.card = 3 →
      ∀ e ∈ S.powerset, ∀ f ∈ S.powerset, e.card = 2 → f.card = 2 → ¬ Disjoint e f := by
  intro S hS e he f hf he2 hf2 hd
  have hu := Finset.card_le_card
    (Finset.union_subset (Finset.mem_powerset.1 he) (Finset.mem_powerset.1 hf))
  rw [Finset.card_union_of_disjoint hd] at hu
  omega
