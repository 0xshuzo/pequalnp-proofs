import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141941 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71865158028229370 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [4, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
