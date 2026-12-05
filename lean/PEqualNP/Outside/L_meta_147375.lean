import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147375 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18438018216000286432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
