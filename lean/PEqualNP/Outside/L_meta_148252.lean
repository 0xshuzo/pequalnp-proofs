import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148252 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12302614531523215359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 0]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
