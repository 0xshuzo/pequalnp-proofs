import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150109 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892305455382289 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 3]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
