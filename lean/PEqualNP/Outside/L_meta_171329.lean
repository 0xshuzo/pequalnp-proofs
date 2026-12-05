import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171329 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216698429492560110 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 6]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
