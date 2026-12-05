import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155913 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16646398 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
