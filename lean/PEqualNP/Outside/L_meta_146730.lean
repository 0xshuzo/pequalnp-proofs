import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146730 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917265144850415615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
