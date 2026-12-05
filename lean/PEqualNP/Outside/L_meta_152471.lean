import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152471 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216773488627417087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
