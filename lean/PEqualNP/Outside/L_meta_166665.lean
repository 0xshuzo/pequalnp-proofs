import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166665 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658033942364158 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [3, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
