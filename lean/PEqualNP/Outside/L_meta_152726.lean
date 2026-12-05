import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152726 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361429546229837872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 2]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
