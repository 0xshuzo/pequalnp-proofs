import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158910 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (274877907009285 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
