import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157969 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1126191964880964 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
