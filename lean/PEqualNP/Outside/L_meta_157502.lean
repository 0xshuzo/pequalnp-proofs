import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157502 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2315131679150243839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
