import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166138 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085014510547689696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [4, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
