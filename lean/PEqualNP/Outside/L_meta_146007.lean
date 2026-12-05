import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146007 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419982652172987552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [8, 7]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
