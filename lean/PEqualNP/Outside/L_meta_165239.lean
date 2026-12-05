import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165239 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3458817294619966668 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
