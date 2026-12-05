import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152628 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1519124864887489540 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
