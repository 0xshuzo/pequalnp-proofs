import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152837 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11553140421778800640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 4]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
