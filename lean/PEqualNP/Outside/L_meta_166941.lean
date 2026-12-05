import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166941 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10343800278029733772 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [9, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
