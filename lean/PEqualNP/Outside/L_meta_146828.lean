import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146828 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (187647121170978 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [1]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [10, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
