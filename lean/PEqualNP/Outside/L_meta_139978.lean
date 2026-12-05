import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139978 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659342599542211845 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [7, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
