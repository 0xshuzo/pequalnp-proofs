import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167528 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829671667499008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 5]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
