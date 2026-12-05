import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141286 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14178457530170343424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 1]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
