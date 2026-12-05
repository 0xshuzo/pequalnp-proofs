import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139813 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659618551191044095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
