import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166688 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686483713945840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
