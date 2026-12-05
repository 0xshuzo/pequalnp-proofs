import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158732 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686849022034005 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
