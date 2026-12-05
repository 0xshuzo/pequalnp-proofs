import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143806 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216698429778952191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
