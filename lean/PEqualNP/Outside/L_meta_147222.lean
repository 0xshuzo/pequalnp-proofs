import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147222 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782939965325311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  exact ⟨⟨[⟨.and, [4, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 13]⟩], 14⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
