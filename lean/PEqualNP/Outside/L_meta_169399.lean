import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169399 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2908616278037855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
