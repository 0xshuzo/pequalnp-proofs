import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171088 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756044182313238528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
