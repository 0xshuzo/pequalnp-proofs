import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156513 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12583040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
