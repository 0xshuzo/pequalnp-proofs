import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155602 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4973457252435707141 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
