import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149256 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12144141699957956608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
