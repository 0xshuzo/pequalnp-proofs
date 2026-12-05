import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168246 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974190597500502787 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
