import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145045 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16557183143695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
