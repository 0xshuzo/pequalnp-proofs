import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152300 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14843809395372772556 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [11, 1]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
