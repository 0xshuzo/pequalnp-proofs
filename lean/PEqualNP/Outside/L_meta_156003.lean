import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156003 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608386742166224896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
