import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151492 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18288217367648193740 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 1]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
