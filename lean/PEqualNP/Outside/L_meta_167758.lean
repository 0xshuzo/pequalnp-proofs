import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167758 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17588750123007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [7, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
