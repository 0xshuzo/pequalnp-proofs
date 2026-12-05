import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166265 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22606302680248560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 4]⟩, ⟨.not, [11]⟩, ⟨.and, [8, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
