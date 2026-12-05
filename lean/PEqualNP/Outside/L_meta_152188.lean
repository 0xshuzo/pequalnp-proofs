import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152188 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2199023255552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 0]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
