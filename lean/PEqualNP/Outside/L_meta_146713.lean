import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146713 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (289356276058554368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [11, 4]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
