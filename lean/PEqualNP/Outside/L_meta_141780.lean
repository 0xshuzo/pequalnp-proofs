import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141780 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316419611057920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
