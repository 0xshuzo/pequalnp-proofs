import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147602 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365598692458823680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [4, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
