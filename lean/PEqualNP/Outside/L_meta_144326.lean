import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144326 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835218375274218 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 0]⟩], 8⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
