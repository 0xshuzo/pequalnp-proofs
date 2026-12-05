import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156681 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213829740974160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
