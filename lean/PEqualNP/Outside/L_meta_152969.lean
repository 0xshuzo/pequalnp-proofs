import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152969 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1139145788112178959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
