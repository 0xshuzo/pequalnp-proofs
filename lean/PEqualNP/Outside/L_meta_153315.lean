import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153315 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221746283098664959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
