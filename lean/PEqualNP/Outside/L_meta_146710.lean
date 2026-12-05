import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146710 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1239353087457693969 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
