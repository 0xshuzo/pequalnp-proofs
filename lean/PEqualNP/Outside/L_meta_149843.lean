import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149843 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782938229407744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
