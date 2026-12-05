import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149114 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445055228144189440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
