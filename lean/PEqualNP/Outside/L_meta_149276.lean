import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149276 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (859024042 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 6]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
