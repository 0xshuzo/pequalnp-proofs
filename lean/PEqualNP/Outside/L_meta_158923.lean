import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158923 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216904840180574890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [0, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
