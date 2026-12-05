import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151957 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757432784955899904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
