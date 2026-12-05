import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166851 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574267602135944975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.or, [9, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
