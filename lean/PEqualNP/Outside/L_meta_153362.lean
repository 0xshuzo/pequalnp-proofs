import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153362 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441396049150803967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.not, [4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 3]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
