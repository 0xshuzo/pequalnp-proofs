import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146655 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3708432818162892800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 6]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
