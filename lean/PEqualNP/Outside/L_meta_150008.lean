import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150008 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (95 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
