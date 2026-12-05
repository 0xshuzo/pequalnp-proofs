import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141514 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15914838024376868060 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 1]⟩], 8⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
