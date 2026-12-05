import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146804 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12150896515428165632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
