import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146315 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757448242492669180 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [11, 12]⟩, ⟨.and, [13, 12]⟩], 14⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
