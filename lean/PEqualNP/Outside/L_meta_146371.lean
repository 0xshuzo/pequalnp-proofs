import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146371 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700009633976741088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [4]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [6, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
