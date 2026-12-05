import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150237 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (33496617461940479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
