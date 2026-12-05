import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146700 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259400837309661184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 6]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
