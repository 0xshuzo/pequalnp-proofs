import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147397 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2936057600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
