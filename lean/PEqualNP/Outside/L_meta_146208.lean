import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146208 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2495595223277773474 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
