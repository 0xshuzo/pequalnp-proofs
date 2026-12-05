import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146666 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (768614336404564650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
