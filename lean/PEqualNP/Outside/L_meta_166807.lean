import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166807 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973488370843136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [3, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
