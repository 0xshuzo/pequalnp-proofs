import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166655 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14721366461948677324 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [1, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
