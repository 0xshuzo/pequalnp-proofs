import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150952 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293499004273557504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
