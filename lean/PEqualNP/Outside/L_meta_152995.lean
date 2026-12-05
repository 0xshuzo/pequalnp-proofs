import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152995 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4503595332468735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [4]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
