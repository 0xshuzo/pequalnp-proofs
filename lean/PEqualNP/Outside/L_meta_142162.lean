import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142162 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978492890895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [4, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
