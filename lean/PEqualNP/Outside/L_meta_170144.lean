import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170144 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451553912455167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
