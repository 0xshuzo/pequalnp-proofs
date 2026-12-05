import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149024 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (33495741279698995 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
