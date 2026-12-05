import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167441 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22782911719669760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [5, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
