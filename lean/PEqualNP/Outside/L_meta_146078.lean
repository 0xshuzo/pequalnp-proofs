import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146078 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16141076990114439168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [8, 7]⟩], 9⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
