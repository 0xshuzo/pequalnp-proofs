import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166491 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432951804129902592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 4]⟩], 11⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
