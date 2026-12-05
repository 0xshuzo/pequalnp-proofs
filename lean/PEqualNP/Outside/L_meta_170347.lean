import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170347 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442520850978592000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
