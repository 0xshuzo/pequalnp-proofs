import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171054 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433980550405681392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 2]⟩], 12⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
