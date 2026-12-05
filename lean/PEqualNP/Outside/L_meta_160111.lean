import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160111 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073659219196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [11, 7]⟩], 12⟩, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
