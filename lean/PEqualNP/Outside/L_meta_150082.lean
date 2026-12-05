import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150082 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (858796800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
