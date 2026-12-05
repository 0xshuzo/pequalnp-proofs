import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167980 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216979899029044155 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
