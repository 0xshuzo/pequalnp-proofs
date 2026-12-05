import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147043 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17655799388968452095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
