import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155178 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16448522723602523204 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
