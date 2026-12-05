import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143436 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829379788638890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [0, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
