import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150173 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152939096792891392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
