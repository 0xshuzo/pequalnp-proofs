import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151076 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13473268885490412202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [11, 0]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
