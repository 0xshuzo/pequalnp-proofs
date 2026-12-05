import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156330 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17654379922493319680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.not, [0]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 3]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
