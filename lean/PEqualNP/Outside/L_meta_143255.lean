import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143255 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413247456247611136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 3]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
