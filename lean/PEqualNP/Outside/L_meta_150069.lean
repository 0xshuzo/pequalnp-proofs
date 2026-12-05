import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150069 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9800826762836543491 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
