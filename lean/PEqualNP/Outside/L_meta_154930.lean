import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154930 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259542123273814176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 0]⟩, ⟨.and, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
