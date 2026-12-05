import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155526 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (288230377292562432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [11, 3]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
