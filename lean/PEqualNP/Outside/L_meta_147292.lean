import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147292 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085086035270107136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
