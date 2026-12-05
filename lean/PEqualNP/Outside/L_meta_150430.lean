import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150430 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12320160764280832000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [0, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 6]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
