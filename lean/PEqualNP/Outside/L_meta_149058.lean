import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149058 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687778646837448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
