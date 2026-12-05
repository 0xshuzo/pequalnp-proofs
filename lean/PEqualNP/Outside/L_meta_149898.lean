import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149898 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920425565478453247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
