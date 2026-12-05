import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146398 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56294389055487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
