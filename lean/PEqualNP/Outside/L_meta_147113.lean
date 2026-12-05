import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147113 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4279369489 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
