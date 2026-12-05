import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147279 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641736766816000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
