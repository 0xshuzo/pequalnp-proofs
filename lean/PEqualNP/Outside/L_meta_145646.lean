import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145646 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424132252006853290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
