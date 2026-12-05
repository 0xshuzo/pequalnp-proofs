import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146279 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689349397998469120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [1]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [5, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
