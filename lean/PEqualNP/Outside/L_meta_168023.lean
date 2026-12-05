import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_168023 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297917684137390320 : ℕ).testBit (tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and,[0,5]⟩, ⟨.not,[4]⟩, ⟨.and,[2,7]⟩, ⟨.or,[6,8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
