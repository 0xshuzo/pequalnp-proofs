import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_146031 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445843354592529612 : ℕ).testBit (tableIndex x)) 4 := by
  refine ⟨⟨[⟨.and,[3,5]⟩, ⟨.or,[2,6]⟩, ⟨.and,[4,7]⟩, ⟨.or,[1,8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
