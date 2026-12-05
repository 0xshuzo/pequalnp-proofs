import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_145258 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (281471554158591 : ℕ).testBit (tableIndex x)) 4 := by
  refine ⟨⟨[⟨.and,[1,3]⟩, ⟨.or,[5,6]⟩, ⟨.and,[4,7]⟩, ⟨.not,[8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
