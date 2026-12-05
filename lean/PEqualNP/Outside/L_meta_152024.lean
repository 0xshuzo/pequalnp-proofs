import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_152024 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967735601659852 : ℕ).testBit (tableIndex x)) 5 := by
  refine ⟨⟨[⟨.and,[4,5]⟩, ⟨.not,[6]⟩, ⟨.and,[1,7]⟩, ⟨.or,[3,8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
