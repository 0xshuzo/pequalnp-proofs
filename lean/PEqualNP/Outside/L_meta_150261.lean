import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_150261 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462968099984725 : ℕ).testBit (tableIndex x)) 5 := by
  refine ⟨⟨[⟨.and,[3,5]⟩, ⟨.or,[0,6]⟩, ⟨.not,[7]⟩, ⟨.or,[4,8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
