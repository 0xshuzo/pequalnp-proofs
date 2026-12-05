import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_145254 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17582039751114883071 : ℕ).testBit (tableIndex x)) 4 := by
  refine ⟨⟨[⟨.and,[1,3]⟩, ⟨.and,[5,6]⟩, ⟨.not,[7]⟩, ⟨.or,[2,8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
