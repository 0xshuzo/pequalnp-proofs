import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_144979 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073701752712 : ℕ).testBit (tableIndex x)) 4 := by
  refine ⟨⟨[⟨.and,[0,1]⟩, ⟨.or,[3,5]⟩, ⟨.or,[6,7]⟩], 8⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
