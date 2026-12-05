import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_171031 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709550592 : ℕ).testBit (tableIndex x)) 5 := by
  refine ⟨⟨[⟨.or,[1,2]⟩, ⟨.and,[3,6]⟩, ⟨.or,[5,7]⟩, ⟨.or,[4,8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
