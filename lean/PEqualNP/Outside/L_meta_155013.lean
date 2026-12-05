import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_155013 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082210618457254592 : ℕ).testBit (tableIndex x)) 5 := by
  refine ⟨⟨[⟨.and,[0,3]⟩, ⟨.or,[1,4]⟩, ⟨.and,[2,7]⟩, ⟨.or,[6,8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
