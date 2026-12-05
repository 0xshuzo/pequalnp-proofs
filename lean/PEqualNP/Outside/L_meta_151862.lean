import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_151862 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600444107188928 : ℕ).testBit (tableIndex x)) 5 := by
  refine ⟨⟨[⟨.and,[1,2]⟩, ⟨.or,[3,5]⟩, ⟨.and,[0,7]⟩, ⟨.or,[6,8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
