import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_164573 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (12150861331056068608 : ℕ).testBit (tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and,[1,3]⟩, ⟨.and,[2,4]⟩, ⟨.or,[6,7]⟩, ⟨.and,[0,8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
