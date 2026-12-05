import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_170739 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361646635099157920 : ℕ).testBit (tableIndex x)) 6 := by
  refine ⟨⟨[⟨.or,[0,4]⟩, ⟨.and,[6,2]⟩, ⟨.not,[6]⟩, ⟨.and,[8,3]⟩, ⟨.or,[7,9]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
