import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_168484 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229498378447810800 : ℕ).testBit (tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and,[1,5]⟩, ⟨.and,[6,4]⟩, ⟨.not,[6]⟩, ⟨.and,[8,2]⟩, ⟨.or,[7,9]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
