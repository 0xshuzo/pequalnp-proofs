import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_167682 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442241508916654320 : ℕ).testBit (tableIndex x)) 5 := by
  refine ⟨⟨[⟨.and,[3,5]⟩, ⟨.and,[6,4]⟩, ⟨.not,[6]⟩, ⟨.and,[8,2]⟩, ⟨.or,[7,9]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
