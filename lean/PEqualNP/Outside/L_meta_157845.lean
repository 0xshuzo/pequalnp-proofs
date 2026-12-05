import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_157845 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297834901506007200 : ℕ).testBit (tableIndex x)) 6 := by
  refine ⟨⟨[⟨.or,[2,4]⟩, ⟨.and,[6,0]⟩, ⟨.not,[6]⟩, ⟨.and,[8,5]⟩, ⟨.or,[7,9]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
