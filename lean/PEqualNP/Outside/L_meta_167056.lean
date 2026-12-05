import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_167056 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18304031918272085004 : ℕ).testBit (tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and,[0,4]⟩, ⟨.or,[6,2]⟩, ⟨.and,[7,3]⟩, ⟨.not,[7]⟩, ⟨.and,[9,1]⟩, ⟨.or,[8,10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
