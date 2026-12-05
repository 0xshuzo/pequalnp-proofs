import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_167550 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216735957771528874 : ℕ).testBit (tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and,[1,5]⟩, ⟨.and,[6,4]⟩, ⟨.not,[6]⟩, ⟨.and,[8,0]⟩, ⟨.or,[7,9]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
