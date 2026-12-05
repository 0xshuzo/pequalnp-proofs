import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_169152 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446649517152337920 : ℕ).testBit (tableIndex x)) 5 := by
  refine ⟨⟨[⟨.and,[0,3]⟩, ⟨.and,[6,5]⟩, ⟨.not,[6]⟩, ⟨.and,[8,4]⟩, ⟨.or,[7,9]⟩], 10⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
