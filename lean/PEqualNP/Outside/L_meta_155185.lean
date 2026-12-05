import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_155185 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398836449405684804 : ℕ).testBit (tableIndex x)) 5 := by
  refine ⟨⟨[⟨.or,[1,4]⟩, ⟨.not,[0]⟩, ⟨.or,[3,7]⟩, ⟨.and,[6,8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
