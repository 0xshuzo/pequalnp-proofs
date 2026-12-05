import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_150269 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189048238469120 : ℕ).testBit (tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and,[2,3]⟩, ⟨.not,[2]⟩, ⟨.and,[5,7]⟩, ⟨.or,[6,8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
