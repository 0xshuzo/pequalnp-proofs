import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_171274 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422795245867166378 : ℕ).testBit (tableIndex x)) 6 := by
  refine ⟨⟨[⟨.and,[1,2]⟩, ⟨.or,[4,6]⟩, ⟨.and,[3,7]⟩, ⟨.or,[0,8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
