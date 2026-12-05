import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_145843 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (54044023396024512 : ℕ).testBit (tableIndex x)) 4 := by
  refine ⟨⟨[⟨.and,[1,2]⟩, ⟨.and,[3,5]⟩, ⟨.not,[7]⟩, ⟨.and,[6,8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
