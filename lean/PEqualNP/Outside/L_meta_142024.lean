import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_142024 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124989318210540885 : ℕ).testBit (tableIndex x)) 5 := by
  refine ⟨⟨[⟨.not,[0]⟩, ⟨.not,[4]⟩, ⟨.or,[3,7]⟩, ⟨.and,[6,8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
