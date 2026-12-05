import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_143506 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446550907555369040 : ℕ).testBit (tableIndex x)) 4 := by
  refine ⟨⟨[⟨.not,[0]⟩, ⟨.and,[2,6]⟩, ⟨.or,[4,7]⟩], 8⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
