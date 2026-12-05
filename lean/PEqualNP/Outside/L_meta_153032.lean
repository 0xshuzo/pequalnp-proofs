import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_153032 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725308997430508 : ℕ).testBit (tableIndex x)) 5 := by
  refine ⟨⟨[⟨.or,[2,5]⟩, ⟨.and,[0,6]⟩, ⟨.or,[4,7]⟩, ⟨.or,[1,8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
