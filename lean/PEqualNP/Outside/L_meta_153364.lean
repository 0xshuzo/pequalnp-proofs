import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem PEqualNP.Outside.L_meta_153364 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726484386816000 : ℕ).testBit (tableIndex x)) 5 := by
  refine ⟨⟨[⟨.or,[0,5]⟩, ⟨.and,[2,3]⟩, ⟨.or,[4,7]⟩, ⟨.and,[6,8]⟩], 9⟩, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo]
