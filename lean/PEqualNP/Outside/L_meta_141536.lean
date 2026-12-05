import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141536 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13892478953765732352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [1, 8]⟩], 9⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
