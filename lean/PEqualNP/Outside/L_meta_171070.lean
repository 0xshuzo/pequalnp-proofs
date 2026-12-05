import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171070 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280379491676160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [4]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [5]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [11, 12]⟩], 13⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
