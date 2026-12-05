import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167744 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892631872896861 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [1, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [0]⟩, ⟨.or, [10, 11]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
