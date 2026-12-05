import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155456 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17941770260201732349 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [11, 2]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
