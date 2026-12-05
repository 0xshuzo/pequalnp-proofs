import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170756 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4233428052 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [2, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
