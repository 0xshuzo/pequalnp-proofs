import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152379 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742948428120064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [4, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [11, 5]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
