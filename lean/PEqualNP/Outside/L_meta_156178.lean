import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156178 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18397203721882697551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [3, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 3]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
