import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151053 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872351741967302527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [5, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 0]⟩, ⟨.not, [11]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
