import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151921 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771806776916246527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
