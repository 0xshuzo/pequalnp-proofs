import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156788 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47851480480153770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [5]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [8, 10]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
