import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165504 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428729396027195392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 5]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
