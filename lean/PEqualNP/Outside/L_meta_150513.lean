import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150513 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16206942864824508586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [2, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [10, 9]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
