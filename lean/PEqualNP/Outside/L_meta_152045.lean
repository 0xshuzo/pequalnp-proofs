import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152045 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776140552765445 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [10]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
