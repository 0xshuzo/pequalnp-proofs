import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154472 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18046762028562053746 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [3]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [9, 10]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
