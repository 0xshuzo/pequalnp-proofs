import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157975 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073424325887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [3]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [12, 6]⟩], 13⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
