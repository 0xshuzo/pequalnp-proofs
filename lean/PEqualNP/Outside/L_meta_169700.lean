import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169700 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4160223223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [2]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [10]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
