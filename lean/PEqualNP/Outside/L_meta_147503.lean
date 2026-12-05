import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147503 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914689804861436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [3, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
