import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153907 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650248716659360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [11, 10]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
