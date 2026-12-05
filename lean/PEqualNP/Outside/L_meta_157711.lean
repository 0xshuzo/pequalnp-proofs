import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157711 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297923203181445375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [11, 10]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
