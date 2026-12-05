import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156059 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889322015363481792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [4]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 1]⟩], 10⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
