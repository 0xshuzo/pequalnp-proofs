import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153095 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214285676663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 3]⟩, ⟨.not, [11]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
