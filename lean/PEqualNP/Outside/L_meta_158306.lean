import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158306 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17356872967922909184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [5, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 4]⟩], 10⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
