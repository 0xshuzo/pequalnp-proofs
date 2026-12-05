import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153142 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085099281150381056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [5, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [6, 10]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
