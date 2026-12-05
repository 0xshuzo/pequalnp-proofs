import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150390 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481138598899 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 2]⟩], 10⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
