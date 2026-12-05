import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165407 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2242757288846680031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [10, 9]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
