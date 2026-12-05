import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170709 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361464528485765120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 2]⟩], 10⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
