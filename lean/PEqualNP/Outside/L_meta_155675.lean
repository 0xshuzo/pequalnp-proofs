import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155675 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376566376573610 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [5, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [8, 10]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
