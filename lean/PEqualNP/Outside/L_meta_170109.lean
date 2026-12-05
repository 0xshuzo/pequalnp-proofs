import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170109 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070846281719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [4]⟩, ⟨.not, [1]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [0]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [9, 11]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
