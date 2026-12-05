import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157674 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085350948802396160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [9, 8]⟩], 10⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
