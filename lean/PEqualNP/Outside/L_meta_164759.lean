import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164759 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297658292534972175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [11]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
