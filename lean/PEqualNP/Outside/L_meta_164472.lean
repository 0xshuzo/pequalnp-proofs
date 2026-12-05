import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164472 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297834901337579680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
