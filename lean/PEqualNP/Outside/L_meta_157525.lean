import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157525 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441395830105374668 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [4, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 1]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
