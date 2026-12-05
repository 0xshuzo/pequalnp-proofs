import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169433 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22519093359083775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 3]⟩, ⟨.not, [11]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
