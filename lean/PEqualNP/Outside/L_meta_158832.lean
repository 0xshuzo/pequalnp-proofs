import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158832 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11577065792109281280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [3, 0]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [11, 9]⟩, ⟨.and, [10, 12]⟩], 13⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
