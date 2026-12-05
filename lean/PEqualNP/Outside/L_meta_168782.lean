import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168782 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158738878331092992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [8, 11]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
