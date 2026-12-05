import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164718 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (14411799186406178560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [2, 0]⟩,
      ⟨.and, [1, 6]⟩,
      ⟨.not, [4]⟩,
      ⟨.or, [7, 8]⟩,
      ⟨.and, [9, 3]⟩], 10⟩
  refine ⟨circuit, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · decide +kernel
