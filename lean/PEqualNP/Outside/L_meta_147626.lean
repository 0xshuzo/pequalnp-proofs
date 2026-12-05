import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147626 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (1152657617772875520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [3]⟩,
      ⟨.and, [6, 5]⟩,
      ⟨.or, [6, 2]⟩,
      ⟨.not, [8]⟩,
      ⟨.or, [9, 7]⟩], 10⟩
  refine ⟨circuit, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · decide +kernel
