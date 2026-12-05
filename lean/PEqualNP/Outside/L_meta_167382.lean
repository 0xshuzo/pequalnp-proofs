import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167382 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777218567274410 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [5, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 7]⟩], 10⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
