import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167577 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691084930124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [9, 8]⟩], 10⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
