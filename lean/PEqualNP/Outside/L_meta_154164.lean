import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154164 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529390970792222720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
