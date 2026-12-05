import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150992 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4991470822290179140 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [10, 9]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
