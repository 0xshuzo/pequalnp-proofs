import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150647 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374910784321929216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [5, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
