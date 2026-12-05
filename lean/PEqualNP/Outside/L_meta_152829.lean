import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152829 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681808885 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
