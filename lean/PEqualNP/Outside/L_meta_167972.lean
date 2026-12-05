import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167972 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073692809216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 5]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
