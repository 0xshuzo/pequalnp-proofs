import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168572 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709223674 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [1, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [12, 11]⟩], 13⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
