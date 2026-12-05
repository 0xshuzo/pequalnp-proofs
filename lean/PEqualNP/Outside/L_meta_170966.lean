import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170966 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17938102229399502848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [4, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [5, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 10]⟩], 13⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
