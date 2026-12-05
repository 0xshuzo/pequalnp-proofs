import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156850 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229798391544094559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [5, 3]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [10]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
