import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164785 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868077658829752320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 9]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
