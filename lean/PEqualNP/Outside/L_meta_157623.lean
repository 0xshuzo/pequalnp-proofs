import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157623 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574445314997792944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [10, 6]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
