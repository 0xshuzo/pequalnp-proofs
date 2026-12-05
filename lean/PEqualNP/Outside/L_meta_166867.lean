import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166867 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17721945941386264320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [8, 9]⟩], 10⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
