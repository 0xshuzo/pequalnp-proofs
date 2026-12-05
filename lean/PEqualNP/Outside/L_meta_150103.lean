import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150103 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948897014826174464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [3, 0]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 9]⟩], 10⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
