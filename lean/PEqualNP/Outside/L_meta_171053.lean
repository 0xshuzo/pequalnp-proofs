import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171053 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889102078678188224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [11, 10]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
