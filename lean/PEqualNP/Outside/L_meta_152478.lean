import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152478 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3710741239402804223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [5, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩], 10⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
