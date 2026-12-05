import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169328 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23926468244865279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [5, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [11, 3]⟩, ⟨.not, [12]⟩], 13⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
