import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166661 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410996206206451711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [1, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [11, 8]⟩], 12⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
