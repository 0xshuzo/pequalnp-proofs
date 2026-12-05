import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153146 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459808868564401954 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [3, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [10, 8]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
