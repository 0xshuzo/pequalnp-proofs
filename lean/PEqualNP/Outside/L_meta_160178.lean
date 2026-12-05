import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160178 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5835065301883944960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [5, 0]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 5]⟩], 11⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
