import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167292 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978492887808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [1]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 4]⟩], 10⟩
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
