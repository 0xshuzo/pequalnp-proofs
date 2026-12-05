import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152137 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884380688576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [11, 10]⟩], 12⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
