import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152655 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (902985503753109504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 6]⟩, ⟨.and, [11, 1]⟩], 12⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
