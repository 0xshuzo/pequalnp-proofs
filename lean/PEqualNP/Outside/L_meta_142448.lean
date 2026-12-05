import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142448 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (104862973976415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 2]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [10]⟩], 11⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
