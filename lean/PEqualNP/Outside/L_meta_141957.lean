import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141957 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (206703891102719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [9]⟩], 10⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
