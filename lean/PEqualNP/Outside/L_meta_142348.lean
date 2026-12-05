import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142348 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427602899106529075 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [1]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [3, 9]⟩], 10⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
