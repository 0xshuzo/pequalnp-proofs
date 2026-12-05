import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146241 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2814792750989834 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [1, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 9]⟩], 10⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
