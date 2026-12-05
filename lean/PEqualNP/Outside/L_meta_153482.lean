import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153482 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709543391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
