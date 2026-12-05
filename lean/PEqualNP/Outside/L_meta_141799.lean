import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141799 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (52224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 1]⟩], 9⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
