import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142412 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13816973008855629824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [5, 8]⟩], 9⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
