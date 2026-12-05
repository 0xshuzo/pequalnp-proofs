import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141831 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6773235715963575807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩], 10⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
