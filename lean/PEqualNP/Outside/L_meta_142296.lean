import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142296 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889312361085464816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [2, 9]⟩], 10⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
