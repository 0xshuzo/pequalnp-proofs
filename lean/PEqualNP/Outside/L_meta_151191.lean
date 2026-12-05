import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151191 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630565399176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [1, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
