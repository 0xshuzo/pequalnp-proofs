import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142631 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526583421813915648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [2, 9]⟩], 10⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
