import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141861 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17813978668686866295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [2, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 10]⟩], 11⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
