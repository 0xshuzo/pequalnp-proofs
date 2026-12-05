import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142698 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12727366748190277632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [1]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [2, 9]⟩], 10⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
