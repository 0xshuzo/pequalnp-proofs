import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142576 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102936168534015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  let c : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [9]⟩], 10⟩
  refine ⟨c, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, c]
