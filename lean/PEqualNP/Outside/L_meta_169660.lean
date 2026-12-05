import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169660

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_169660

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_169660 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294104043864719359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_169660.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169660.witness]
  · decide
  · decide +kernel
