import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157373

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_157373

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_157373 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940925822252282106 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_157373.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157373.witness]
  · decide
  · decide +kernel
