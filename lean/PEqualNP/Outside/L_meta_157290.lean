import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157290

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_157290

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_157290 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1012746970213515264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_157290.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157290.witness]
  · decide
  · decide +kernel
