import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168678

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_168678

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_168678 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521883774615536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_168678.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168678.witness]
  · decide
  · decide +kernel
