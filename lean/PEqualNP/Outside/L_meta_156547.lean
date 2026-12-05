import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156547

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156547

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_156547 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15408492136321381877 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_156547.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156547.witness]
  · decide
  · decide +kernel
