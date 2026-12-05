import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157559

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 0]⟩,
    ⟨.or, [2, 3]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_157559

set_option maxRecDepth 65536 in
theorem PEqualNP.Outside.L_meta_157559 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295102894283225840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨L_meta_157559.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, L_meta_157559.witness]
  · decide
  · decide +kernel
