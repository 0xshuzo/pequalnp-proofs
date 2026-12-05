import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168774

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_168774

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_168774 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1043677053171 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_168774.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168774.witness]
  · decide
  · decide +kernel
