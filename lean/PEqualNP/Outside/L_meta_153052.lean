import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153052

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153052

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_153052 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222532689264895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_153052.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153052.witness]
  · decide
  · decide +kernel
