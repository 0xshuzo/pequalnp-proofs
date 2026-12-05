import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153079

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_153079

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_153079 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401707386204000095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_153079.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153079.witness]
  · decide
  · decide +kernel
