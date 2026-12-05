import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169296

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [5, 0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_169296

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_169296 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (37520834297856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_169296.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169296.witness]
  · decide
  · decide +kernel
