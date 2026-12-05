import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153396

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_153396

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_153396 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2314885530852139554 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_153396.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153396.witness]
  · decide
  · decide +kernel
