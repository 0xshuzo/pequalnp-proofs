import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166125

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_166125

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_166125 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459539384563662848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_166125.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166125.witness]
  · decide
  · decide +kernel
