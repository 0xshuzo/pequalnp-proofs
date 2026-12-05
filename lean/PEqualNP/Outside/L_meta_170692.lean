import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170692

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170692

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_170692 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086450583060851370 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_170692.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170692.witness]
  · decide
  · decide +kernel
