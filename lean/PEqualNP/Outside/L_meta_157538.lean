import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157538

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_157538

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_157538 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151729483953995775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_157538.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157538.witness]
  · decide
  · decide +kernel
