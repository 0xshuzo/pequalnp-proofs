import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170460

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170460

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_170460 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17298326168462688255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_170460.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170460.witness]
  · decide
  · decide +kernel
