import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166714

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_166714

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_166714 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14465501254169643199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_166714.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166714.witness]
  · decide
  · decide +kernel
