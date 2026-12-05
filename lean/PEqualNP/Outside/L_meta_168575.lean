import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168575

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [3, 1]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_168575

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_168575 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070846248959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_168575.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168575.witness]
  · decide
  · decide +kernel
