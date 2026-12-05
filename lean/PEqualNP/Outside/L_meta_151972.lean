import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151972

def witness : CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 0]⟩,
    ⟨.and, [5, 3]⟩, ⟨.not, [3]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_151972

theorem PEqualNP.Outside.L_meta_151972 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295013899708661760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨L_meta_151972.witness, ?_, by decide, ?_⟩
  · simp [MetaComplexity.FanInTwo, L_meta_151972.witness]
  · decide +kernel
