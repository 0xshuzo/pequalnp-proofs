import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154847

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [3]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_154847

theorem PEqualNP.Outside.L_meta_154847 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432387750399049728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨L_meta_154847.witness, ?_, by decide, ?_⟩
  · simp [MetaComplexity.FanInTwo, L_meta_154847.witness]
  · decide +kernel
