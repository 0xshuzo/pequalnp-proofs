import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144725

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [1, 3]⟩,
      ⟨.or, [2, 0]⟩,
      ⟨.and, [7, 6]⟩,
      ⟨.and, [2, 0]⟩,
      ⟨.or, [9, 8]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_144725

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144725 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18079976582627785448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144725.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144725.witness]
  · decide +kernel
