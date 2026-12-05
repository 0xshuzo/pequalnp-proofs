import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144154

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [2, 2]⟩,
      ⟨.and, [5, 1]⟩,
      ⟨.and, [7, 3]⟩,
      ⟨.or, [8, 6]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144154

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144154 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226345803733070064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144154.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144154.witness]
  · decide +kernel
