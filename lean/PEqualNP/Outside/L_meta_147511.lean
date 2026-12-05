import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147511

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [5, 1]⟩,
      ⟨.not, [0]⟩,
      ⟨.or, [7, 6]⟩,
      ⟨.or, [3, 0]⟩,
      ⟨.and, [9, 8]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_147511

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_147511 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15963252456826098944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147511.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147511.witness]
  · decide +kernel
