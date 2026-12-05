import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147117

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [3, 1]⟩,
      ⟨.or, [3, 1]⟩,
      ⟨.or, [4, 5]⟩,
      ⟨.and, [7, 8]⟩,
      ⟨.or, [9, 6]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_147117

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_147117 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630850620416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147117.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147117.witness]
  · decide +kernel
