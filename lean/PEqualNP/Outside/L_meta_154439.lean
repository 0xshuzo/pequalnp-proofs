import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154439

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [3, 2]⟩,
      ⟨.and, [1, 6]⟩,
      ⟨.not, [5]⟩,
      ⟨.and, [7, 4]⟩,
      ⟨.or, [8, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_154439

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_154439 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835058059577131007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_154439.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154439.witness]
  · decide +kernel
