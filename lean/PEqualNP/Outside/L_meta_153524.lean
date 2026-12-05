import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153524

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [2]⟩,
      ⟨.and, [6, 0]⟩,
      ⟨.not, [5]⟩,
      ⟨.and, [8, 1]⟩,
      ⟨.or, [9, 7]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_153524

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_153524 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723401731681996494 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_153524.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153524.witness]
  · decide +kernel
