import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147331

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [2]⟩,
      ⟨.not, [1]⟩,
      ⟨.or, [0, 5]⟩,
      ⟨.or, [7, 8]⟩,
      ⟨.or, [6, 0]⟩,
      ⟨.and, [9, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_147331

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_147331 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530246596045739 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147331.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147331.witness]
  · decide +kernel
