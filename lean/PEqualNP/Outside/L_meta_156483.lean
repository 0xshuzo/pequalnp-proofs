import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156483

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [3, 4]⟩,
      ⟨.or, [3, 5]⟩,
      ⟨.or, [6, 1]⟩,
      ⟨.not, [8]⟩,
      ⟨.and, [7, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_156483

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_156483 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411517948605184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_156483.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156483.witness]
  · decide +kernel
