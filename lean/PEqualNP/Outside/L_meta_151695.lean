import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151695

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [5, 3]⟩,
      ⟨.or, [0, 6]⟩,
      ⟨.not, [7]⟩,
      ⟨.and, [6, 1]⟩,
      ⟨.or, [4, 9]⟩,
      ⟨.or, [1, 8]⟩,
      ⟨.or, [10, 0]⟩,
      ⟨.and, [12, 11]⟩],
      output := 13 }

end PEqualNP.Outside.L_meta_151695

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_151695 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14762180041800255624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_151695.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151695.witness]
  · decide +kernel
