import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145150

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [0, 5]⟩,
      ⟨.or, [5, 1]⟩,
      ⟨.or, [4, 6]⟩,
      ⟨.and, [7, 8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_145150

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_145150 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650249289924608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145150.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145150.witness]
  · decide +kernel
