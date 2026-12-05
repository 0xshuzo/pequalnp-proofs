import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145314

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [5, 5]⟩,
      ⟨.or, [3, 1]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [6, 8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_145314

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_145314 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069417926707 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145314.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145314.witness]
  · decide +kernel
