import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169220

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [5, 2]⟩,
      ⟨.and, [4, 3]⟩,
      ⟨.or, [7, 2]⟩,
      ⟨.or, [6, 1]⟩,
      ⟨.or, [0, 9]⟩,
      ⟨.and, [10, 8]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_169220

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_169220 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505391942201584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169220.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169220.witness]
  · decide +kernel
