import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145935

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [1, 3]⟩,
      ⟨.or, [2, 5]⟩,
      ⟨.not, [7]⟩,
      ⟨.and, [6, 8]⟩,
      ⟨.not, [9]⟩,
      ⟨.and, [4, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_145935

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_145935 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462602826416128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145935.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145935.witness]
  · decide +kernel
