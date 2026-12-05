import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152675

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [3]⟩,
      ⟨.and, [6, 1]⟩,
      ⟨.or, [7, 0]⟩,
      ⟨.or, [2, 5]⟩,
      ⟨.or, [8, 2]⟩,
      ⟨.not, [9]⟩,
      ⟨.or, [11, 6]⟩,
      ⟨.and, [10, 12]⟩],
      output := 13 }

end PEqualNP.Outside.L_meta_152675

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_152675 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71495735190620926 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_152675.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152675.witness]
  · decide +kernel
