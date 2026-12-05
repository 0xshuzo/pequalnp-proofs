import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152222

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [3, 0]⟩,
      ⟨.and, [2, 6]⟩,
      ⟨.or, [4, 1]⟩,
      ⟨.or, [3, 8]⟩,
      ⟨.and, [9, 7]⟩,
      ⟨.not, [10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_152222

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_152222 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107621071749582719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_152222.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152222.witness]
  · decide +kernel
