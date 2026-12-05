import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171116

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [2]⟩,
      ⟨.and, [6, 4]⟩,
      ⟨.or, [5, 7]⟩,
      ⟨.and, [3, 8]⟩,
      ⟨.and, [0, 9]⟩,
      ⟨.not, [10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_171116

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_171116 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196766170117308415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_171116.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_171116.witness]
  · decide +kernel
