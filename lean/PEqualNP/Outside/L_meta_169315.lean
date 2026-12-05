import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169315

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [0, 5]⟩,
      ⟨.and, [3, 6]⟩,
      ⟨.not, [0]⟩,
      ⟨.or, [8, 2]⟩,
      ⟨.not, [7]⟩,
      ⟨.and, [10, 9]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_169315

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_169315 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6193951377399870965 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169315.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169315.witness]
  · decide +kernel
