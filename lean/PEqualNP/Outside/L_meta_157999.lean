import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157999

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [5]⟩,
      ⟨.and, [0, 3]⟩,
      ⟨.and, [2, 4]⟩,
      ⟨.and, [2, 6]⟩,
      ⟨.and, [7, 8]⟩,
      ⟨.or, [9, 10]⟩,
      ⟨.not, [11]⟩],
      output := 12 }

end PEqualNP.Outside.L_meta_157999

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_157999 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917529023598759695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_157999.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157999.witness]
  · decide +kernel
