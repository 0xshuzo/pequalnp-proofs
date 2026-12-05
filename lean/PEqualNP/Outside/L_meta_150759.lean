import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150759

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [3, 2]⟩,
      ⟨.or, [6, 4]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [0, 2]⟩,
      ⟨.and, [9, 8]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_150759

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_150759 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12068858104570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150759.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150759.witness]
  · decide +kernel
