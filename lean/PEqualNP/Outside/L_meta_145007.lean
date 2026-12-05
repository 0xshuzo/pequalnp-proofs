import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145007

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [1, 4]⟩,
      ⟨.and, [5, 4]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [0, 6]⟩,
      ⟨.and, [9, 8]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_145007

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_145007 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (187651129780906 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145007.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145007.witness]
  · decide +kernel
