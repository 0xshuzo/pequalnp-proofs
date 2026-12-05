import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145035

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [0, 3]⟩,
      ⟨.and, [6, 4]⟩,
      ⟨.or, [7, 1]⟩,
      ⟨.not, [8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_145035

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_145035 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4841368741557043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145035.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145035.witness]
  · decide +kernel
