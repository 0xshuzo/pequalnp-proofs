import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145306

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [4, 5]⟩,
      ⟨.or, [2, 1]⟩,
      ⟨.not, [6]⟩,
      ⟨.and, [8, 7]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_145306

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_145306 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (64764 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145306.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145306.witness]
  · decide +kernel
