import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145026

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [3, 4]⟩,
      ⟨.or, [6, 2]⟩,
      ⟨.not, [7]⟩],
      output := 8 }

end PEqualNP.Outside.L_meta_145026

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_145026 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (64424509455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145026.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145026.witness]
  · decide +kernel
