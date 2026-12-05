import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145312

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [4, 5]⟩,
      ⟨.and, [2, 1]⟩,
      ⟨.or, [6, 7]⟩,
      ⟨.not, [8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_145312

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_145312 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_145312.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145312.witness]
  · decide +kernel
