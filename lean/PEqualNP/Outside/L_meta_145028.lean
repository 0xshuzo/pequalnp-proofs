import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145028

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [1, 2]⟩,
      ⟨.or, [6, 5]⟩,
      ⟨.and, [0, 7]⟩,
      ⟨.or, [3, 8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_145028

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_145028 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335608602496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145028.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145028.witness]
  · decide +kernel
