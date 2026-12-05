import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140464

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [5]⟩,
      ⟨.or, [0, 3]⟩,
      ⟨.and, [6, 7]⟩],
      output := 8 }

end PEqualNP.Outside.L_meta_140464

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_140464 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4289396650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140464.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140464.witness]
  · decide +kernel
