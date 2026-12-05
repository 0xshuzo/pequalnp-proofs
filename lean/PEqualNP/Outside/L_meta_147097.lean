import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147097

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [5, 2]⟩,
      ⟨.not, [5]⟩,
      ⟨.or, [4, 7]⟩,
      ⟨.not, [6]⟩,
      ⟨.or, [9, 1]⟩,
      ⟨.and, [8, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_147097

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_147097 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170082472775631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147097.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147097.witness]
  · decide +kernel
