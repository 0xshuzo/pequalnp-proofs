import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139977

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [0, 4]⟩,
      ⟨.not, [6]⟩,
      ⟨.or, [7, 1]⟩,
      ⟨.and, [8, 5]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_139977

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_139977 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757414020243783680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139977.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139977.witness]
  · decide +kernel
