import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141311

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [5, 0]⟩,
      ⟨.or, [2, 6]⟩,
      ⟨.and, [1, 4]⟩,
      ⟨.and, [8, 7]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_141311

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_141311 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170082354823168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141311.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141311.witness]
  · decide +kernel
