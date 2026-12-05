import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156972

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [3, 4]⟩,
      ⟨.and, [6, 2]⟩,
      ⟨.not, [2]⟩,
      ⟨.and, [1, 8]⟩,
      ⟨.or, [9, 0]⟩,
      ⟨.or, [7, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_156972

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_156972 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403557274091182 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_156972.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156972.witness]
  · decide +kernel
