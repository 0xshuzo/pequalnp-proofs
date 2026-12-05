import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156971

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [5, 0]⟩,
      ⟨.and, [4, 6]⟩,
      ⟨.or, [1, 3]⟩,
      ⟨.or, [2, 7]⟩,
      ⟨.and, [8, 9]⟩,
      ⟨.not, [10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_156971

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_156971 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (375785857421872959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_156971.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156971.witness]
  · decide +kernel
