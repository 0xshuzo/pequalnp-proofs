import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154745

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [4]⟩,
      ⟨.not, [2]⟩,
      ⟨.or, [7, 3]⟩,
      ⟨.and, [1, 5]⟩,
      ⟨.or, [8, 9]⟩,
      ⟨.and, [6, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_154745

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_154745 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281264523378447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_154745.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154745.witness]
  · decide +kernel
