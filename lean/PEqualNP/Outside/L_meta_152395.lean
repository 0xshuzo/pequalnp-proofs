import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152395

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [2, 3]⟩,
      ⟨.not, [4]⟩,
      ⟨.not, [5]⟩,
      ⟨.and, [0, 6]⟩,
      ⟨.and, [8, 7]⟩,
      ⟨.or, [10, 9]⟩,
      ⟨.or, [10, 11]⟩,
      ⟨.and, [0, 12]⟩],
      output := 13 }

end PEqualNP.Outside.L_meta_152395

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_152395 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295014589755599530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_152395.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152395.witness]
  · decide +kernel
