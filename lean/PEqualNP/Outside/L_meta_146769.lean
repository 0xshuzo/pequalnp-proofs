import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146769

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [1]⟩,
      ⟨.not, [0]⟩,
      ⟨.not, [2]⟩,
      ⟨.and, [7, 2]⟩,
      ⟨.and, [4, 8]⟩,
      ⟨.and, [6, 9]⟩,
      ⟨.or, [10, 11]⟩],
      output := 12 }

end PEqualNP.Outside.L_meta_146769

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_146769 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2242528800881446928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_146769.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146769.witness]
  · decide +kernel
