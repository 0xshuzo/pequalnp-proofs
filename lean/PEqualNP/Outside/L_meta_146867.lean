import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146867

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [1]⟩,
      ⟨.or, [1, 5]⟩,
      ⟨.not, [0]⟩,
      ⟨.and, [6, 2]⟩,
      ⟨.and, [7, 9]⟩,
      ⟨.or, [10, 8]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_146867

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_146867 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8463800221515994453 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_146867.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146867.witness]
  · decide +kernel
