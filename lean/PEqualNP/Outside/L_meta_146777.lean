import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146777

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [3]⟩,
      ⟨.and, [2, 6]⟩,
      ⟨.and, [4, 1]⟩,
      ⟨.or, [5, 8]⟩,
      ⟨.and, [9, 7]⟩,
      ⟨.or, [0, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_146777

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_146777 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12320347724211464874 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146777.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146777.witness]
  · decide +kernel
