import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154731

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [0, 2]⟩,
      ⟨.or, [3, 1]⟩,
      ⟨.and, [2, 7]⟩,
      ⟨.not, [8]⟩,
      ⟨.and, [4, 9]⟩,
      ⟨.or, [10, 6]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_154731

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_154731 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12664017289192906912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_154731.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154731.witness]
  · decide +kernel
