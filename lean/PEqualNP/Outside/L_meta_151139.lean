import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151139

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [3]⟩,
      ⟨.or, [4, 2]⟩,
      ⟨.or, [7, 3]⟩,
      ⟨.and, [2, 6]⟩,
      ⟨.or, [0, 8]⟩,
      ⟨.not, [10]⟩,
      ⟨.or, [9, 11]⟩],
      output := 12 }

end PEqualNP.Outside.L_meta_151139

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_151139 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67555046693273845 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151139.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151139.witness]
  · decide +kernel
