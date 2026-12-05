import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151689

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [3, 5]⟩,
      ⟨.not, [2]⟩,
      ⟨.and, [0, 1]⟩,
      ⟨.and, [7, 8]⟩,
      ⟨.or, [9, 6]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_151689

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_151689 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18377218689444874248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151689.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151689.witness]
  · decide +kernel
