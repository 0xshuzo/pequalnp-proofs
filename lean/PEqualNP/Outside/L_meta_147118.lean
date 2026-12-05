import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147118

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [5]⟩,
      ⟨.and, [3, 6]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [0, 8]⟩,
      ⟨.and, [2, 9]⟩,
      ⟨.or, [1, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_147118

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_147118 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723554926882044 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147118.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147118.witness]
  · decide +kernel
