import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151698

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [1]⟩,
      ⟨.and, [1, 4]⟩,
      ⟨.and, [3, 6]⟩,
      ⟨.or, [7, 5]⟩,
      ⟨.or, [9, 0]⟩,
      ⟨.or, [8, 10]⟩,
      ⟨.not, [11]⟩],
      output := 12 }

end PEqualNP.Outside.L_meta_151698

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_151698 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1131605 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151698.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151698.witness]
  · decide +kernel
