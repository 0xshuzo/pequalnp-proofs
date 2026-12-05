import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150667

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [3]⟩,
      ⟨.and, [2, 6]⟩,
      ⟨.and, [4, 6]⟩,
      ⟨.and, [0, 5]⟩,
      ⟨.or, [7, 9]⟩,
      ⟨.and, [8, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_150667

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_150667 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70368744193392640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150667.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150667.witness]
  · decide +kernel
