import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157972

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [3, 1]⟩,
      ⟨.and, [0, 1]⟩,
      ⟨.not, [4]⟩,
      ⟨.not, [5]⟩,
      ⟨.and, [8, 7]⟩,
      ⟨.or, [6, 9]⟩,
      ⟨.or, [11, 10]⟩],
      output := 12 }

end PEqualNP.Outside.L_meta_157972

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_157972 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699974072519884799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_157972.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157972.witness]
  · decide +kernel
