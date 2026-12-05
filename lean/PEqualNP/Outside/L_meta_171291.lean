import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171291

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [0, 4]⟩,
      ⟨.and, [2, 1]⟩,
      ⟨.and, [7, 4]⟩,
      ⟨.not, [8]⟩,
      ⟨.and, [6, 9]⟩,
      ⟨.and, [5, 3]⟩,
      ⟨.or, [10, 11]⟩,
      ⟨.and, [9, 12]⟩],
      output := 13 }

end PEqualNP.Outside.L_meta_171291

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_171291 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557642454592891562 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_171291.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_171291.witness]
  · decide +kernel
