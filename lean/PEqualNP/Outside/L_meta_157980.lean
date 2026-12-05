import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157980

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [5]⟩,
      ⟨.not, [4]⟩,
      ⟨.and, [6, 3]⟩,
      ⟨.not, [5]⟩,
      ⟨.and, [2, 9]⟩,
      ⟨.and, [10, 7]⟩,
      ⟨.or, [8, 11]⟩],
      output := 12 }

end PEqualNP.Outside.L_meta_157980

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_157980 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4278255600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_157980.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157980.witness]
  · decide +kernel
