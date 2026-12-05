import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146850

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [4]⟩,
      ⟨.or, [5, 1]⟩,
      ⟨.or, [1, 6]⟩,
      ⟨.or, [3, 7]⟩,
      ⟨.or, [9, 2]⟩,
      ⟨.and, [8, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_146850

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_146850 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451553104003068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146850.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146850.witness]
  · decide +kernel
