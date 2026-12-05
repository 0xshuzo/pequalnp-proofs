import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157986

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [1, 4]⟩,
      ⟨.or, [3, 0]⟩,
      ⟨.or, [4, 5]⟩,
      ⟨.or, [7, 6]⟩,
      ⟨.and, [9, 8]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_157986

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_157986 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958634032070656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157986.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157986.witness]
  · decide +kernel
