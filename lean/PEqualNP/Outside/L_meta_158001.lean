import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158001

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [4, 5]⟩,
      ⟨.and, [3, 6]⟩,
      ⟨.or, [2, 7]⟩,
      ⟨.or, [0, 6]⟩,
      ⟨.not, [8]⟩,
      ⟨.and, [10, 9]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_158001

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_158001 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222189076154890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158001.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158001.witness]
  · decide +kernel
