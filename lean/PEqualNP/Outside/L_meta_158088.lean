import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158088

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [4, 1]⟩,
      ⟨.not, [6]⟩,
      ⟨.and, [7, 3]⟩,
      ⟨.and, [0, 1]⟩,
      ⟨.or, [8, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_158088

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_158088 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838319581071457160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158088.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158088.witness]
  · decide +kernel
