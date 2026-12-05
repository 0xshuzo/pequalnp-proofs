import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171126

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [3, 0]⟩,
      ⟨.not, [4]⟩,
      ⟨.or, [6, 2]⟩,
      ⟨.or, [7, 0]⟩,
      ⟨.and, [9, 5]⟩,
      ⟨.or, [10, 8]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_171126

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_171126 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336698825670650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_171126.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_171126.witness]
  · decide +kernel
