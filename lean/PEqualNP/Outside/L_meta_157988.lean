import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157988

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [3]⟩,
      ⟨.and, [2, 0]⟩,
      ⟨.and, [6, 7]⟩,
      ⟨.or, [4, 1]⟩,
      ⟨.and, [8, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_157988

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_157988 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45036546040004736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157988.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157988.witness]
  · decide +kernel
