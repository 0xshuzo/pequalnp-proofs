import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171157

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [2]⟩,
      ⟨.or, [6, 5]⟩,
      ⟨.not, [3]⟩,
      ⟨.and, [8, 1]⟩,
      ⟨.or, [9, 7]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_171157

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_171157 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069679812559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_171157.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_171157.witness]
  · decide +kernel
