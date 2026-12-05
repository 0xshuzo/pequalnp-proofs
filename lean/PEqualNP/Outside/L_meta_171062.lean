import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171062

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [0, 4]⟩,
      ⟨.not, [5]⟩,
      ⟨.and, [2, 7]⟩,
      ⟨.or, [6, 1]⟩,
      ⟨.and, [9, 8]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_171062

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_171062 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3772825792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_171062.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_171062.witness]
  · decide +kernel
