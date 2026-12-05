import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150303

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [3]⟩,
      ⟨.and, [0, 5]⟩,
      ⟨.not, [7]⟩,
      ⟨.and, [1, 8]⟩,
      ⟨.or, [9, 6]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_150303

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_150303 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4971768379086982399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150303.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150303.witness]
  · decide +kernel
