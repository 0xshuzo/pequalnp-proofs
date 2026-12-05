import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145084

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [2]⟩,
      ⟨.or, [0, 6]⟩,
      ⟨.or, [7, 5]⟩,
      ⟨.not, [1]⟩,
      ⟨.and, [8, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_145084

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_145084 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814472422179 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145084.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145084.witness]
  · decide +kernel
