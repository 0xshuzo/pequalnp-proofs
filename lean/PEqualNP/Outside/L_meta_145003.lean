import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145003

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [4, 2]⟩,
      ⟨.or, [2, 6]⟩,
      ⟨.or, [3, 0]⟩,
      ⟨.and, [7, 8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_145003

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_145003 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422801799987261600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145003.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145003.witness]
  · decide +kernel
