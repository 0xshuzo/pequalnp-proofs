import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154218

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [1, 3]⟩,
      ⟨.or, [0, 6]⟩,
      ⟨.and, [7, 4]⟩,
      ⟨.not, [5]⟩,
      ⟨.and, [8, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_154218

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_154218 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4004118528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_154218.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154218.witness]
  · decide +kernel
