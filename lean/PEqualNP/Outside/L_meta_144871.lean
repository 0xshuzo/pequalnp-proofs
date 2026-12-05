import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144871

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [4, 5]⟩,
      ⟨.and, [0, 2]⟩,
      ⟨.and, [5, 7]⟩,
      ⟨.or, [8, 6]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144871

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144871 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446639207788052480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144871.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144871.witness]
  · decide +kernel
