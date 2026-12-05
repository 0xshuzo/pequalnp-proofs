import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144635

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [3, 4]⟩,
      ⟨.or, [0, 6]⟩,
      ⟨.and, [5, 7]⟩,
      ⟨.not, [8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144635

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144635 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (369367187455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144635.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144635.witness]
  · decide +kernel
