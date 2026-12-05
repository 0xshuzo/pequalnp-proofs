import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144040

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [3, 0]⟩,
      ⟨.or, [6, 5]⟩,
      ⟨.not, [7]⟩],
      output := 8 }

end PEqualNP.Outside.L_meta_144040

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144040 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1442797055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144040.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144040.witness]
  · decide +kernel
