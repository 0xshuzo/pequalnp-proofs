import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144972

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [3]⟩,
      ⟨.and, [2, 0]⟩,
      ⟨.or, [7, 5]⟩,
      ⟨.and, [6, 8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144972

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144972 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214288363680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144972.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144972.witness]
  · decide +kernel
