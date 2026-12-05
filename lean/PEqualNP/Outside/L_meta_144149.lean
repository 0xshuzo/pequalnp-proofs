import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144149

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [0]⟩,
      ⟨.or, [6, 2]⟩,
      ⟨.and, [1, 3]⟩,
      ⟨.and, [8, 7]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144149

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144149 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14123503939001304064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144149.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144149.witness]
  · decide +kernel
