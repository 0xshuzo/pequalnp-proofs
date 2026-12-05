import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144578

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [3, 1]⟩,
      ⟨.and, [0, 6]⟩,
      ⟨.not, [2]⟩,
      ⟨.and, [8, 7]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144578

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144578 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (576469548530665472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144578.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144578.witness]
  · decide +kernel
