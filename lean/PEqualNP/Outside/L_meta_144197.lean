import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144197

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [4, 0]⟩,
      ⟨.and, [6, 3]⟩,
      ⟨.and, [5, 1]⟩,
      ⟨.and, [8, 7]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144197

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144197 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699898717318676480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144197.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144197.witness]
  · decide +kernel
