import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144067

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [5, 3]⟩,
      ⟨.and, [2, 4]⟩,
      ⟨.and, [7, 2]⟩,
      ⟨.not, [8]⟩,
      ⟨.and, [9, 6]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_144067

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144067 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085367506153045760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144067.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144067.witness]
  · decide +kernel
