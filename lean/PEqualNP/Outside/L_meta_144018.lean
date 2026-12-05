import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144018

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [1]⟩,
      ⟨.or, [5, 3]⟩,
      ⟨.and, [2, 6]⟩,
      ⟨.and, [8, 7]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144018

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144018 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472328296224534528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144018.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144018.witness]
  · decide +kernel
