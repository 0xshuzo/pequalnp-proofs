import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144044

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [5, 3]⟩,
      ⟨.and, [0, 2]⟩,
      ⟨.or, [7, 6]⟩],
      output := 8 }

end PEqualNP.Outside.L_meta_144044

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144044 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073703325600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144044.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144044.witness]
  · decide +kernel
