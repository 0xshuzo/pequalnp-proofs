import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144157

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [3, 5]⟩,
      ⟨.and, [0, 6]⟩,
      ⟨.or, [4, 7]⟩],
      output := 8 }

end PEqualNP.Outside.L_meta_144157

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144157 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650250148948480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144157.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144157.witness]
  · decide +kernel
