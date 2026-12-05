import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144140

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [5]⟩,
      ⟨.and, [6, 0]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [1, 8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144140

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144140 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073136889309 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144140.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144140.witness]
  · decide +kernel
