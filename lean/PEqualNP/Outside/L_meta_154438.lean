import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154438

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [5, 3]⟩,
      ⟨.and, [1, 6]⟩,
      ⟨.and, [0, 1]⟩,
      ⟨.or, [2, 7]⟩,
      ⟨.or, [9, 8]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_154438

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_154438 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18228597638041237752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_154438.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154438.witness]
  · decide +kernel
