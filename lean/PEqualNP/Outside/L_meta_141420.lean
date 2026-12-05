import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141420

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [3, 1]⟩,
      ⟨.or, [6, 0]⟩,
      ⟨.and, [5, 2]⟩,
      ⟨.and, [8, 7]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_141420

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_141420 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17357137808749232128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141420.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141420.witness]
  · decide +kernel
