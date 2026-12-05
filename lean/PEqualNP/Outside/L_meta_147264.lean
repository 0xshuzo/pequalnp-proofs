import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147264

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [0, 2]⟩,
      ⟨.or, [5, 2]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [1, 8]⟩,
      ⟨.or, [6, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_147264

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_147264 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072280789836623855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_147264.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147264.witness]
  · decide +kernel
