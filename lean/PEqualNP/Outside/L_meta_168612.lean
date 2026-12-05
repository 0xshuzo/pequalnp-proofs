import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168612

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [0]⟩,
      ⟨.or, [6, 2]⟩,
      ⟨.not, [5]⟩,
      ⟨.and, [7, 3]⟩,
      ⟨.and, [8, 0]⟩,
      ⟨.or, [9, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_168612

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_168612 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17654379923930546090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168612.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168612.witness]
  · decide +kernel
