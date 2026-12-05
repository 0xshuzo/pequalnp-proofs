import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169287

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [1]⟩,
      ⟨.or, [0, 3]⟩,
      ⟨.and, [6, 5]⟩,
      ⟨.and, [7, 8]⟩,
      ⟨.or, [9, 2]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_169287

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_169287 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578380520330424560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_169287.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169287.witness]
  · decide +kernel
