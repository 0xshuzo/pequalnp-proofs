import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144078

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [5]⟩,
      ⟨.and, [2, 6]⟩,
      ⟨.or, [3, 3]⟩,
      ⟨.or, [7, 8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144078

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144078 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859430690800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144078.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144078.witness]
  · decide +kernel
