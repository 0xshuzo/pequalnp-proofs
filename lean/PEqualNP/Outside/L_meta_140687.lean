import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140687

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [1, 1]⟩,
      ⟨.not, [0]⟩,
      ⟨.or, [7, 6]⟩,
      ⟨.or, [8, 6]⟩,
      ⟨.and, [9, 3]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_140687

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_140687 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15924971278159633664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140687.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140687.witness]
  · decide +kernel
