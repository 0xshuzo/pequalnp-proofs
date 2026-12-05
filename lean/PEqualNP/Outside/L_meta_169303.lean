import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169303

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [2]⟩,
      ⟨.or, [6, 4]⟩,
      ⟨.or, [4, 0]⟩,
      ⟨.not, [8]⟩,
      ⟨.and, [5, 9]⟩,
      ⟨.or, [1, 7]⟩,
      ⟨.and, [10, 11]⟩],
      output := 12 }

end PEqualNP.Outside.L_meta_169303

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_169303 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (76162655059968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169303.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169303.witness]
  · decide +kernel
