import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141347

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [2, 0]⟩,
      ⟨.or, [5, 6]⟩,
      ⟨.or, [3, 5]⟩,
      ⟨.and, [7, 8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_141347

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_141347 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073608952320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141347.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141347.witness]
  · decide +kernel
