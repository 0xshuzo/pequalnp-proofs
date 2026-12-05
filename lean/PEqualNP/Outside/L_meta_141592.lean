import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141592

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [2, 5]⟩,
      ⟨.or, [4, 3]⟩,
      ⟨.and, [6, 7]⟩,
      ⟨.or, [8, 5]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_141592

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_141592 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073456906240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141592.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141592.witness]
  · decide +kernel
