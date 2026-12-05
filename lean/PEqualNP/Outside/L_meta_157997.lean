import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157997

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [5, 0]⟩,
      ⟨.or, [1, 3]⟩,
      ⟨.not, [6]⟩,
      ⟨.or, [7, 5]⟩,
      ⟨.and, [9, 8]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_157997

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_157997 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914694096486348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157997.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157997.witness]
  · decide +kernel
