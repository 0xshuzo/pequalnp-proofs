import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157992

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [1, 3]⟩,
      ⟨.not, [5]⟩,
      ⟨.or, [6, 2]⟩,
      ⟨.or, [3, 7]⟩,
      ⟨.and, [9, 8]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_157992

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_157992 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158790778731691248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157992.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157992.witness]
  · decide +kernel
