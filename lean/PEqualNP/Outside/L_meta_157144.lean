import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157144

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [3, 0]⟩,
      ⟨.and, [5, 2]⟩,
      ⟨.and, [7, 6]⟩,
      ⟨.not, [8]⟩,
      ⟨.and, [6, 1]⟩,
      ⟨.not, [10]⟩,
      ⟨.and, [9, 11]⟩],
      output := 12 }

end PEqualNP.Outside.L_meta_157144

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_157144 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (240664778148098935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_157144.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157144.witness]
  · decide +kernel
