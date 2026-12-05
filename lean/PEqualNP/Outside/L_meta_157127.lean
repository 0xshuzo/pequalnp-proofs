import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157127

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [4, 5]⟩,
      ⟨.not, [0]⟩,
      ⟨.and, [7, 1]⟩,
      ⟨.or, [2, 8]⟩,
      ⟨.and, [6, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_157127

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_157127 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17651002172490645504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157127.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157127.witness]
  · decide +kernel
