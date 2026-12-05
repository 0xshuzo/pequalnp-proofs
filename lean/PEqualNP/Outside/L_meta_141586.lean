import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141586

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [0, 4]⟩,
      ⟨.or, [5, 2]⟩,
      ⟨.or, [7, 3]⟩,
      ⟨.or, [6, 8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_141586

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_141586 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709223920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141586.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141586.witness]
  · decide +kernel
