import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152693

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [2, 3]⟩,
      ⟨.or, [1, 4]⟩,
      ⟨.and, [0, 6]⟩,
      ⟨.or, [7, 8]⟩,
      ⟨.not, [9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_152693

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_152693 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18773302055187 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_152693.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152693.witness]
  · decide +kernel
