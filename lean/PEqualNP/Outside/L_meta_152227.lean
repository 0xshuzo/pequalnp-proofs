import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152227

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [1, 3]⟩,
      ⟨.or, [6, 0]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [2, 8]⟩,
      ⟨.and, [5, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_152227

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_152227 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361922956367757312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_152227.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152227.witness]
  · decide +kernel
