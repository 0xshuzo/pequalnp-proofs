import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152674

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [5, 1]⟩,
      ⟨.not, [1]⟩,
      ⟨.and, [7, 5]⟩,
      ⟨.and, [6, 3]⟩,
      ⟨.or, [8, 9]⟩,
      ⟨.and, [4, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_152674

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_152674 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389041706906419200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_152674.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152674.witness]
  · decide +kernel
