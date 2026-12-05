import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144425

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [3, 4]⟩,
      ⟨.or, [2, 2]⟩,
      ⟨.not, [1]⟩,
      ⟨.not, [7]⟩,
      ⟨.and, [8, 9]⟩,
      ⟨.or, [10, 6]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_144425

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144425 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375534220299928323 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_144425.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144425.witness]
  · decide +kernel
