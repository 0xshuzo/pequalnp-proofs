import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149420

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [2, 5]⟩,
      ⟨.and, [0, 6]⟩,
      ⟨.and, [1, 5]⟩,
      ⟨.or, [1, 7]⟩,
      ⟨.not, [9]⟩,
      ⟨.or, [8, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_149420

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_149420 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131858539994100531 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149420.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149420.witness]
  · decide +kernel
