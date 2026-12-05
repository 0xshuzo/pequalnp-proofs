import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152219

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [2, 3]⟩,
      ⟨.and, [0, 6]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [2, 8]⟩,
      ⟨.not, [9]⟩,
      ⟨.or, [5, 10]⟩,
      ⟨.or, [4, 11]⟩],
      output := 12 }

end PEqualNP.Outside.L_meta_152219

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_152219 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709488640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_152219.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152219.witness]
  · decide +kernel
