import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157981

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [3]⟩,
      ⟨.or, [2, 6]⟩,
      ⟨.not, [4]⟩,
      ⟨.not, [1]⟩,
      ⟨.and, [5, 8]⟩,
      ⟨.not, [9]⟩,
      ⟨.and, [10, 11]⟩,
      ⟨.or, [12, 7]⟩],
      output := 13 }

end PEqualNP.Outside.L_meta_157981

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_157981 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365876864354087167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_157981.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157981.witness]
  · decide +kernel
