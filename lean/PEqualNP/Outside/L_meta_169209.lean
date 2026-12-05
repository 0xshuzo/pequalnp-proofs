import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169209

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [4, 1]⟩,
      ⟨.and, [3, 6]⟩,
      ⟨.not, [2]⟩,
      ⟨.or, [7, 8]⟩,
      ⟨.and, [5, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_169209

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_169209 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379136267653742592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169209.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169209.witness]
  · decide +kernel
