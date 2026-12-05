import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166828

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [1, 0]⟩,
      ⟨.or, [4, 3]⟩,
      ⟨.not, [1]⟩,
      ⟨.or, [6, 4]⟩,
      ⟨.or, [8, 7]⟩,
      ⟨.and, [10, 9]⟩,
      ⟨.and, [2, 11]⟩],
      output := 12 }

end PEqualNP.Outside.L_meta_166828

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_166828 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361622995599155232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166828.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166828.witness]
  · decide +kernel
