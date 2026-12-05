import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170417

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [0, 1]⟩,
      ⟨.and, [4, 6]⟩,
      ⟨.not, [4]⟩,
      ⟨.and, [1, 8]⟩,
      ⟨.and, [7, 3]⟩,
      ⟨.or, [9, 10]⟩,
      ⟨.or, [2, 11]⟩],
      output := 12 }

end PEqualNP.Outside.L_meta_170417

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_170417 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370461043583417596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170417.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170417.witness]
  · decide +kernel
