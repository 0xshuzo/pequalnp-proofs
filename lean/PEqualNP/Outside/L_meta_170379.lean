import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170379

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [1]⟩,
      ⟨.not, [3]⟩,
      ⟨.and, [6, 4]⟩,
      ⟨.or, [0, 8]⟩,
      ⟨.and, [9, 7]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_170379

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_170379 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (52636550801588394 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_170379.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170379.witness]
  · decide +kernel
