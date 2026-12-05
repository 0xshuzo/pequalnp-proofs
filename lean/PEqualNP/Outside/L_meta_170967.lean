import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170967

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [0, 3]⟩,
      ⟨.or, [2, 6]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [1, 8]⟩,
      ⟨.and, [4, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_170967

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_170967 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451557398970368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_170967.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170967.witness]
  · decide +kernel
