import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170952

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [1, 2]⟩,
      ⟨.and, [4, 0]⟩,
      ⟨.or, [0, 6]⟩,
      ⟨.not, [8]⟩,
      ⟨.or, [7, 9]⟩,
      ⟨.not, [10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_170952

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_170952 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6076762165519646462 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_170952.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170952.witness]
  · decide +kernel
