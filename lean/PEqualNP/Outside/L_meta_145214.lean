import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145214

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [3]⟩,
      ⟨.or, [1, 6]⟩,
      ⟨.and, [2, 7]⟩,
      ⟨.and, [4, 1]⟩,
      ⟨.and, [9, 6]⟩,
      ⟨.or, [8, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_145214

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_145214 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13906201889675722992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145214.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145214.witness]
  · decide +kernel
