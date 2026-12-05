import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155809

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [3]⟩,
      ⟨.and, [6, 1]⟩,
      ⟨.and, [5, 0]⟩,
      ⟨.and, [5, 4]⟩,
      ⟨.and, [8, 7]⟩,
      ⟨.or, [10, 9]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_155809

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_155809 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463182848393216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_155809.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155809.witness]
  · decide +kernel
