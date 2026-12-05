import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154512

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [5, 3]⟩,
      ⟨.or, [0, 5]⟩,
      ⟨.not, [1]⟩,
      ⟨.or, [8, 7]⟩,
      ⟨.and, [9, 6]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_154512

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_154512 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072551971584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_154512.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154512.witness]
  · decide +kernel
