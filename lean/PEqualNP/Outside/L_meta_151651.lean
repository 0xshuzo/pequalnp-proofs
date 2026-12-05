import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151651

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [1, 5]⟩,
      ⟨.and, [4, 0]⟩,
      ⟨.or, [6, 2]⟩,
      ⟨.and, [5, 7]⟩,
      ⟨.or, [8, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_151651

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_151651 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374401693022482672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151651.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151651.witness]
  · decide +kernel
