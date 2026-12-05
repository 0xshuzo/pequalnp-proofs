import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167739

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [2, 3]⟩,
      ⟨.and, [0, 6]⟩,
      ⟨.or, [5, 7]⟩,
      ⟨.and, [1, 8]⟩,
      ⟨.not, [9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_167739

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_167739 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348816030367743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_167739.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167739.witness]
  · decide +kernel
