import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158110

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [5, 2]⟩,
      ⟨.or, [4, 0]⟩,
      ⟨.not, [3]⟩,
      ⟨.and, [8, 7]⟩,
      ⟨.or, [6, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_158110

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_158110 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365863644713124010 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158110.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158110.witness]
  · decide +kernel
