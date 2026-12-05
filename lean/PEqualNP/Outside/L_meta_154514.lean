import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154514

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [0, 2]⟩,
      ⟨.and, [1, 6]⟩,
      ⟨.or, [4, 7]⟩,
      ⟨.not, [8]⟩,
      ⟨.and, [9, 5]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_154514

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_154514 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (60709362728960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_154514.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154514.witness]
  · decide +kernel
