import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156491

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [2, 4]⟩,
      ⟨.or, [6, 1]⟩,
      ⟨.not, [5]⟩,
      ⟨.not, [4]⟩,
      ⟨.or, [8, 7]⟩,
      ⟨.and, [10, 9]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_156491

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_156491 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (278159262023679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_156491.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156491.witness]
  · decide +kernel
