import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140021

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [1, 1]⟩,
      ⟨.or, [5, 3]⟩,
      ⟨.not, [6]⟩,
      ⟨.or, [8, 7]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_140021

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_140021 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073696182067 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140021.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140021.witness]
  · decide +kernel
