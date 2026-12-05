import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140575

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [5, 1]⟩,
      ⟨.not, [4]⟩,
      ⟨.and, [7, 6]⟩,
      ⟨.not, [8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_140575

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_140575 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027755827 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140575.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140575.witness]
  · decide +kernel
