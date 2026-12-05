import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140063

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [5, 4]⟩,
      ⟨.not, [0]⟩,
      ⟨.or, [1, 7]⟩,
      ⟨.or, [6, 8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_140063

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_140063 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446706543712656861 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140063.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140063.witness]
  · decide +kernel
