import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144464

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [1, 2]⟩,
      ⟨.and, [0, 5]⟩,
      ⟨.and, [6, 7]⟩,
      ⟨.not, [8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144464

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144464 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187201952591642623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144464.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144464.witness]
  · decide +kernel
