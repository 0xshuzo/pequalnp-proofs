import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144995

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [3, 4]⟩,
      ⟨.and, [1, 0]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [6, 8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144995

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144995 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408313359171024759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144995.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144995.witness]
  · decide +kernel
