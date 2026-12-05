import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154662

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [5, 2]⟩,
      ⟨.not, [6]⟩,
      ⟨.or, [1, 4]⟩,
      ⟨.and, [0, 7]⟩,
      ⟨.or, [8, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_154662

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_154662 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779573190350 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_154662.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154662.witness]
  · decide +kernel
