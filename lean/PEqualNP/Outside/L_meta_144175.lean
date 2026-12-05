import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144175

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [1]⟩,
      ⟨.or, [5, 0]⟩,
      ⟨.and, [6, 4]⟩,
      ⟨.and, [7, 8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144175

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144175 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689292520319221760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144175.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144175.witness]
  · decide +kernel
