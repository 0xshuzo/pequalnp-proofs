import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144158

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [3]⟩,
      ⟨.and, [6, 5]⟩,
      ⟨.and, [1, 7]⟩,
      ⟨.and, [7, 4]⟩,
      ⟨.and, [0, 9]⟩,
      ⟨.or, [8, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_144158

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144158 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (66991920630464512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144158.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144158.witness]
  · decide +kernel
