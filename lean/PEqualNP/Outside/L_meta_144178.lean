import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144178

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [2, 4]⟩,
      ⟨.or, [5, 1]⟩,
      ⟨.or, [7, 3]⟩,
      ⟨.and, [6, 8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144178

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144178 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376567552376832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144178.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144178.witness]
  · decide +kernel
