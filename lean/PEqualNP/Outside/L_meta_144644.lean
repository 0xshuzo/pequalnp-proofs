import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144644

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [1, 5]⟩,
      ⟨.or, [4, 6]⟩,
      ⟨.not, [7]⟩,
      ⟨.and, [8, 0]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144644

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144644 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (37529424276138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144644.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144644.witness]
  · decide +kernel
