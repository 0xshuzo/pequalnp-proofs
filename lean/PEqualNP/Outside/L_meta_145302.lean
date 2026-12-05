import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145302

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [0, 5]⟩,
      ⟨.not, [6]⟩,
      ⟨.and, [4, 7]⟩,
      ⟨.or, [8, 3]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_145302

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_145302 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892232452079360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145302.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145302.witness]
  · decide +kernel
