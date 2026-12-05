import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144802

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [5, 2]⟩,
      ⟨.or, [6, 1]⟩,
      ⟨.and, [4, 7]⟩,
      ⟨.not, [8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144802

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144802 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217298678584705023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144802.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144802.witness]
  · decide +kernel
