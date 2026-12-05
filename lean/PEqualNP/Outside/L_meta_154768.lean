import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154768

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [0, 3]⟩,
      ⟨.and, [2, 4]⟩,
      ⟨.or, [4, 6]⟩,
      ⟨.not, [7]⟩,
      ⟨.and, [9, 8]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_154768

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_154768 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085272952448985600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_154768.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154768.witness]
  · decide +kernel
