import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154636

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [3]⟩,
      ⟨.or, [5, 2]⟩,
      ⟨.and, [7, 6]⟩,
      ⟨.not, [1]⟩,
      ⟨.and, [8, 1]⟩,
      ⟨.or, [9, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_154636

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_154636 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770586176795635 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_154636.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154636.witness]
  · decide +kernel
