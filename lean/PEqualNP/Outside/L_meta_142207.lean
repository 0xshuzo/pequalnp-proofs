import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142207_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [3, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_142207_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142207 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374950366740529152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_142207_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142207_aux.witness], by decide, ?_⟩
  decide +kernel
