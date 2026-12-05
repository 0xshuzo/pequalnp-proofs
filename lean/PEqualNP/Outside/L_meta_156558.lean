import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156558_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 2]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.and, [10, 3]⟩], 11⟩

end PEqualNP.Outside.L_meta_156558_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156558 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149953675054071808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_156558_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156558_aux.witness], by decide, ?_⟩
  decide +kernel
