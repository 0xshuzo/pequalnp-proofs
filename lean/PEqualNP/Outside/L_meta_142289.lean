import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142289_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [7, 5]⟩], 8⟩

end PEqualNP.Outside.L_meta_142289_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142289 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073441116160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_142289_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_142289_aux.witness], by decide, ?_⟩
  decide +kernel
