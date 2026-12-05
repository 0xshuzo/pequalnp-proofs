import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141764_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 1]⟩], 8⟩

end PEqualNP.Outside.L_meta_141764_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141764 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743853807226060 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_141764_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141764_aux.witness], by decide, ?_⟩
  decide +kernel
