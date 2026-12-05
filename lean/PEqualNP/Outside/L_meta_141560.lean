import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141560_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [7]⟩], 8⟩

end PEqualNP.Outside.L_meta_141560_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141560 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925738109337855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_141560_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141560_aux.witness], by decide, ?_⟩
  decide +kernel
