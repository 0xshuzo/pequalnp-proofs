import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147448_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_147448_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147448 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47850746051952810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_147448_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147448_aux.witness], by decide, ?_⟩
  decide +kernel
