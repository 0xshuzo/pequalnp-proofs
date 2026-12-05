import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146222_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_146222_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146222 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098613597362389043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_146222_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146222_aux.witness], by decide, ?_⟩
  decide +kernel
